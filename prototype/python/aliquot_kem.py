"""
Aliquot-KEM: Structure-Free, Trapdoor-Less Post-Oracle Key Encapsulation Mechanism.

Eliminates ALL algebraic cyclic, cyclotomic, and quasi-cyclic ring structures
(x^n + 1, x^r - 1) and ALL algebraic trapdoors, expanding purely unstructured
random solvent matrices from 32-byte seeds via SHAKE256.

Implements all three Track A subtracks synchronized with `theory/parameter_ledger.json`:
  - Subtrack A1 (`AliquotBinKEM`): Pure F_2 Primal-Dual Matrix-LPN Aliquot-KEM
      B = A * X mod 2, U = R * A xor E, V = R * B xor Encode_{RS+RM(1,7)}(mu),
      Zero-Extraction Readout D = V xor U * X = Encode(mu) xor E * X,
      decoded via 7-stage FWHT RM(1,7) ML + systematic RS[N_rs, K_rs] over F_256.
      O_Abelian + O_SVP immune (Theorem 5.7).
  - Subtrack A2 (`AliquotLWRKEM`): Unstructured Matrix-LWR Aliquot-KEM (Frodo-style
      deterministic power-of-two rounding, exact DFR = 0).
      O_Abelian + O_CodeAlg immune (vulnerable to O_SVP).
  - Subtrack A3 (`AliquotDualKEM`): Primary Surviving Dual-Hardness Architecture
      combining `AliquotLWRKEM` + `AliquotBinKEM` via Split-PRF Cross-Bound
      Fujisaki-Okamoto IND-CCA2 transform with constant-time implicit rejection.
"""

from __future__ import annotations

import hashlib
import hmac
import math
import os
from dataclasses import dataclass
from typing import Literal

import numpy as np


# ============================================================================
# 1. Cryptographic XOF & Shared Constant-Time-Parity Floyd Sampler
# ============================================================================

def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def floyd_sample_indices(domain: bytes, seed: bytes, n_total: int, weight: int) -> list[int]:
    """
    Robert Floyd's exact fixed-pass distinct subset sampler.
    Matches `inkpool_rs::ct::ct_sample_fixed_weight_indices` bit-for-bit!
    """
    raw = _shake256(domain + seed, 8 * weight)
    words = np.frombuffer(raw, dtype="<u8")
    start = n_total - weight
    out: list[int] = []
    seen: set[int] = set()
    for k in range(weight):
        i = start + k
        r_pos = (int(words[k]) * (i + 1)) >> 64
        val = i if r_pos in seen else r_pos
        out.append(val)
        seen.add(val)
    return out


def floyd_sample_ternary_col(domain: bytes, seed: bytes, n_total: int, weight: int) -> np.ndarray:
    """
    Sample exact-L1-weight `weight` ternary vector in {-1, 0, +1}^{n_total}.
    Uses Floyd's fixed-pass indices followed immediately by sign words from the same SHAKE256 stream,
    matching `inkpool_rs` bit-for-bit!
    """
    sign_words_needed = (weight + 63) // 64
    raw = _shake256(domain + seed, 8 * (weight + sign_words_needed))
    words = np.frombuffer(raw, dtype="<u8")
    start = n_total - weight
    indices: list[int] = []
    seen: set[int] = set()
    for k in range(weight):
        i = start + k
        r_pos = (int(words[k]) * (i + 1)) >> 64
        val = i if r_pos in seen else r_pos
        indices.append(val)
        seen.add(val)

    vec = np.zeros(n_total, dtype=np.int16)
    sign_words = words[weight:]
    for k, pos in enumerate(indices):
        sbit = (int(sign_words[k >> 6]) >> (k & 63)) & 1
        vec[pos] = 1 - 2 * sbit
    return vec


# ============================================================================
# 2. Pure GF(256) (poly 0x11D, alpha=2) & Systematic Reed-Solomon RS[N, K]
# ============================================================================

def _gf256_mul(a: int, b: int) -> int:
    res = 0
    x = a & 0xFF
    y = b & 0xFF
    for _ in range(8):
        if y & 1:
            res ^= x
        hi = x & 0x80
        x = (x << 1) & 0xFF
        if hi:
            x ^= 0x1D
        y >>= 1
    return res


def _build_gf256_tables() -> tuple[list[int], list[int]]:
    exp = [0] * 512
    log = [0] * 256
    val = 1
    for i in range(255):
        exp[i] = val
        log[val] = i
        val = _gf256_mul(val, 2)
    for i in range(255, 512):
        exp[i] = exp[i - 255]
    return exp, log


_GF_EXP, _GF_LOG = _build_gf256_tables()


def gf_mul(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return _GF_EXP[_GF_LOG[a] + _GF_LOG[b]]


def gf_inv(a: int) -> int:
    if a == 0:
        return 0
    return _GF_EXP[255 - _GF_LOG[a]]


def gf_div(a: int, b: int) -> int:
    if a == 0:
        return 0
    if b == 0:
        raise ZeroDivisionError("GF(256) division by zero")
    return _GF_EXP[_GF_LOG[a] + 255 - _GF_LOG[b]]


def gf_poly_mul(p: list[int], q: list[int]) -> list[int]:
    """Multiply polynomials in descending power order."""
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                out[i + j] ^= _GF_EXP[_GF_LOG[a] + _GF_LOG[b]]
    return out


class ReedSolomon256:
    """
    Systematic Reed-Solomon RS[N, K] codec over GF(256) (poly 0x11D, generator alpha=2).
    Generator g(x) = prod_{i=0}^{2t-1} (x - alpha^i), correcting up to t = (N - K) // 2 byte errors.
    Codeword c = [msg_0, ..., msg_{K-1}, par_0, ..., par_{2t-1}] represents polynomial
    c(x) = sum_{j=0}^{N-1} c[j] * x^{N - 1 - j}.
    """

    def __init__(self, n_rs: int, k_rs: int) -> None:
        if n_rs > 255 or k_rs >= n_rs or (n_rs - k_rs) % 2 != 0:
            raise ValueError(f"Invalid RS[{n_rs}, {k_rs}] parameters.")
        self.n = n_rs
        self.k = k_rs
        self.n_par = n_rs - k_rs
        self.t = self.n_par // 2

        g = [1]
        for i in range(self.n_par):
            g = gf_poly_mul(g, [1, _GF_EXP[i]])
        self.gen = g  # descending power, length 2t + 1, gen[0] == 1

    def encode(self, msg: bytes) -> bytes:
        if len(msg) != self.k:
            raise ValueError(f"RS[{self.n}, {self.k}] expects {self.k} message bytes, got {len(msg)}.")
        # Systematic LFSR remainder of msg(x) * x^{2t} mod g(x)
        rem = [0] * self.n_par
        gen_tail = self.gen[1:]
        for byte in msg:
            fb = byte ^ rem[0]
            rem = rem[1:] + [0]
            if fb != 0:
                lfb = _GF_LOG[fb]
                for j in range(self.n_par):
                    gj = gen_tail[j]
                    if gj != 0:
                        rem[j] ^= _GF_EXP[lfb + _GF_LOG[gj]]
        return bytes(msg) + bytes(rem)

    def decode(self, cw: bytes) -> bytes:
        """
        Decode RS[N, K] codeword via Syndromes -> Berlekamp-Massey -> Chien -> Forney.
        Returns K-byte message (best-effort decoded if > t errors; FO re-encryption catches failures).
        """
        if len(cw) != self.n:
            raise ValueError(f"RS[{self.n}, {self.k}] expects {self.n} codeword bytes.")
        r = list(cw)
        nsym = self.n_par

        # 1. Compute syndromes S_j = r(alpha^j) for j = 0 .. 2t - 1
        synd = [0] * nsym
        any_nz = False
        for j in range(nsym):
            aj = _GF_EXP[j]
            acc = 0
            for byte in r:
                acc = gf_mul(acc, aj) ^ byte
            synd[j] = acc
            if acc != 0:
                any_nz = True
        if not any_nz:
            return bytes(r[: self.k])

        # 2. Berlekamp-Massey algorithm (ascending power representation: C[0] = 1)
        C = [1] + [0] * nsym
        B = [1] + [0] * nsym
        L = 0
        m_step = 1
        b_prev = 1
        for step in range(nsym):
            d = synd[step]
            for i in range(1, L + 1):
                if C[i] != 0 and synd[step - i] != 0:
                    d ^= _GF_EXP[_GF_LOG[C[i]] + _GF_LOG[synd[step - i]]]
            if d == 0:
                m_step += 1
            else:
                T = C.copy()
                coef = gf_div(d, b_prev)
                lcoef = _GF_LOG[coef]
                for i in range(nsym + 1 - m_step):
                    if B[i] != 0:
                        C[i + m_step] ^= _GF_EXP[lcoef + _GF_LOG[B[i]]]
                if 2 * L <= step:
                    L = step + 1 - L
                    B = T
                    b_prev = d
                    m_step = 1
                else:
                    m_step += 1

        if L > self.t:
            return bytes(r[: self.k])

        # 3. Error evaluator Omega(x) = (S(x) * C(x)) mod x^{2t} (ascending powers)
        omega = [0] * nsym
        for i in range(L + 1):
            ci = C[i]
            if ci == 0:
                continue
            lci = _GF_LOG[ci]
            for j in range(nsym - i):
                sj = synd[j]
                if sj != 0:
                    omega[i + j] ^= _GF_EXP[lci + _GF_LOG[sj]]

        # Formal derivative C'(x) in char 2: odd terms shifted down by 1
        c_deriv = [C[i] for i in range(1, L + 1, 2)]

        # 4. Chien search & Forney formula over all positions pos in 0 .. N-1
        # Position pos corresponds to exponent p = N - 1 - pos, error locator X = alpha^p, X^{-1} = alpha^{-p}
        for pos in range(self.n):
            p_exp = self.n - 1 - pos
            x_inv = _GF_EXP[(255 - p_exp) % 255]
            # Evaluate C(x_inv)
            c_val = C[0]
            xk = 1
            for i in range(1, L + 1):
                xk = gf_mul(xk, x_inv)
                if C[i] != 0:
                    c_val ^= gf_mul(C[i], xk)
            if c_val == 0:
                # Evaluate Omega(x_inv)
                om_val = 0
                xk = 1
                for i in range(nsym):
                    if omega[i] != 0:
                        om_val ^= gf_mul(omega[i], xk)
                    xk = gf_mul(xk, x_inv)
                # Evaluate C'(x_inv) = sum_{k>=0} C[2k+1] * (x_inv^2)^k
                x_inv2 = gf_mul(x_inv, x_inv)
                cd_val = 0
                xk2 = 1
                for coeff in c_deriv:
                    if coeff != 0:
                        cd_val ^= gf_mul(coeff, xk2)
                    xk2 = gf_mul(xk2, x_inv2)
                if cd_val != 0:
                    # For fcr = 0 (roots alpha^0 .. alpha^{2t-1}): e_p = X * Omega(X^{-1}) / C'(X^{-1})
                    x_loc = _GF_EXP[p_exp % 255]
                    err_mag = gf_div(gf_mul(x_loc, om_val), cd_val)
                    r[pos] ^= err_mag

        return bytes(r[: self.k])


# ============================================================================
# 3. Inner Reed-Muller RM(1, 7) [128, 8, 64]_2 + Vectorized 7-Stage FWHT ML
# ============================================================================

def _build_rm17_table() -> np.ndarray:
    xs = np.arange(128, dtype=np.uint8)[None, :]
    bs = np.arange(256, dtype=np.uint8)[:, None]
    b0 = bs & 1
    masked = (bs >> 1) & xs
    parity = np.zeros_like(masked)
    for bit in range(7):
        parity ^= (masked >> bit) & 1
    return (b0 ^ parity).astype(np.uint8)


_RM17_BITS: np.ndarray = _build_rm17_table()  # (256, 128) uint8 bits
_RM17_U64: np.ndarray = np.packbits(_RM17_BITS, axis=1, bitorder="little").view(np.uint64)  # (256, 2) uint64


def rm17_encode_rows_u64(rs_cw: bytes) -> np.ndarray:
    """Encode N_rs bytes into shape (N_rs, 2) uint64 (128 bits per row)."""
    idx = np.frombuffer(rs_cw, dtype=np.uint8)
    return _RM17_U64[idx].copy()


def rm17_decode_rows_u64(rows_u64: np.ndarray) -> bytes:
    """Vectorized 7-stage FWHT ML decoder for shape (L_B, 2) uint64 -> L_B bytes."""
    n_rows = rows_u64.shape[0]
    raw_bytes = np.ascontiguousarray(rows_u64, dtype="<u8").view(np.uint8).reshape(n_rows, 16)
    bits = np.unpackbits(raw_bytes, axis=1, bitorder="little")  # (L_B, 128)
    h = (1 - 2 * bits.astype(np.int32))
    for stage in range(7):
        step = 1 << stage
        h = h.reshape(n_rows, 128 // (2 * step), 2, step)
        u = h[:, :, 0, :].copy()
        v = h[:, :, 1, :].copy()
        h[:, :, 0, :] = u + v
        h[:, :, 1, :] = u - v
    w_spec = h.reshape(n_rows, 128)
    beta_hat = np.argmax(np.abs(w_spec), axis=1)
    peaks = w_spec[np.arange(n_rows), beta_hat]
    b0_hat = (peaks < 0).astype(np.uint8)
    return ((beta_hat.astype(np.uint8) << 1) | b0_hat).tobytes()


# ============================================================================
# 4. Subtrack A1: Aliquot-Bin-KEM (Pure F_2 Primal-Dual Matrix-LPN, 0 Rings)
# ============================================================================

@dataclass(frozen=True)
class AliquotBinParams:
    name: str
    n: int
    m: int
    w_a: int
    w_b: int
    l_a: int
    l_b: int
    rs_n: int
    rs_k: int

    @property
    def msg_bytes(self) -> int:
        return self.rs_k

    @property
    def pk_bytes(self) -> int:
        # 32B seed_A + m * (L_A / 8)
        return 32 + self.m * (self.l_a // 8)

    @property
    def sk_bytes(self) -> int:
        # seed_X (32B) + z_rej (32B) + pk_hash (32B) + pk
        return 96 + self.pk_bytes

    @property
    def ct_bytes(self) -> int:
        # U (L_B * n / 8) + V (L_B * L_A / 8)
        return self.l_b * (self.n // 8) + self.l_b * (self.l_a // 8)


ALIQUOT_BIN_TOY = AliquotBinParams(
    name="Aliquot-Bin-Toy", n=1024, m=512, w_a=14, w_b=14, l_a=128, l_b=64, rs_n=64, rs_k=32
)
ALIQUOT_BIN_MED = AliquotBinParams(
    name="Aliquot-Bin-Med", n=4096, m=2048, w_a=34, w_b=34, l_a=128, l_b=64, rs_n=64, rs_k=32
)
ALIQUOT_BIN_128_L1 = AliquotBinParams(
    name="Aliquot-Bin-128-L1", n=57344, m=28672, w_a=138, w_b=138, l_a=128, l_b=56, rs_n=56, rs_k=16
)
ALIQUOT_BIN_128 = AliquotBinParams(
    name="Aliquot-Bin-128", n=65536, m=32768, w_a=148, w_b=148, l_a=128, l_b=80, rs_n=80, rs_k=32
)

ALIQUOT_BIN_SETS: dict[str, AliquotBinParams] = {
    p.name: p for p in (ALIQUOT_BIN_TOY, ALIQUOT_BIN_MED, ALIQUOT_BIN_128_L1, ALIQUOT_BIN_128)
}


def _build_m4ri_table_256(eight_rows: np.ndarray) -> np.ndarray:
    """
    Build 256-entry XOR table of 8 rows of shape (8, W) uint64 -> shape (256, W) uint64.
    Used exclusively for indexing by PUBLIC matrix/ciphertext bytes (100% constant-time w.r.t. secrets).
    """
    w = eight_rows.shape[1]
    tab = np.zeros((256, w), dtype=np.uint64)
    for bit in range(8):
        step = 1 << bit
        tab[step : 2 * step] = tab[:step] ^ eight_rows[bit]
    return tab


def _sample_bin_x_rows(seed_x: bytes, p: AliquotBinParams) -> tuple[np.ndarray, list[list[int]]]:
    """
    Sample X in F_2^{n x 128} with independent column Hamming weight w_a.
    Returns (x_rows of shape (n, 2) uint64, col_positions list of 128 lists).
    """
    x_rows = np.zeros((p.n, 2), dtype=np.uint64)
    cols: list[list[int]] = []
    for j in range(p.l_a):
        pos_list = floyd_sample_indices(b"Aliquot-Bin-X|", seed_x + j.to_bytes(2, "little"), p.n, p.w_a)
        cols.append(pos_list)
        word_idx = j >> 6
        bit_val = np.uint64(1 << (j & 63))
        x_rows[pos_list, word_idx] |= bit_val
    return x_rows, cols


def _expand_bin_a_strip(seed_a: bytes, strip_idx: int, n: int) -> np.ndarray:
    """
    Expand 8-row strip `strip_idx` of unstructured A in F_2^{m x n} as `n` bytes:
    bit `b in 0..7` of `strip[c]` is entry `A[8*strip_idx + b, c]`.
    Matches `inkpool_rs::aliquot_kem` bit-for-bit!
    """
    raw = _shake256(b"Aliquot-Bin-A|" + seed_a + strip_idx.to_bytes(4, "little"), n)
    return np.frombuffer(raw, dtype=np.uint8)


class AliquotBinKEM:
    """
    Pure Unstructured F_2 Primal-Dual Matrix-LPN Aliquot-KEM (Zero Rings, Zero Trapdoors).
    """

    def __init__(self, params: AliquotBinParams | str = ALIQUOT_BIN_MED) -> None:
        if isinstance(params, str):
            params = ALIQUOT_BIN_SETS[params]
        if params.l_a != 128 or params.l_b != params.rs_n or params.m % 8 != 0 or params.n % 64 != 0:
            raise ValueError("AliquotBinKEM requires L_A=128, L_B=rs_n, 8|m, 64|n.")
        self.params = params
        self.rs = ReedSolomon256(params.rs_n, params.rs_k)

    def _pke_keygen(self, seed_a: bytes, seed_x: bytes) -> bytes:
        p = self.params
        _, cols = _sample_bin_x_rows(seed_x, p)
        b_out = np.zeros((p.m, 2), dtype=np.uint64)
        col_idx_mat = np.array(cols, dtype=np.intp)  # (128, w_a)
        n_strips = p.m // 8
        for s in range(n_strips):
            a_strip = _expand_bin_a_strip(seed_a, s, p.n)
            vals8 = np.bitwise_xor.reduce(a_strip[col_idx_mat], axis=1)  # (128,) uint8
            bits_8x128 = np.ascontiguousarray(np.unpackbits(vals8[:, None], axis=1, bitorder="little").T)  # (8, 128)
            b_out[8 * s : 8 * (s + 1)] = np.ascontiguousarray(
                np.packbits(bits_8x128, axis=1, bitorder="little")
            ).view("<u8")
        return seed_a + b_out.astype("<u8").tobytes()

    def _pke_encrypt(self, pk: bytes, mu: bytes, theta: bytes) -> bytes:
        p = self.params
        seed_a = pk[:32]
        b_rows = np.frombuffer(pk[32:], dtype="<u8").reshape(p.m, 2)

        # Sample uniform dense solvent R in F_2^{L_B x m}, stored column-major as (m, r_words) uint64
        # where r_words = ceil(L_B / 64) (1 for L_B<=64, 2 for L_B=80)
        r_words = (p.l_b + 63) // 64
        r_bytes_per_col = (p.l_b + 7) // 8
        r_raw = np.frombuffer(_shake256(b"Aliquot-Bin-R|" + theta, p.m * r_bytes_per_col), dtype=np.uint8)
        r_col_bytes = r_raw.reshape(p.m, r_bytes_per_col)
        r_cols = np.zeros((p.m, r_words), dtype=np.uint64)
        for byte_i in range(r_bytes_per_col):
            w_idx = byte_i >> 3
            shift = np.uint64((byte_i & 7) * 8)
            r_cols[:, w_idx] |= r_col_bytes[:, byte_i].astype(np.uint64) << shift
        # Mask top unused bits above L_B
        tail_bits = p.l_b & 63
        if tail_bits != 0:
            r_cols[:, r_words - 1] &= np.uint64((1 << tail_bits) - 1)

        # U_col = R * A via streaming 8-row M4RI table indexed by PUBLIC A_strip bytes!
        u_cols = np.zeros((p.n, r_words), dtype=np.uint64)
        n_strips = p.m // 8
        for s in range(n_strips):
            a_strip = _expand_bin_a_strip(seed_a, s, p.n)
            tab = _build_m4ri_table_256(r_cols[8 * s : 8 * (s + 1)])  # (256, r_words)
            u_cols ^= tab[a_strip]

        # XOR sparse ink E (each row i in 0..L_B has exact weight w_b)
        for i in range(p.l_b):
            e_pos = floyd_sample_indices(b"Aliquot-Bin-E|", theta + i.to_bytes(2, "little"), p.n, p.w_b)
            w_idx = i >> 6
            bit_val = np.uint64(1 << (i & 63))
            u_cols[e_pos, w_idx] ^= bit_val

        # Transpose u_cols (n, r_words) -> row-major U_bytes (L_B, n // 8)
        u_bits_col = np.unpackbits(
            u_cols.astype("<u8").view(np.uint8).reshape(p.n, r_words * 8), axis=1, bitorder="little"
        )[:, : p.l_b]  # (n, L_B)
        u_bytes = np.packbits(u_bits_col.T, axis=1, bitorder="little").tobytes()

        # V = R * B xor Encode(mu): B has shape (m, 2) uint64; R has shape (m, L_B) bits
        # Compute V via bit-unpacking R^T (L_B, m) or nibble-table on PUBLIC B!
        # Even faster: for each of the 16 bytes of B[r], build or use matrix multiply in uint8/uint64!
        # Since L_B <= 80 and B is (m, 2) uint64: pack R as (L_B, m//8) -> for each 8 rows of B build 256-entry table?
        # No, B is PUBLIC, so let's iterate over row i of R or use matrix mul over F_2:
        r_bits_mat = np.unpackbits(r_col_bytes, axis=1, bitorder="little")[:, : p.l_b].T  # (L_B, m) uint8
        b_bits_mat = np.unpackbits(b_rows.view(np.uint8).reshape(p.m, 16), axis=1, bitorder="little")  # (m, 128) uint8
        # Exact float64 BLAS DGEMM (max sum m <= 32768 << 2^53 -> 100% bit-exact!)
        rb_bits = (np.rint(r_bits_mat.astype(np.float64) @ b_bits_mat.astype(np.float64)).astype(np.int64) & 1).astype(np.uint8)
        rb_u64 = np.ascontiguousarray(np.packbits(rb_bits, axis=1, bitorder="little")).view("<u8")  # (L_B, 2)

        rs_cw = self.rs.encode(mu)
        enc_u64 = rm17_encode_rows_u64(rs_cw)
        v_u64 = rb_u64 ^ enc_u64
        v_bytes = v_u64.astype("<u8").tobytes()
        return u_bytes + v_bytes

    def _pke_decrypt(self, seed_x: bytes, ct: bytes) -> bytes:
        p = self.params
        u_len = p.l_b * (p.n // 8)
        u_bytes = np.frombuffer(ct[:u_len], dtype=np.uint8).reshape(p.l_b, p.n // 8)
        v_u64 = np.frombuffer(ct[u_len:], dtype="<u8").reshape(p.l_b, 2).copy()

        _, cols = _sample_bin_x_rows(seed_x, p)
        col_idx_mat = np.array(cols, dtype=np.intp)  # (128, w_a)
        u_bits = np.unpackbits(u_bytes, axis=1, bitorder="little")  # (L_B, n)
        ux_bits = np.bitwise_xor.reduce(u_bits[:, col_idx_mat], axis=2)  # (L_B, 128) uint8
        ux_u64 = np.ascontiguousarray(np.packbits(ux_bits, axis=1, bitorder="little")).view("<u8")  # (L_B, 2)

        d_u64 = v_u64 ^ ux_u64
        noisy_rs = rm17_decode_rows_u64(d_u64)
        return self.rs.decode(noisy_rs)

    # ---- Public IND-CCA2 FO KEM API ----

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(b"Aliquot-Bin-Seed|" + seed, 32)
        exp = _shake256(b"Aliquot-Bin-KG|" + raw, 96)
        seed_a, seed_x, z_rej = exp[0:32], exp[32:64], exp[64:96]
        pk = self._pke_keygen(seed_a, seed_x)
        pk_hash = _shake256(b"Aliquot-Bin-PK|" + pk, 32)
        sk = seed_x + z_rej + pk_hash + pk
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}.")
        mu = os.urandom(p.msg_bytes) if seed is None else _shake256(b"Aliquot-Bin-Mu|" + seed, p.msg_bytes)
        pk_hash = _shake256(b"Aliquot-Bin-PK|" + pk, 32)
        theta = _shake256(b"Aliquot-Bin-FO|" + pk_hash + mu, 32)
        ct = self._pke_encrypt(pk, mu, theta)
        ss = _shake256(b"Aliquot-Bin-K|" + pk_hash + mu + ct, 32)
        return ct, ss

    def decaps(self, sk: bytes, ct: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes or len(ct) != p.ct_bytes:
            raise ValueError("Invalid sk or ct length.")
        seed_x = sk[0:32]
        z_rej = sk[32:64]
        pk_hash = sk[64:96]
        pk = sk[96:]

        mu_hat = self._pke_decrypt(seed_x, ct)
        theta_hat = _shake256(b"Aliquot-Bin-FO|" + pk_hash + mu_hat, 32)
        ct_hat = self._pke_encrypt(pk, mu_hat, theta_hat)

        k_valid = _shake256(b"Aliquot-Bin-K|" + pk_hash + mu_hat + ct, 32)
        k_rej = _shake256(b"Aliquot-Bin-Rej|" + z_rej + ct, 32)
        ok = hmac.compare_digest(ct_hat, ct)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej))


# ============================================================================
# 5. Subtrack A2: Aliquot-LWR-KEM (Unstructured Matrix-LWR, Exact DFR = 0)
# ============================================================================

@dataclass(frozen=True)
class AliquotLWRParams:
    name: str
    n: int
    q: int
    p: int
    p_v: int
    h_s: int
    h_r: int
    nbar: int = 16

    @property
    def bits_p(self) -> int:
        return int(math.log2(self.p))

    @property
    def bits_pv(self) -> int:
        return int(math.log2(self.p_v))

    @property
    def pk_bytes(self) -> int:
        return 32 + (self.n * self.nbar * self.bits_p) // 8

    @property
    def sk_bytes(self) -> int:
        # seed_S (32B) + z_rej (32B) + pk_hash (32B) + pk
        return 96 + self.pk_bytes

    @property
    def ct_bytes(self) -> int:
        return (self.nbar * self.n * self.bits_p) // 8 + (self.nbar * self.nbar * self.bits_pv) // 8

    @property
    def worst_case_error(self) -> float:
        return (self.h_s + self.h_r) / 2.0 + self.p / (2.0 * self.p_v)

    @property
    def zero_dfr_guaranteed(self) -> bool:
        return self.worst_case_error < (self.p / 4.0)


ALIQUOT_LWR_TOY = AliquotLWRParams(
    name="Aliquot-LWR-Toy", n=128, q=4096, p=512, p_v=16, h_s=32, h_r=32, nbar=16
)
ALIQUOT_LWR_MED = AliquotLWRParams(
    name="Aliquot-LWR-Med", n=384, q=4096, p=512, p_v=16, h_s=96, h_r=96, nbar=16
)
ALIQUOT_LWR_128 = AliquotLWRParams(
    name="Aliquot-LWR-128", n=896, q=16384, p=1024, p_v=32, h_s=224, h_r=224, nbar=16
)

ALIQUOT_LWR_SETS: dict[str, AliquotLWRParams] = {
    p.name: p for p in (ALIQUOT_LWR_TOY, ALIQUOT_LWR_MED, ALIQUOT_LWR_128)
}


def _pack_u9(arr: np.ndarray) -> bytes:
    g = np.asarray(arr, dtype=np.uint16).reshape(-1, 8)
    out = np.empty((g.shape[0], 9), dtype=np.uint8)
    out[:, 0] = g[:, 0] & 0xFF
    out[:, 1] = ((g[:, 0] >> 8) & 0x01) | ((g[:, 1] & 0x7F) << 1)
    out[:, 2] = ((g[:, 1] >> 7) & 0x03) | ((g[:, 2] & 0x3F) << 2)
    out[:, 3] = ((g[:, 2] >> 6) & 0x07) | ((g[:, 3] & 0x1F) << 3)
    out[:, 4] = ((g[:, 3] >> 5) & 0x0F) | ((g[:, 4] & 0x0F) << 4)
    out[:, 5] = ((g[:, 4] >> 4) & 0x1F) | ((g[:, 5] & 0x07) << 5)
    out[:, 6] = ((g[:, 5] >> 3) & 0x3F) | ((g[:, 6] & 0x03) << 6)
    out[:, 7] = ((g[:, 6] >> 2) & 0x7F) | ((g[:, 7] & 0x01) << 7)
    out[:, 8] = (g[:, 7] >> 1) & 0xFF
    return out.tobytes()


def _unpack_u9(buf: bytes, shape: tuple[int, ...]) -> np.ndarray:
    r = np.frombuffer(buf, dtype=np.uint8).reshape(-1, 9).astype(np.uint16)
    g = np.empty((r.shape[0], 8), dtype=np.int32)
    g[:, 0] = r[:, 0] | ((r[:, 1] & 0x01) << 8)
    g[:, 1] = (r[:, 1] >> 1) | ((r[:, 2] & 0x03) << 7)
    g[:, 2] = (r[:, 2] >> 2) | ((r[:, 3] & 0x07) << 6)
    g[:, 3] = (r[:, 3] >> 3) | ((r[:, 4] & 0x0F) << 5)
    g[:, 4] = (r[:, 4] >> 4) | ((r[:, 5] & 0x1F) << 4)
    g[:, 5] = (r[:, 5] >> 5) | ((r[:, 6] & 0x3F) << 3)
    g[:, 6] = (r[:, 6] >> 6) | ((r[:, 7] & 0x7F) << 2)
    g[:, 7] = (r[:, 7] >> 7) | (r[:, 8] << 1)
    return g.reshape(shape)


def _pack_u10(arr: np.ndarray) -> bytes:
    g = np.asarray(arr, dtype=np.uint16).reshape(-1, 4)
    out = np.empty((g.shape[0], 5), dtype=np.uint8)
    out[:, 0] = g[:, 0] & 0xFF
    out[:, 1] = ((g[:, 0] >> 8) & 0x03) | ((g[:, 1] & 0x3F) << 2)
    out[:, 2] = ((g[:, 1] >> 6) & 0x0F) | ((g[:, 2] & 0x0F) << 4)
    out[:, 3] = ((g[:, 2] >> 4) & 0x3F) | ((g[:, 3] & 0x03) << 6)
    out[:, 4] = (g[:, 3] >> 2) & 0xFF
    return out.tobytes()


def _unpack_u10(buf: bytes, shape: tuple[int, ...]) -> np.ndarray:
    r = np.frombuffer(buf, dtype=np.uint8).reshape(-1, 5).astype(np.uint16)
    g = np.empty((r.shape[0], 4), dtype=np.int32)
    g[:, 0] = r[:, 0] | ((r[:, 1] & 0x03) << 8)
    g[:, 1] = (r[:, 1] >> 2) | ((r[:, 2] & 0x0F) << 6)
    g[:, 2] = (r[:, 2] >> 4) | ((r[:, 3] & 0x3F) << 4)
    g[:, 3] = (r[:, 3] >> 6) | (r[:, 4] << 2)
    return g.reshape(shape)


def _pack_pv(arr: np.ndarray, p_v: int) -> bytes:
    flat = np.asarray(arr, dtype=np.uint8).reshape(-1)
    if p_v == 16:
        g = flat.reshape(-1, 2)
        return ((g[:, 0] & 0x0F) | ((g[:, 1] & 0x0F) << 4)).astype(np.uint8).tobytes()
    if p_v == 32:
        g = flat.reshape(-1, 8)
        out = np.empty((g.shape[0], 5), dtype=np.uint8)
        out[:, 0] = (g[:, 0] & 0x1F) | ((g[:, 1] & 0x07) << 5)
        out[:, 1] = ((g[:, 1] >> 3) & 0x03) | ((g[:, 2] & 0x1F) << 2) | ((g[:, 3] & 0x01) << 7)
        out[:, 2] = ((g[:, 3] >> 1) & 0x0F) | ((g[:, 4] & 0x0F) << 4)
        out[:, 3] = ((g[:, 4] >> 4) & 0x01) | ((g[:, 5] & 0x1F) << 1) | ((g[:, 6] & 0x03) << 6)
        out[:, 4] = ((g[:, 6] >> 2) & 0x07) | ((g[:, 7] & 0x1F) << 3)
        return out.tobytes()
    raise ValueError(f"Unsupported p_v={p_v}")


def _unpack_pv(buf: bytes, p_v: int, shape: tuple[int, ...]) -> np.ndarray:
    raw = np.frombuffer(buf, dtype=np.uint8)
    if p_v == 16:
        g = np.empty((raw.size, 2), dtype=np.int32)
        g[:, 0] = raw & 0x0F
        g[:, 1] = (raw >> 4) & 0x0F
        return g.reshape(shape)
    if p_v == 32:
        b = raw.reshape(-1, 5)
        g = np.empty((b.shape[0], 8), dtype=np.int32)
        g[:, 0] = b[:, 0] & 0x1F
        g[:, 1] = ((b[:, 0] >> 5) & 0x07) | ((b[:, 1] & 0x03) << 3)
        g[:, 2] = (b[:, 1] >> 2) & 0x1F
        g[:, 3] = ((b[:, 1] >> 7) & 0x01) | ((b[:, 2] & 0x0F) << 1)
        g[:, 4] = ((b[:, 2] >> 4) & 0x0F) | ((b[:, 3] & 0x01) << 4)
        g[:, 5] = (b[:, 3] >> 1) & 0x1F
        g[:, 6] = ((b[:, 3] >> 6) & 0x03) | ((b[:, 4] & 0x07) << 2)
        g[:, 7] = (b[:, 4] >> 3) & 0x1F
        return g.reshape(shape)
    raise ValueError(f"Unsupported p_v={p_v}")


def _expand_lwr_matrix_a(seed_a: bytes, p: AliquotLWRParams) -> np.ndarray:
    """
    Expand purely unstructured A in Z_q^{n x n} from seed_A via SHAKE256.
    q=4096 uses 12-bit packing (3 bytes -> 2 entries); q=16384 uses 14-bit packing (7 bytes -> 4 entries).
    Matches `inkpool_rs::aliquot_kem` bit-for-bit!
    """
    n = p.n
    if p.q == 4096:
        raw = np.frombuffer(_shake256(b"Aliquot-LWR-A|" + seed_a, (n * n * 3) // 2), dtype=np.uint8)
        tr = raw.reshape(-1, 3).astype(np.int32)
        pairs = np.empty((tr.shape[0], 2), dtype=np.int32)
        pairs[:, 0] = tr[:, 0] | ((tr[:, 1] & 0x0F) << 8)
        pairs[:, 1] = (tr[:, 1] >> 4) | (tr[:, 2] << 4)
        return pairs.reshape(n, n)
    if p.q == 16384:
        raw = np.frombuffer(_shake256(b"Aliquot-LWR-A|" + seed_a, (n * n * 7) // 4), dtype=np.uint8)
        r = raw.reshape(-1, 7).astype(np.int32)
        quads = np.empty((r.shape[0], 4), dtype=np.int32)
        quads[:, 0] = r[:, 0] | ((r[:, 1] & 0x3F) << 8)
        quads[:, 1] = (r[:, 1] >> 6) | (r[:, 2] << 2) | ((r[:, 3] & 0x0F) << 10)
        quads[:, 2] = (r[:, 3] >> 4) | (r[:, 4] << 4) | ((r[:, 5] & 0x03) << 12)
        quads[:, 3] = (r[:, 5] >> 2) | (r[:, 6] << 6)
        return quads.reshape(n, n)
    raise ValueError(f"Unsupported q={p.q}")


def _sample_lwr_s(seed_s: bytes, p: AliquotLWRParams) -> np.ndarray:
    """Sample S in {-1, 0, 1}^{n x nbar} with each column having exact L1 weight h_s."""
    s_mat = np.empty((p.n, p.nbar), dtype=np.int32)
    for j in range(p.nbar):
        s_mat[:, j] = floyd_sample_ternary_col(b"Aliquot-LWR-S|", seed_s + j.to_bytes(2, "little"), p.n, p.h_s)
    return s_mat


def _sample_lwr_r(theta: bytes, p: AliquotLWRParams) -> np.ndarray:
    """Sample R in {-1, 0, 1}^{nbar x n} with each row having exact L1 weight h_r."""
    r_mat = np.empty((p.nbar, p.n), dtype=np.int32)
    for i in range(p.nbar):
        r_mat[i, :] = floyd_sample_ternary_col(b"Aliquot-LWR-R|", theta + i.to_bytes(2, "little"), p.n, p.h_r)
    return r_mat


class AliquotLWRKEM:
    """
    Unstructured Matrix-LWR Aliquot-KEM (Zero Cyclic Rings, Exact Deterministic DFR = 0).
    """

    def __init__(self, params: AliquotLWRParams | str = ALIQUOT_LWR_128) -> None:
        if isinstance(params, str):
            params = ALIQUOT_LWR_SETS[params]
        if not params.zero_dfr_guaranteed:
            raise ValueError(f"Parameter set {params.name} violates Zero-DFR margin!")
        self.params = params

    def _pack_p_mat(self, mat: np.ndarray) -> bytes:
        return _pack_u9(mat) if self.params.p == 512 else _pack_u10(mat)

    def _unpack_p_mat(self, buf: bytes, shape: tuple[int, ...]) -> np.ndarray:
        return _unpack_u9(buf, shape) if self.params.p == 512 else _unpack_u10(buf, shape)

    def _pke_keygen(self, seed_a: bytes, seed_s: bytes) -> bytes:
        p = self.params
        mat_a = _expand_lwr_matrix_a(seed_a, p)
        s_mat = _sample_lwr_s(seed_s, p)
        as_prod = np.rint(mat_a.astype(np.float64) @ s_mat.astype(np.float64)).astype(np.int64) % p.q
        shift = p.q // p.p
        b_mat = ((as_prod + (shift >> 1)) // shift) % p.p
        return seed_a + self._pack_p_mat(b_mat)

    def _pke_encrypt(self, pk: bytes, m32: bytes, theta: bytes) -> bytes:
        p = self.params
        seed_a = pk[:32]
        b_mat = self._unpack_p_mat(pk[32:], (p.n, p.nbar))
        mat_a = _expand_lwr_matrix_a(seed_a, p)
        r_mat = _sample_lwr_r(theta, p)

        ra_prod = np.rint(r_mat.astype(np.float64) @ mat_a.astype(np.float64)).astype(np.int64) % p.q
        shift_qp = p.q // p.p
        u_mat = ((ra_prod + (shift_qp >> 1)) // shift_qp) % p.p

        rb_mat = np.rint(r_mat.astype(np.float64) @ b_mat.astype(np.float64)).astype(np.int64) % p.p
        m_bits = np.unpackbits(np.frombuffer(m32, dtype=np.uint8), bitorder="little").reshape(p.nbar, p.nbar).astype(np.int64)
        w_enc = (rb_mat + (p.p // 2) * m_bits) % p.p
        shift_ppv = p.p // p.p_v
        v_mat = ((w_enc + (shift_ppv >> 1)) // shift_ppv) % p.p_v
        return self._pack_p_mat(u_mat) + _pack_pv(v_mat, p.p_v)

    def _pke_decrypt(self, seed_s: bytes, ct: bytes) -> bytes:
        p = self.params
        u_len = (p.nbar * p.n * p.bits_p) // 8
        u_mat = self._unpack_p_mat(ct[:u_len], (p.nbar, p.n))
        v_mat = _unpack_pv(ct[u_len:], p.p_v, (p.nbar, p.nbar))
        s_mat = _sample_lwr_s(seed_s, p)

        us_mat = np.rint(u_mat.astype(np.float64) @ s_mat.astype(np.float64)).astype(np.int64) % p.p
        v_lift = (v_mat * (p.p // p.p_v)) % p.p
        diff = (v_lift - us_mat) % p.p
        half_p = p.p // 2
        centered = ((diff + half_p) % p.p) - half_p
        m_bits_hat = (np.abs(centered) >= (p.p // 4)).astype(np.uint8).reshape(-1)
        return np.packbits(m_bits_hat, bitorder="little").tobytes()

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(b"Aliquot-LWR-Seed|" + seed, 32)
        exp = _shake256(b"Aliquot-LWR-KG|" + raw, 96)
        seed_a, seed_s, z_rej = exp[0:32], exp[32:64], exp[64:96]
        pk = self._pke_keygen(seed_a, seed_s)
        pk_hash = _shake256(b"Aliquot-LWR-PK|" + pk, 32)
        sk = seed_s + z_rej + pk_hash + pk
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}.")
        mu = os.urandom(32) if seed is None else _shake256(b"Aliquot-LWR-Mu|" + seed, 32)
        pk_hash = _shake256(b"Aliquot-LWR-PK|" + pk, 32)
        theta = _shake256(b"Aliquot-LWR-FO|" + pk_hash + mu, 32)
        ct = self._pke_encrypt(pk, mu, theta)
        ss = _shake256(b"Aliquot-LWR-K|" + pk_hash + mu + ct, 32)
        return ct, ss

    def decaps(self, sk: bytes, ct: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes or len(ct) != p.ct_bytes:
            raise ValueError("Invalid sk or ct length.")
        seed_s = sk[0:32]
        z_rej = sk[32:64]
        pk_hash = sk[64:96]
        pk = sk[96:]

        mu_hat = self._pke_decrypt(seed_s, ct)
        theta_hat = _shake256(b"Aliquot-LWR-FO|" + pk_hash + mu_hat, 32)
        ct_hat = self._pke_encrypt(pk, mu_hat, theta_hat)

        k_valid = _shake256(b"Aliquot-LWR-K|" + pk_hash + mu_hat + ct, 32)
        k_rej = _shake256(b"Aliquot-LWR-Rej|" + z_rej + ct, 32)
        ok = hmac.compare_digest(ct_hat, ct)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej))


# ============================================================================
# 6. Subtrack A3: Aliquot-Dual-KEM (Primary Surviving Structure-Free KEM)
# ============================================================================

@dataclass(frozen=True)
class AliquotDualParams:
    name: str
    lwr: AliquotLWRParams
    binary: AliquotBinParams

    @property
    def pk_bytes(self) -> int:
        return self.lwr.pk_bytes + self.binary.pk_bytes

    @property
    def sk_bytes(self) -> int:
        # seed_s (32) + seed_x (32) + z_rej (32) + pk_hash (32) + pk
        return 128 + self.pk_bytes

    @property
    def ct_bytes(self) -> int:
        return self.lwr.ct_bytes + self.binary.ct_bytes


ALIQUOT_DUAL_TOY = AliquotDualParams("Aliquot-Dual-KEM-Toy", ALIQUOT_LWR_TOY, ALIQUOT_BIN_TOY)
ALIQUOT_DUAL_MED = AliquotDualParams("Aliquot-Dual-KEM-Med", ALIQUOT_LWR_MED, ALIQUOT_BIN_MED)
ALIQUOT_DUAL_128 = AliquotDualParams("Aliquot-Dual-KEM-128", ALIQUOT_LWR_128, ALIQUOT_BIN_128)

ALIQUOT_DUAL_SETS: dict[str, AliquotDualParams] = {
    p.name: p for p in (ALIQUOT_DUAL_TOY, ALIQUOT_DUAL_MED, ALIQUOT_DUAL_128)
}


class AliquotDualKEM:
    """
    Primary Surviving Structure-Free Dual-Hardness KEM:
    Split-PRF Cross-Bound Fujisaki-Okamoto combiner over
      Leg 1: Unstructured Matrix-LWR (`AliquotLWRKEM`, DFR = 0)
      Leg 2: Pure Unstructured F_2 Matrix-LPN (`AliquotBinKEM`, Theorem 5.7 O_SVP immune).
    Zero cyclic/cyclotomic rings, zero algebraic trapdoors.
    """

    def __init__(self, params: AliquotDualParams | str = ALIQUOT_DUAL_128) -> None:
        if isinstance(params, str):
            params = ALIQUOT_DUAL_SETS[params]
        self.params = params
        self.leg1 = AliquotLWRKEM(params.lwr)
        self.leg2 = AliquotBinKEM(params.binary)

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(b"Aliquot-Dual-Seed|" + seed, 32)
        exp = _shake256(b"Aliquot-Dual-KG|" + raw, 160)
        seed_a1, seed_s, seed_a2, seed_x, z_rej = (
            exp[0:32], exp[32:64], exp[64:96], exp[96:128], exp[128:160]
        )
        pk1 = self.leg1._pke_keygen(seed_a1, seed_s)
        pk2 = self.leg2._pke_keygen(seed_a2, seed_x)
        pk = pk1 + pk2
        pk_hash = _shake256(b"Aliquot-PK|" + pk, 32)
        sk = seed_s + seed_x + z_rej + pk_hash + pk
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}.")
        m = os.urandom(32) if seed is None else _shake256(b"Aliquot-Dual-M|" + seed, 32)
        pk_hash = _shake256(b"Aliquot-PK|" + pk, 32)

        split = _shake256(b"Aliquot-Split|" + pk_hash + m, 32 + p.binary.msg_bytes)
        m1, m2 = split[:32], split[32:]
        coins = _shake256(b"Aliquot-Coins|" + pk_hash + m1 + m2, 64)
        theta1, theta2 = coins[:32], coins[32:64]

        pk1 = pk[: p.lwr.pk_bytes]
        pk2 = pk[p.lwr.pk_bytes :]
        ct1 = self.leg1._pke_encrypt(pk1, m1, theta1)
        ct2 = self.leg2._pke_encrypt(pk2, m2, theta2)
        ct = ct1 + ct2
        ss = _shake256(b"Aliquot-K|" + pk_hash + m1 + m2 + ct, 32)
        return ct, ss

    def decaps(self, sk: bytes, ct: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes or len(ct) != p.ct_bytes:
            raise ValueError("Invalid sk or ct length.")
        seed_s = sk[0:32]
        seed_x = sk[32:64]
        z_rej = sk[64:96]
        pk_hash = sk[96:128]
        pk = sk[128:]
        pk1 = pk[: p.lwr.pk_bytes]
        pk2 = pk[p.lwr.pk_bytes :]
        ct1 = ct[: p.lwr.ct_bytes]
        ct2 = ct[p.lwr.ct_bytes :]

        m1_hat = self.leg1._pke_decrypt(seed_s, ct1)
        m2_hat = self.leg2._pke_decrypt(seed_x, ct2)

        coins_hat = _shake256(b"Aliquot-Coins|" + pk_hash + m1_hat + m2_hat, 64)
        theta1_hat, theta2_hat = coins_hat[:32], coins_hat[32:64]
        ct1_hat = self.leg1._pke_encrypt(pk1, m1_hat, theta1_hat)
        ct2_hat = self.leg2._pke_encrypt(pk2, m2_hat, theta2_hat)

        k_valid = _shake256(b"Aliquot-K|" + pk_hash + m1_hat + m2_hat + ct, 32)
        k_rej = _shake256(b"Aliquot-Rej|" + z_rej + ct, 32)
        ok = hmac.compare_digest(ct1_hat + ct2_hat, ct)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej))
