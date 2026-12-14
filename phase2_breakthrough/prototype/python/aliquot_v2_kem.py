"""
Aliquot-v2-KEM: Unsegregated Odd 2-Hop Sparse Expander Solvent Binary Matrix-LPN KEM (Axis 1B)
+ Spin-Glass Confidence-Erasure FWHT Forney RS[68, 32] Amplifier (Breakthrough 1C)
+ Dual-Hardness Structure-Free `Aliquot-v2-Dual-KEM-128`.

Synchronized with Theorem P2-1, P2-2, Breakthrough 1C & Red-Team #20/#21/#25/#26:
  - Pure F_2 arithmetic (`q = 2` -> global Shannon FOM optimum under Punctured Sub-Lattice O_SVP!).
  - Zero cyclic/cyclotomic/quasi-cyclic rings (`0` DOOM ring penalty); zero algebraic trapdoors.
  - Unsegregated Rectangular Odd 2-Hop Cascade `A = H_1 * H_2 mod 2` (#26.2):
      * `H_1 in F_2^{m x n}`, `H_2 in F_2^{n x n}` with exact ODD row weight `d_1 = d_2 = 165`
        sampled uniformly across all `n` columns via unsegregated `u16` Floyd subset sampling
        (`H_1*1 = 1 != 0`, `H_2*1 = 1 != 0`, zero-col prob `< 2^-103`, `E[d_eff] = 18,468`,
        single-row Krawtchouk bias `2^-176.4`, streamed XOF `= 30.94 MB` vs `256 MB`!).
  - Supports BOTH:
      1. `Aliquot-v2-Expander-128` (`d1=d2=165`, `L_B=68`, `RS[68, 32]` + Spin-Glass Confidence-Erasure
         FWHT `tau_conf=44` + Forney erasure-error decoding -> exact trinomial `DFR <= 2^-143.61`,
         `ct = 558,144 B`, saving **98.5 KB** vs Phase 1 `656,640 B`!).
      2. `Aliquot-v2-Expander-128-HardRS74` (`d1=d2=161`, `L_B=74`, hard-decision `RS[74, 32]`,
         `tau_conf=0` -> `DFR <= 2^-131.7`, `ct = 607,392 B`).

Bit-for-bit deterministic wire parity with `inkpool_v2_rs::aliquot_v2_kem`.
"""

from __future__ import annotations

import hashlib
import hmac
import os
import sys
from dataclasses import dataclass
from pathlib import Path

import numpy as np

PHASE1_PY = Path(__file__).resolve().parents[3] / "prototype" / "python"
if str(PHASE1_PY) not in sys.path:
    sys.path.insert(0, str(PHASE1_PY))

from aliquot_kem import (  # noqa: E402
    _GF_EXP,
    _GF_LOG,
    ALIQUOT_LWR_128,
    ALIQUOT_LWR_MED,
    ALIQUOT_LWR_TOY,
    AliquotLWRKEM,
    AliquotLWRParams,
    ReedSolomon256,
    floyd_sample_indices,
    gf_div,
    gf_mul,
    rm17_encode_rows_u64,
)


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _shake128(data: bytes, length: int) -> bytes:
    return hashlib.shake_128(data).digest(length)


def rs_decode_erasure_error(rs: ReedSolomon256, cw: bytes, erased_flags: list[bool]) -> bytes:
    """
    Blahut / Forney Erasure-and-Error Berlekamp-Massey Reed-Solomon decoder over GF(256) (poly 0x11D).
    Corrects any `s` erasures + `t_err` unknown byte errors satisfying `s + 2 * t_err <= n_par`!
    Matches `inkpool_v2_rs::gf256_ct::ReedSolomonCt::decode_erasure_ct` bit-for-bit!
    """
    if len(cw) != rs.n or len(erased_flags) != rs.n:
        raise ValueError("Invalid codeword or erasure flags length.")
    r = list(cw)
    nsym = rs.n_par

    # Cap active erasures at nsym in deterministic left-to-right order (matches CT Rust!)
    erased_pos: list[int] = []
    for pos, flg in enumerate(erased_flags):
        if flg and len(erased_pos) < nsym:
            erased_pos.append(pos)
    s_eras = len(erased_pos)

    # 1. Syndromes S_j = r(alpha^j) for j = 0 .. 2t - 1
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
        return bytes(r[: rs.k])

    # 2. Initialize C(x) = Gamma(x) = prod_{pos in erased} (1 + X_pos * x)
    C = [1] + [0] * nsym
    for pos in erased_pos:
        x_loc = _GF_EXP[(rs.n - 1 - pos) % 255]
        for k in range(nsym, 0, -1):
            if C[k - 1] != 0:
                C[k] ^= gf_mul(C[k - 1], x_loc)

    B = C.copy()
    L_err = 0
    m_step = 1
    b_prev = 1

    # 3. Erasure-initialized Berlekamp-Massey over steps s_eras .. nsym - 1
    for step in range(s_eras, nsym):
        L_tot = s_eras + L_err
        d = synd[step]
        for i in range(1, L_tot + 1):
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
            if 2 * L_err <= (step - s_eras):
                L_err = (step - s_eras) + 1 - L_err
                B = T
                b_prev = d
                m_step = 1
            else:
                m_step += 1

    L_tot = s_eras + L_err
    if s_eras + 2 * L_err > nsym:
        return bytes(r[: rs.k])

    # 4. Error-and-erasure evaluator Omega(x) = (S(x) * C(x)) mod x^{2t}
    omega = [0] * nsym
    for i in range(L_tot + 1):
        ci = C[i]
        if ci == 0:
            continue
        lci = _GF_LOG[ci]
        for j in range(nsym - i):
            sj = synd[j]
            if sj != 0:
                omega[i + j] ^= _GF_EXP[lci + _GF_LOG[sj]]

    c_deriv = [C[i] for i in range(1, L_tot + 1, 2)]

    # 5. Chien search + Forney correction over all positions 0 .. N - 1
    for pos in range(rs.n):
        p_exp = rs.n - 1 - pos
        x_inv = _GF_EXP[(255 - p_exp) % 255]
        c_val = C[0]
        xk = 1
        for i in range(1, L_tot + 1):
            xk = gf_mul(xk, x_inv)
            if C[i] != 0:
                c_val ^= gf_mul(C[i], xk)
        if c_val == 0:
            om_val = 0
            xk = 1
            for i in range(nsym):
                if omega[i] != 0:
                    om_val ^= gf_mul(omega[i], xk)
                xk = gf_mul(xk, x_inv)
            x_inv2 = gf_mul(x_inv, x_inv)
            cd_val = 0
            xk2 = 1
            for coeff in c_deriv:
                if coeff != 0:
                    cd_val ^= gf_mul(coeff, xk2)
                xk2 = gf_mul(xk2, x_inv2)
            if cd_val != 0:
                x_loc = _GF_EXP[p_exp % 255]
                r[pos] ^= gf_div(gf_mul(x_loc, om_val), cd_val)

    return bytes(r[: rs.k])


def rm17_decode_confidence_erasure_rows_u64(rows_u64: np.ndarray, tau_conf: int) -> tuple[bytes, list[bool]]:
    """
    7-stage FWHT ML decoder for RM(1, 7) with Spin-Glass Confidence-Erasure flag (`|W_peak| < tau_conf`).
     note: Strict tie-breaking (`best_abs < abs_val` in ascending `u in 0..128` order -> `np.argmax`!).
    """
    n_rows = rows_u64.shape[0]
    raw_bytes = np.ascontiguousarray(rows_u64, dtype="<u8").view(np.uint8).reshape(n_rows, 16)
    bits = np.unpackbits(raw_bytes, axis=1, bitorder="little")
    h = 1 - 2 * bits.astype(np.int32)
    for stage in range(7):
        step = 1 << stage
        h = h.reshape(n_rows, 128 // (2 * step), 2, step)
        u = h[:, :, 0, :].copy()
        v = h[:, :, 1, :].copy()
        h[:, :, 0, :] = u + v
        h[:, :, 1, :] = u - v
    w_spec = h.reshape(n_rows, 128)
    abs_spec = np.abs(w_spec)
    beta_hat = np.argmax(abs_spec, axis=1)
    best_abs = abs_spec[np.arange(n_rows), beta_hat]
    peaks = w_spec[np.arange(n_rows), beta_hat]
    b0_hat = (peaks < 0).astype(np.uint8)
    syms = ((beta_hat.astype(np.uint8) << 1) | b0_hat).tobytes()
    erased = [bool(int(a) < tau_conf) for a in best_abs]
    return syms, erased


@dataclass(frozen=True)
class AliquotExpanderParams:
    name: str
    n: int
    m: int
    w_a: int
    w_b: int
    d1: int
    d2: int
    l_a: int
    l_b: int
    rs_n: int
    rs_k: int
    tau_conf: int = 0

    @property
    def msg_bytes(self) -> int:
        return self.rs_k

    @property
    def pk_bytes(self) -> int:
        return 32 + self.m * (self.l_a // 8)

    @property
    def sk_bytes(self) -> int:
        return 96 + self.pk_bytes

    @property
    def ct_bytes(self) -> int:
        return self.l_b * (self.n // 8) + self.l_b * (self.l_a // 8)

    @property
    def streamed_xof_mb(self) -> float:
        return round((self.m * self.d1 + self.n * self.d2) * 2 / (1024.0 * 1024.0), 4)


ALIQUOT_EXP_TOY = AliquotExpanderParams(
    name="Aliquot-v2-Expander-Toy",
    n=1024,
    m=512,
    w_a=14,
    w_b=14,
    d1=25,
    d2=25,
    l_a=128,
    l_b=64,
    rs_n=64,
    rs_k=32,
    tau_conf=44,
)

ALIQUOT_EXP_MED = AliquotExpanderParams(
    name="Aliquot-v2-Expander-Med",
    n=4096,
    m=2048,
    w_a=34,
    w_b=34,
    d1=45,
    d2=45,
    l_a=128,
    l_b=64,
    rs_n=64,
    rs_k=32,
    tau_conf=44,
)

ALIQUOT_EXP_128 = AliquotExpanderParams(
    name="Aliquot-v2-Expander-128",
    n=65536,
    m=32768,
    w_a=148,
    w_b=148,
    d1=165,
    d2=165,
    l_a=128,
    l_b=68,
    rs_n=68,
    rs_k=32,
    tau_conf=44,  # Breakthrough 1C: Spin-Glass Confidence-Erasure FWHT -> ct = 558,144 B (-98.5 KB!), DFR <= 2^-143.61!
)

ALIQUOT_EXP_128_RS74 = AliquotExpanderParams(
    name="Aliquot-v2-Expander-128-RS74",
    n=65536,
    m=32768,
    w_a=148,
    w_b=148,
    d1=161,
    d2=161,
    l_a=128,
    l_b=74,
    rs_n=74,
    rs_k=32,
    tau_conf=0,  # Hard-decision RS[74, 32] reference -> ct = 607,392 B, DFR <= 2^-131.7
)

ALIQUOT_EXP_SETS: dict[str, AliquotExpanderParams] = {
    p.name: p for p in (ALIQUOT_EXP_TOY, ALIQUOT_EXP_MED, ALIQUOT_EXP_128, ALIQUOT_EXP_128_RS74)
}


_SEEN_CACHE: dict[tuple[int, int], np.ndarray] = {}


def _expand_unsegregated_floyd_chunk(
    tag: bytes, seed_a: bytes, row_start: int, n_rows: int, n_cols: int, degree: int
) -> np.ndarray:
    """
    Unsegregated exact-`degree` uniform subset sampler over `0..n_cols` (#26.2):
    For each row `r`, squeezes `2 * degree` bytes (`degree` u16s) from `SHAKE128(tag || seed_a || r_u32_le)`
    and runs vectorized Robert Floyd fixed-weight sampling:
      `r_pos = (u16_val * (i + 1)) >> 16` for `i = n_cols - degree + k`.
    Uses a cached boolean scratchpad cleared ONLY at the `degree` touched positions per row!
    """
    row_bytes = 2 * degree
    buf = bytearray(n_rows * row_bytes)
    prefix = tag + seed_a
    for loc in range(n_rows):
        r = row_start + loc
        buf[loc * row_bytes : (loc + 1) * row_bytes] = _shake128(prefix + r.to_bytes(4, "little"), row_bytes)
    u16_mat = np.frombuffer(buf, dtype="<u2").reshape(n_rows, degree).astype(np.uint32)

    key = (n_rows, n_cols)
    seen = _SEEN_CACHE.get(key)
    if seen is None:
        seen = np.zeros(key, dtype=np.bool_)
        _SEEN_CACHE[key] = seen

    out = np.empty((n_rows, degree), dtype=np.uint32)
    rows_ar = np.arange(n_rows, dtype=np.intp)
    start = n_cols - degree
    for k in range(degree):
        i = start + k
        r_pos = (u16_mat[:, k] * (i + 1)) >> 16
        coll = seen[rows_ar, r_pos]
        val = np.where(coll, i, r_pos)
        seen[rows_ar, val] = True
        out[:, k] = val
    seen[rows_ar[:, None], out] = False
    return out


def _sample_x_rows_u64(seed_x: bytes, n: int, w_a: int, l_a: int = 128) -> np.ndarray:
    x_rows = np.zeros((n, 2), dtype=np.uint64)
    for j in range(l_a):
        pos = floyd_sample_indices(b"AliquotV2-Exp-X|", seed_x + j.to_bytes(2, "little"), n, w_a)
        x_rows[pos, j >> 6] |= np.uint64(1 << (j & 63))
    return x_rows


class AliquotExpanderKEM:
    """
    Unsegregated Odd 2-Hop Sparse Expander Solvent + Spin-Glass Confidence-Erasure KEM.
    """

    def __init__(self, params: AliquotExpanderParams | str = ALIQUOT_EXP_128) -> None:
        if isinstance(params, str):
            params = ALIQUOT_EXP_SETS[params]
        if params.d1 % 2 == 0 or params.d2 % 2 == 0:
            raise ValueError("d1 and d2 MUST be odd to prevent H * 1 = 0 mod 2 rank deficiency!")
        if params.l_a != 128 or params.l_b != params.rs_n or params.m % 4 != 0 or params.n % 64 != 0:
            raise ValueError("Invalid AliquotExpanderParams alignment.")
        self.params = params
        self.rs = ReedSolomon256(params.rs_n, params.rs_k)

    def _pke_keygen(self, seed_a: bytes, seed_x: bytes) -> bytes:
        p = self.params
        x_rows = _sample_x_rows_u64(seed_x, p.n, p.w_a, p.l_a)

        z_rows = np.zeros((p.n, 2), dtype=np.uint64)
        chunk = min(512, p.n)
        for r0 in range(0, p.n, chunk):
            cnt = min(chunk, p.n - r0)
            idx2 = _expand_unsegregated_floyd_chunk(b"AliquotV2-H2|", seed_a, r0, cnt, p.n, p.d2)
            z_rows[r0 : r0 + cnt] = np.bitwise_xor.reduce(x_rows[idx2], axis=1)

        b_rows = np.zeros((p.m, 2), dtype=np.uint64)
        chunk_m = min(512, p.m)
        for r0 in range(0, p.m, chunk_m):
            cnt = min(chunk_m, p.m - r0)
            idx1 = _expand_unsegregated_floyd_chunk(b"AliquotV2-H1|", seed_a, r0, cnt, p.n, p.d1)
            b_rows[r0 : r0 + cnt] = np.bitwise_xor.reduce(z_rows[idx1], axis=1)

        return seed_a + b_rows.astype("<u8").tobytes()

    def _pke_encrypt(self, pk: bytes, mu: bytes, theta: bytes) -> bytes:
        p = self.params
        seed_a = pk[:32]
        b_rows = np.frombuffer(pk[32:], dtype="<u8").reshape(p.m, 2)

        r_bytes_per_col = (p.l_b + 7) // 8
        r_raw = np.frombuffer(_shake256(b"AliquotV2-Exp-R|" + theta, p.m * r_bytes_per_col), dtype=np.uint8)
        r_col_bytes = r_raw.reshape(p.m, r_bytes_per_col)
        r_cols = np.zeros((p.m, 2), dtype=np.uint64)
        for bi in range(r_bytes_per_col):
            w_idx = bi >> 3
            shift = np.uint64((bi & 7) * 8)
            r_cols[:, w_idx] |= r_col_bytes[:, bi].astype(np.uint64) << shift
        if p.l_b <= 64:
            if p.l_b < 64:
                r_cols[:, 0] &= np.uint64((1 << p.l_b) - 1)
            r_cols[:, 1] = 0
        else:
            r_cols[:, 1] &= np.uint64((1 << (p.l_b - 64)) - 1)

        w_cols = np.zeros((p.n, 2), dtype=np.uint64)
        chunk_m = min(512, p.m)
        for r0 in range(0, p.m, chunk_m):
            cnt = min(chunk_m, p.m - r0)
            idx1 = _expand_unsegregated_floyd_chunk(b"AliquotV2-H1|", seed_a, r0, cnt, p.n, p.d1)
            vals = np.repeat(r_cols[r0 : r0 + cnt, :], p.d1, axis=0)
            flat_idx = idx1.reshape(-1)
            np.bitwise_xor.at(w_cols[:, 0], flat_idx, vals[:, 0])
            if p.l_b > 64:
                np.bitwise_xor.at(w_cols[:, 1], flat_idx, vals[:, 1])

        u_cols = np.zeros((p.n, 2), dtype=np.uint64)
        chunk_n = min(512, p.n)
        for r0 in range(0, p.n, chunk_n):
            cnt = min(chunk_n, p.n - r0)
            idx2 = _expand_unsegregated_floyd_chunk(b"AliquotV2-H2|", seed_a, r0, cnt, p.n, p.d2)
            vals = np.repeat(w_cols[r0 : r0 + cnt, :], p.d2, axis=0)
            flat_idx = idx2.reshape(-1)
            np.bitwise_xor.at(u_cols[:, 0], flat_idx, vals[:, 0])
            if p.l_b > 64:
                np.bitwise_xor.at(u_cols[:, 1], flat_idx, vals[:, 1])

        for i in range(p.l_b):
            e_pos = floyd_sample_indices(b"AliquotV2-Exp-E|", theta + i.to_bytes(2, "little"), p.n, p.w_b)
            u_cols[e_pos, i >> 6] ^= np.uint64(1 << (i & 63))

        u_bits_col = np.unpackbits(
            u_cols.astype("<u8").view(np.uint8).reshape(p.n, 16), axis=1, bitorder="little"
        )[:, : p.l_b]
        u_bytes = np.packbits(u_bits_col.T, axis=1, bitorder="little").tobytes()

        r_bits_mat = np.unpackbits(r_col_bytes, axis=1, bitorder="little")[:, : p.l_b].T
        b_bits_mat = np.unpackbits(b_rows.view(np.uint8).reshape(p.m, 16), axis=1, bitorder="little")
        rb_bits = (np.rint(r_bits_mat.astype(np.float64) @ b_bits_mat.astype(np.float64)).astype(np.int64) & 1).astype(
            np.uint8
        )
        rb_u64 = np.ascontiguousarray(np.packbits(rb_bits, axis=1, bitorder="little")).view("<u8")

        rs_cw = self.rs.encode(mu)
        enc_u64 = rm17_encode_rows_u64(rs_cw)
        v_bytes = (rb_u64 ^ enc_u64).astype("<u8").tobytes()
        return u_bytes + v_bytes

    def _pke_decrypt(self, seed_x: bytes, ct: bytes) -> bytes:
        p = self.params
        u_len = p.l_b * (p.n // 8)
        u_bytes = np.frombuffer(ct[:u_len], dtype=np.uint8).reshape(p.l_b, p.n // 8)
        v_u64 = np.frombuffer(ct[u_len:], dtype="<u8").reshape(p.l_b, 2).copy()

        cols = [
            floyd_sample_indices(b"AliquotV2-Exp-X|", seed_x + j.to_bytes(2, "little"), p.n, p.w_a)
            for j in range(p.l_a)
        ]
        col_idx_mat = np.array(cols, dtype=np.intp)
        u_bits = np.unpackbits(u_bytes, axis=1, bitorder="little")
        ux_bits = np.bitwise_xor.reduce(u_bits[:, col_idx_mat], axis=2)
        ux_u64 = np.ascontiguousarray(np.packbits(ux_bits, axis=1, bitorder="little")).view("<u8")

        d_u64 = v_u64 ^ ux_u64
        noisy_rs, erased_flags = rm17_decode_confidence_erasure_rows_u64(d_u64, p.tau_conf)
        if p.tau_conf > 0:
            return rs_decode_erasure_error(self.rs, noisy_rs, erased_flags)
        return self.rs.decode(noisy_rs)

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(b"AliquotV2-Exp-Seed|" + seed, 32)
        exp = _shake256(b"AliquotV2-Exp-KG|" + raw, 96)
        seed_a, seed_x, z_rej = exp[0:32], exp[32:64], exp[64:96]
        pk = self._pke_keygen(seed_a, seed_x)
        pk_hash = _shake256(b"AliquotV2-Exp-PK|" + pk, 32)
        sk = seed_x + z_rej + pk_hash + pk
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}.")
        mu = os.urandom(p.msg_bytes) if seed is None else _shake256(b"AliquotV2-Exp-Mu|" + seed, p.msg_bytes)
        pk_hash = _shake256(b"AliquotV2-Exp-PK|" + pk, 32)
        theta = _shake256(b"AliquotV2-Exp-FO|" + pk_hash + mu, 32)
        ct = self._pke_encrypt(pk, mu, theta)
        ss = _shake256(b"AliquotV2-Exp-K|" + pk_hash + mu + ct, 32)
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
        theta_hat = _shake256(b"AliquotV2-Exp-FO|" + pk_hash + mu_hat, 32)
        ct_hat = self._pke_encrypt(pk, mu_hat, theta_hat)

        k_valid = _shake256(b"AliquotV2-Exp-K|" + pk_hash + mu_hat + ct, 32)
        k_rej = _shake256(b"AliquotV2-Exp-Rej|" + z_rej + ct, 32)
        ok = hmac.compare_digest(ct_hat, ct)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej))


@dataclass(frozen=True)
class AliquotV2DualParams:
    name: str
    lwr: AliquotLWRParams
    expander: AliquotExpanderParams

    @property
    def pk_bytes(self) -> int:
        return self.lwr.pk_bytes + self.expander.pk_bytes

    @property
    def sk_bytes(self) -> int:
        return 128 + self.pk_bytes

    @property
    def ct_bytes(self) -> int:
        return self.lwr.ct_bytes + self.expander.ct_bytes


ALIQUOT_V2_DUAL_TOY = AliquotV2DualParams("Aliquot-v2-Dual-KEM-Toy", ALIQUOT_LWR_TOY, ALIQUOT_EXP_TOY)
ALIQUOT_V2_DUAL_MED = AliquotV2DualParams("Aliquot-v2-Dual-KEM-Med", ALIQUOT_LWR_MED, ALIQUOT_EXP_MED)
ALIQUOT_V2_DUAL_128 = AliquotV2DualParams("Aliquot-v2-Dual-KEM-128", ALIQUOT_LWR_128, ALIQUOT_EXP_128)


class AliquotV2DualKEM:
    """
    Phase 2 Dual-Oracle Structure-Free KEM (`Aliquot-LWR` + `Aliquot-v2-Expander`)
    under Split-PRF Cross-Bound Fujisaki-Okamoto IND-CCA2.
    """

    def __init__(self, params: AliquotV2DualParams = ALIQUOT_V2_DUAL_128) -> None:
        self.params = params
        self.leg1 = AliquotLWRKEM(params.lwr)
        self.leg2 = AliquotExpanderKEM(params.expander)

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(b"AliquotV2-Dual-Seed|" + seed, 32)
        exp = _shake256(b"AliquotV2-Dual-KG|" + raw, 160)
        seed_a1, seed_s, seed_a2, seed_x, z_rej = exp[0:32], exp[32:64], exp[64:96], exp[96:128], exp[128:160]

        pk1 = self.leg1._pke_keygen(seed_a1, seed_s)
        pk2 = self.leg2._pke_keygen(seed_a2, seed_x)
        pk = pk1 + pk2
        pk_hash = _shake256(b"AliquotV2-Dual-PK|" + pk, 32)
        sk = seed_s + seed_x + z_rej + pk_hash + pk
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}.")
        m = os.urandom(32) if seed is None else _shake256(b"AliquotV2-Dual-M|" + seed, 32)
        pk_hash = _shake256(b"AliquotV2-Dual-PK|" + pk, 32)

        m2_len = p.expander.msg_bytes
        split = _shake256(b"AliquotV2-Split|" + pk_hash + m, 32 + m2_len)
        m1, m2 = split[:32], split[32:]
        coins = _shake256(b"AliquotV2-Coins|" + pk_hash + m1 + m2, 64)
        theta1, theta2 = coins[:32], coins[32:]

        pk1 = pk[: p.lwr.pk_bytes]
        pk2 = pk[p.lwr.pk_bytes :]
        ct1 = self.leg1._pke_encrypt(pk1, m1, theta1)
        ct2 = self.leg2._pke_encrypt(pk2, m2, theta2)
        ct = ct1 + ct2
        ss = _shake256(b"AliquotV2-Dual-K|" + pk_hash + m1 + m2 + ct, 32)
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
        coins_hat = _shake256(b"AliquotV2-Coins|" + pk_hash + m1_hat + m2_hat, 64)
        theta1_hat, theta2_hat = coins_hat[:32], coins_hat[32:]

        ct1_hat = self.leg1._pke_encrypt(pk1, m1_hat, theta1_hat)
        ct2_hat = self.leg2._pke_encrypt(pk2, m2_hat, theta2_hat)
        ok = hmac.compare_digest(ct1_hat, ct1) and hmac.compare_digest(ct2_hat, ct2)

        k_valid = _shake256(b"AliquotV2-Dual-K|" + pk_hash + m1_hat + m2_hat + ct, 32)
        k_rej = _shake256(b"AliquotV2-Dual-Rej|" + z_rej + ct, 32)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej))
