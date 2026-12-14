"""
Colloid-v2-PRF: Standard-Model (Zero-ROM) Multi-Layer Cross-Modulus Pseudorandom Function (Axis 4A).

Eliminates Phase 1's Random-Oracle (`SHAKE256`) input pre-hashing wrapper by cascading
non-commuting coprime moduli with guaranteed full-column-rank secret binary mixing,
dense ternary mixing, and non-zero secret affine shifts (Theorem P2-4 & Red-Team #20/#21):

  Layer 1 (F_2^n -> F_2^{m1}):
      u_1 = ((K_1 * x) mod 2) xor c_1   in {0, 1}^{m1}
      where K_1 in F_2^{m1 x n} is deterministically constructed with top n x n block
      U_2 * L * U_1 (unit upper * unit lower * unit upper -> det = 1 mod 2 ALWAYS,
      exact column rank n, dense in every row/col, 0 kernel differentials, 0 rejection loops!)
      and c_1 in F_2^{m1} \\ {0}.

  Layer 2 ({0, 1}^{m1} -> Z_3^{m2}):
      u_2 = (K_2 * u_1 + c_2) mod 3     in {0, 1, 2}^{m2}
      where K_2 in {1, 2}^{m2 x m1} is 100% dense (preventing sparse-K2 ANF degree collapse)
      and c_2 in {1, 2}^{m2} is strictly non-zero.

  Layer 3a (`Colloid-v2-PRF-Mod232-128`, Z_3^{m2} -> F_2^r):
      y = (K_3 * u_2 + c_3) mod 2       in {0, 1}^r   (packed to r/8 = 32 bytes)
      where each row of K_3 in {0, 1}^{r x m2} has exact Floyd-sampled Hamming weight
      w_3 = 162 (exact mod-3->mod-2 bias 3^{-162} = 2^{-256.8}) and c_3 in F_2^r \\ {0}.

  Layer 3b (`Colloid-v2-PRF-Mod235-128`, Z_3^{m2} -> Z_5^r):
      y = (K_3 * u_2 + c_3) mod 5       in {0, 1, 2, 3, 4}^r  (r = 112 pentits ~= 259.9 bits)
      where K_3 in {1, 2, 3, 4}^{r x m2} is 100% non-zero (w_3 = 256, bias <= 2^{-228.0})
      and c_3 in {1, 2, 3, 4}^r.

Bit-for-bit deterministic parity with `inkpool_v2_rs::colloid_v2_prf`.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Literal

import numpy as np


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def floyd_sample_indices(domain: bytes, seed: bytes, n_total: int, weight: int) -> list[int]:
    """
    Robert Floyd's exact fixed-pass distinct subset sampler.
    Matches `inkpool_v2_rs::ct::ct_sample_fixed_weight_indices` bit-for-bit!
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


@dataclass(frozen=True)
class ColloidV2Params:
    name: str
    n: int
    m1: int
    m2: int
    r_out: int
    out_mod: Literal[2, 5]
    w3: int

    @property
    def input_bytes(self) -> int:
        return self.n // 8

    @property
    def key_bytes(self) -> int:
        return 32

    @property
    def output_bytes(self) -> int:
        return (self.r_out // 8) if self.out_mod == 2 else self.r_out


COLLOID_V2_MOD232_TOY = ColloidV2Params(
    name="Colloid-v2-PRF-Mod232-Toy", n=64, m1=128, m2=192, r_out=64, out_mod=2, w3=97
)
COLLOID_V2_MOD232_128 = ColloidV2Params(
    name="Colloid-v2-PRF-Mod232-128", n=256, m1=384, m2=384, r_out=256, out_mod=2, w3=163
)
COLLOID_V2_MOD235_TOY = ColloidV2Params(
    name="Colloid-v2-PRF-Mod235-Toy", n=64, m1=128, m2=192, r_out=32, out_mod=5, w3=192
)
COLLOID_V2_MOD235_128 = ColloidV2Params(
    name="Colloid-v2-PRF-Mod235-128", n=256, m1=384, m2=256, r_out=112, out_mod=5, w3=256
)

COLLOID_V2_SETS: dict[str, ColloidV2Params] = {
    p.name: p
    for p in (
        COLLOID_V2_MOD232_TOY,
        COLLOID_V2_MOD232_128,
        COLLOID_V2_MOD235_TOY,
        COLLOID_V2_MOD235_128,
    )
}


@dataclass
class ColloidV2ExpandedKey:
    k1_u64: np.ndarray     # shape (m1, n // 64) uint64, guaranteed rank n over F_2
    c1_bits: np.ndarray    # shape (m1,) uint8 in {0, 1}, non-zero
    k2_mat: np.ndarray     # shape (m2, m1) uint16 in {1, 2} (100% dense)
    c2_trits: np.ndarray   # shape (m2,) uint16 in {1, 2} (strictly non-zero)
    k3_mat: np.ndarray     # shape (r_out, m2) uint16
    c3_vec: np.ndarray     # shape (r_out,) uint16 (non-zero)


def _expand_full_rank_k1_u64(key_seed: bytes, n: int, m1: int) -> np.ndarray:
    """
    Deterministically expand K_1 in F_2^{m1 x n} with GUARANTEED column rank n (det = 1 on top n x n)
    using K_1_top = U_2 * L * U_1 over F_2 (3 unit-triangular factors -> dense in all rows/cols,
    exact rank n, 0 branches/rejections, bit-for-bit identical to Rust!).
    """
    n_bytes = n // 8
    n_words = n // 64
    extra_rows = m1 - n
    raw = _shake256(b"ColloidV2-K1|" + key_seed, (3 * n + extra_rows) * n_bytes)

    def unpack_mat(offset_rows: int, rows: int) -> np.ndarray:
        sl = raw[offset_rows * n_bytes : (offset_rows + rows) * n_bytes]
        b = np.frombuffer(sl, dtype=np.uint8).reshape(rows, n_bytes)
        return np.unpackbits(b, axis=1, bitorder="little")[:, :n].astype(np.uint8)

    r_u2 = unpack_mat(0, n)
    r_l = unpack_mat(n, n)
    r_u1 = unpack_mat(2 * n, n)
    r_bot = unpack_mat(3 * n, extra_rows)

    idx = np.arange(n)
    u2 = np.where(idx[:, None] < idx[None, :], r_u2, 0).astype(np.uint8)
    np.fill_diagonal(u2, 1)
    l_mat = np.where(idx[:, None] > idx[None, :], r_l, 0).astype(np.uint8)
    np.fill_diagonal(l_mat, 1)
    u1 = np.where(idx[:, None] < idx[None, :], r_u1, 0).astype(np.uint8)
    np.fill_diagonal(u1, 1)

    # Exact F_2 products (max inner product <= 256 << 2^53)
    lu1 = ((l_mat.astype(np.uint32) @ u1.astype(np.uint32)) & 1).astype(np.uint8)
    top = ((u2.astype(np.uint32) @ lu1.astype(np.uint32)) & 1).astype(np.uint8)
    full_bits = np.vstack([top, r_bot])  # (m1, n)
    packed = np.ascontiguousarray(np.packbits(full_bits, axis=1, bitorder="little"))
    return packed.view("<u8").reshape(m1, n_words)


class ColloidV2PRF:
    """
    Standard-Model (Zero-ROM) 2-Layer Cross-Modulus Colloid-PRF (`Z_2 -> Z_3 -> Z_2` or `Z_2 -> Z_3 -> Z_5`).
    Evaluates directly on raw chosen input `x_bytes` with ZERO cryptographic hash pre-processing!
    """

    def __init__(self, params: ColloidV2Params | str = COLLOID_V2_MOD232_128) -> None:
        if isinstance(params, str):
            params = COLLOID_V2_SETS[params]
        if params.n % 64 != 0 or params.m1 < params.n + 64 or params.m1 % 64 != 0 or params.m2 % 64 != 0:
            raise ValueError("ColloidV2PRF requires 64|n, 64|m1, 64|m2, and m1 >= n + 64.")
        self.params = params

    def expand_key(self, key_seed: bytes) -> ColloidV2ExpandedKey:
        if len(key_seed) != 32:
            raise ValueError("key_seed must be 32 bytes.")
        p = self.params
        k1_u64 = _expand_full_rank_k1_u64(key_seed, p.n, p.m1)

        # c1 in {0, 1}^{m1} with c1[0] forced to 1 if all-zero (guarantees c1 != 0 in CT)
        c1_raw = np.frombuffer(_shake256(b"ColloidV2-c1|" + key_seed, p.m1 // 8), dtype=np.uint8)
        c1_bits = np.unpackbits(c1_raw, bitorder="little")[: p.m1].copy()
        is_all_zero = int(np.all(c1_bits == 0))
        c1_bits[0] |= is_all_zero

        # K2 in {1, 2}^{m2 x m1} (100% dense: bit + 1)
        k2_n_bytes = (p.m2 * p.m1) // 8
        k2_raw = np.frombuffer(_shake256(b"ColloidV2-K2|" + key_seed, k2_n_bytes), dtype=np.uint8)
        k2_bits = np.unpackbits(k2_raw, bitorder="little")[: p.m2 * p.m1].reshape(p.m2, p.m1)
        k2_mat = (k2_bits + 1).astype(np.uint16)

        # c2 in {1, 2}^{m2} (strictly non-zero!)
        c2_raw = np.frombuffer(_shake256(b"ColloidV2-c2|" + key_seed, p.m2 // 8), dtype=np.uint8)
        c2_trits = (np.unpackbits(c2_raw, bitorder="little")[: p.m2] + 1).astype(np.uint16)

        # Layer 3: K3 and c3
        if p.out_mod == 2:
            k3_mat = np.zeros((p.r_out, p.m2), dtype=np.uint16)
            for row in range(p.r_out):
                cols = floyd_sample_indices(
                    b"ColloidV2-K3-2|", key_seed + row.to_bytes(2, "little"), p.m2, p.w3
                )
                k3_mat[row, cols] = 1
            c3_raw = np.frombuffer(_shake256(b"ColloidV2-c3-2|" + key_seed, p.r_out // 8), dtype=np.uint8)
            c3_vec = np.unpackbits(c3_raw, bitorder="little")[: p.r_out].astype(np.uint16).copy()
            c3_vec[0] |= int(np.all(c3_vec == 0))
        else:
            # out_mod == 5: all entries in {1, 2, 3, 4} via 2-bit unpacking (`1 + (2-bit val)`)
            total_k3 = p.r_out * p.m2
            k3_raw = np.frombuffer(_shake256(b"ColloidV2-K3-5|" + key_seed, (total_k3 + 3) // 4), dtype=np.uint8)
            q0 = k3_raw & 0x03
            q1 = (k3_raw >> 2) & 0x03
            q2 = (k3_raw >> 4) & 0x03
            q3 = (k3_raw >> 6) & 0x03
            quads = np.stack([q0, q1, q2, q3], axis=1).reshape(-1)[:total_k3]
            k3_mat = (quads + 1).astype(np.uint16).reshape(p.r_out, p.m2)

            c3_raw = np.frombuffer(_shake256(b"ColloidV2-c3-5|" + key_seed, (p.r_out + 3) // 4), dtype=np.uint8)
            cq = np.stack(
                [c3_raw & 3, (c3_raw >> 2) & 3, (c3_raw >> 4) & 3, (c3_raw >> 6) & 3], axis=1
            ).reshape(-1)[: p.r_out]
            c3_vec = (cq + 1).astype(np.uint16)

        return ColloidV2ExpandedKey(
            k1_u64=k1_u64,
            c1_bits=c1_bits,
            k2_mat=k2_mat,
            c2_trits=c2_trits,
            k3_mat=k3_mat,
            c3_vec=c3_vec,
        )

    def eval_raw_symbols(
        self, key_seed: bytes, x_bytes: bytes, precomp_key: ColloidV2ExpandedKey | None = None
    ) -> np.ndarray:
        """
        Standard-Model evaluation (0 ROM!) returning length-`r_out` array in Z_{out_mod}.
        """
        p = self.params
        if len(x_bytes) != p.input_bytes:
            raise ValueError(f"Expected {p.input_bytes}-byte input, got {len(x_bytes)}.")
        ek = self.expand_key(key_seed) if precomp_key is None else precomp_key

        # Layer 1: u1 = ((K1 * x) mod 2) ^ c1
        x_u64 = np.frombuffer(x_bytes, dtype="<u8")
        masked = (ek.k1_u64 & x_u64[None, :]).view(np.uint8).reshape(p.m1, p.n // 8)
        u1 = ((np.bitwise_count(masked).sum(axis=1) & 1).astype(np.uint8) ^ ek.c1_bits).astype(np.uint16)

        # Layer 2: u2 = (K2 * u1 + c2) mod 3
        u2 = (ek.k2_mat @ u1 + ek.c2_trits) % 3

        # Layer 3: y = (K3 * u2 + c3) mod out_mod
        y = (ek.k3_mat @ u2 + ek.c3_vec) % p.out_mod
        return y.astype(np.uint8)

    def eval_bytes(
        self, key_seed: bytes, x_bytes: bytes, precomp_key: ColloidV2ExpandedKey | None = None
    ) -> bytes:
        """
        Standard-Model PRF byte output:
          - out_mod == 2: packed little-endian bytes (`r_out // 8` = 32 bytes for 128-bit set).
          - out_mod == 5: `r_out` bytes of pentits in {0..4}.
        """
        syms = self.eval_raw_symbols(key_seed, x_bytes, precomp_key=precomp_key)
        if self.params.out_mod == 2:
            return np.packbits(syms, bitorder="little").tobytes()
        return syms.tobytes()

    def eval_batch_bits(self, ek: ColloidV2ExpandedKey, x_bits_batch: np.ndarray) -> np.ndarray:
        """
        Fast vectorized batch evaluator for `@adversary` chosen-input cube/differential/SAC audits!
        `x_bits_batch`: shape (B, n) uint8 in {0, 1} -> returns shape (B, r_out) uint8 in Z_{out_mod}.
        """
        p = self.params
        x_packed = np.ascontiguousarray(np.packbits(x_bits_batch, axis=1, bitorder="little"))
        k1_bits = np.unpackbits(
            ek.k1_u64.view(np.uint8).reshape(p.m1, p.n // 8), axis=1, bitorder="little"
        )[:, : p.n]
        u1 = (((x_bits_batch.astype(np.uint32) @ k1_bits.T.astype(np.uint32)) & 1).astype(np.uint8) ^ ek.c1_bits[None, :]).astype(np.uint32)
        _ = x_packed
        u2 = (u1 @ ek.k2_mat.T.astype(np.uint32) + ek.c2_trits[None, :].astype(np.uint32)) % 3
        y = (u2 @ ek.k3_mat.T.astype(np.uint32) + ek.c3_vec[None, :].astype(np.uint32)) % p.out_mod
        return y.astype(np.uint8)
