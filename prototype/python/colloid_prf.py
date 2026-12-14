"""
Colloid-PRF: Structure-Free Symmetric Post-Oracle wPRF / PRF / OWF / PRG Primitives (Track C).

Synchronized with `theory/parameter_ledger.json` and `@redteam` Audit (#7):
  1. `ColloidPRFMod23`: Cross-Modulus Z_2 / Z_3 ("Dark Matter", BIPSW 2018) primitive.
     - IMPORTANT RED-TEAM FINDING (#7): Bare `F_K(x) = B * (K*x mod 2) mod 3` is strictly a
       **Weak-PRF (wPRF)** (secure ONLY for uniform non-chosen inputs x <-$ F_2^n); under chosen
       inputs it falls to F_K(0)=0 and t-th order F_3 XOR-cube key-recovery in 2^27.6 queries!
     - We therefore expose:
         * `eval_wprf_trits(key_seed, x_bytes)`: Bare cross-modulus wPRF (uniform inputs ONLY).
         * `eval_prf_rom_trits(key_seed, x_bytes)`: Hardened standard PRF using ROM input
           randomization `x_hat = SHAKE256("Colloid-Dom|" || x)` prior to `K * x_hat mod 2`,
           completely eliminating chosen-input XOR-cube and zero-input distinguishers!
  2. `ColloidSubSum`: High-Density Truncated Modular Subset-Sum OWF/PRG (Impagliazzo-Naor regime,
     density d = 1.50 > 0.940840 CJLOSS threshold, LHL statistical distance <= 2^-128).
  3. `ColloidPRGP5`: Goldreich Local Predicate P_5(z1..z5) = z1 ^ z2 ^ z3 ^ (z4 & z5) linear-stretch
     PRG (m = 2*n, 2-resilient, zero degree <= 2 Walsh bias, O_Abelian + O_SVP immune), hardened
     per `@redteam` (#7) to enforce **strictly distinct quadratic pairs {z4, z5}** across all m edges
     (0 colliding quadratic monomials).
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass

import numpy as np


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


# ============================================================================
# 1. Cross-Modulus Z_2 / Z_3 ("Dark Matter") Colloid-wPRF / ROM-Hardened PRF
# ============================================================================

@dataclass(frozen=True)
class ColloidMod23Params:
    name: str
    n: int       # Input length in bits
    m: int       # Intermediate F_2 -> F_3 colloid width (dense w_B = m)
    r_trits: int # Output native F_3 trits (162 trits ~= 256.8 bits)

    @property
    def input_bytes(self) -> int:
        return self.n // 8

    @property
    def key_bytes(self) -> int:
        return 32


COLLOID_PRF_MOD23_TOY = ColloidMod23Params("Colloid-wPRF-Mod23-Toy", n=64, m=128, r_trits=32)
COLLOID_PRF_MOD23_128 = ColloidMod23Params("Colloid-wPRF-Mod23-128", n=384, m=512, r_trits=162)


class ColloidPRFMod23:
    """
    Cross-Modulus Z_2 / Z_3 Dark-Matter Colloid primitive:
      - Bare `eval_wprf_trits`: Weak-PRF ONLY (strictly uniform non-chosen inputs x <-$ F_2^n).
      - Hardened `eval_prf_rom_trits`: Chosen-input secure standard PRF via ROM domain
        randomization `x_hat = SHAKE256("Colloid-Dom|" || x)` (immune to F_3 XOR-cube attacks).
    """

    def __init__(
        self,
        params: ColloidMod23Params = COLLOID_PRF_MOD23_128,
        seed_b: bytes = b"Colloid-PRF-Mod23-PublicB-v1".ljust(32, b"\x00"),
    ) -> None:
        self.params = params
        self.seed_b = seed_b
        n_bits = params.r_trits * params.m
        raw = np.frombuffer(_shake256(b"Colloid-Mod23-B|" + seed_b, (n_bits + 7) // 8), dtype=np.uint8)
        bits = np.unpackbits(raw, bitorder="little")[:n_bits].reshape(params.r_trits, params.m)
        self.mat_b = (bits + 1).astype(np.uint16)  # dense entries strictly in {1, 2}, w_B = m

    def expand_key(self, key_seed: bytes) -> np.ndarray:
        """Expand 32-byte key_seed into binary matrix K of shape (m, n // 64) uint64."""
        p = self.params
        raw = _shake256(b"Colloid-Mod23-K|" + key_seed, p.m * (p.n // 8))
        return np.frombuffer(raw, dtype="<u8").reshape(p.m, p.n // 64)

    def eval_wprf_trits(
        self, key_seed: bytes, x_bytes: bytes, precomp_k: np.ndarray | None = None
    ) -> np.ndarray:
        """Bare Weak-PRF evaluation `B * (K * x mod 2) mod 3` (uniform non-chosen inputs ONLY)."""
        p = self.params
        if len(x_bytes) != p.input_bytes:
            raise ValueError(f"Expected {p.input_bytes}-byte input, got {len(x_bytes)}.")
        k_u64 = self.expand_key(key_seed) if precomp_k is None else precomp_k
        x_u64 = np.frombuffer(x_bytes, dtype="<u8")
        masked = k_u64 & x_u64[None, :]
        m_bytes = masked.view(np.uint8).reshape(p.m, p.n // 8)
        u_bits = (np.bitwise_count(m_bytes).sum(axis=1) & 1).astype(np.uint16)
        return ((self.mat_b @ u_bits) % 3).astype(np.uint8)

    def eval_prf_rom_trits(
        self, key_seed: bytes, x_bytes: bytes, precomp_k: np.ndarray | None = None
    ) -> np.ndarray:
        """
        Chosen-input hardened PRF evaluation using ROM domain randomization:
          x_hat = SHAKE256("Colloid-Dom|" || x_bytes, n/8)
          out   = B * (K * x_hat mod 2) mod 3
        Defeats F_K(0)=0 and t-th order F_3 XOR-cube attacks.
        """
        x_hat = _shake256(b"Colloid-Dom|" + x_bytes, self.params.input_bytes)
        return self.eval_wprf_trits(key_seed, x_hat, precomp_k=precomp_k)

    # Alias for callers expecting standard PRF semantics -> defaults to ROM-hardened mode!
    def eval_trits(
        self, key_seed: bytes, x_bytes: bytes, precomp_k: np.ndarray | None = None
    ) -> np.ndarray:
        return self.eval_prf_rom_trits(key_seed, x_bytes, precomp_k=precomp_k)

    def eval_bytes(
        self, key_seed: bytes, x_bytes: bytes, precomp_k: np.ndarray | None = None
    ) -> bytes:
        trits = self.eval_prf_rom_trits(key_seed, x_bytes, precomp_k=precomp_k)
        acc = 0
        for t in reversed(trits.tolist()):
            acc = acc * 3 + t
        out_len = int((self.params.r_trits * 1.584962500721156) // 8)
        return acc.to_bytes(max(1, out_len), "little")


# ============================================================================
# 2. High-Density Truncated Modular Subset-Sum OWF / PRG (d = 1.50 > 0.9408)
# ============================================================================

@dataclass(frozen=True)
class ColloidSubSumParams:
    name: str
    n: int
    log2_m: int
    out_bits: int

    @property
    def density(self) -> float:
        return self.n / self.log2_m


COLLOID_SUBSUM_128 = ColloidSubSumParams("Colloid-SubSum-128", n=768, log2_m=512, out_bits=256)


class ColloidSubSum:
    """
    High-Density Truncated Modular Subset-Sum OWF/PRG (Impagliazzo-Naor regime, d = 1.50 > 0.9408).
    Immune to CJLOSS LLL/BKZ binary inversion; LHL distance <= 2^{-(n - log2_M)/2} = 2^-128.
    """

    def __init__(
        self,
        params: ColloidSubSumParams = COLLOID_SUBSUM_128,
        seed_a: bytes = b"Colloid-SubSum-PublicA-v1".ljust(32, b"\x00"),
    ) -> None:
        self.params = params
        self.seed_a = seed_a
        self.mod_mask = (1 << params.log2_m) - 1
        elem_bytes = (params.log2_m + 7) // 8
        raw = _shake256(b"Colloid-SubSum-A|" + seed_a, params.n * elem_bytes)
        self.weights = [
            int.from_bytes(raw[i * elem_bytes : (i + 1) * elem_bytes], "little") & self.mod_mask
            for i in range(params.n)
        ]

    def evaluate(self, x_bytes: bytes) -> bytes:
        p = self.params
        if len(x_bytes) != (p.n + 7) // 8:
            raise ValueError(f"Expected {(p.n + 7) // 8}-byte input.")
        x_int = int.from_bytes(x_bytes, "little")
        acc = 0
        for i, a_i in enumerate(self.weights):
            if (x_int >> i) & 1:
                acc = (acc + a_i) & self.mod_mask
        shift = p.log2_m - p.out_bits
        trunc = acc >> shift
        return trunc.to_bytes(p.out_bits // 8, "little")


# ============================================================================
# 3. Goldreich Local Predicate P_5 Linear-Stretch Colloid-PRG / OWF (Hardened)
# ============================================================================

@dataclass(frozen=True)
class ColloidP5Params:
    name: str
    n: int
    m: int


COLLOID_PRG_P5_128 = ColloidP5Params("Colloid-PRG-P5-128", n=512, m=1024)


class ColloidPRGP5:
    """
    Goldreich Local Predicate P_5(z1, z2, z3, z4, z5) = z1 ^ z2 ^ z3 ^ (z4 & z5) mod 2
    on a SHAKE256-expanded unstructured 5-uniform hypergraph with linear stretch m = 2*n.
    Hardened per Red-Team Audit (#7): enforces STRICTLY DISTINCT quadratic pairs {z4, z5}
    across all m edges (zero colliding quadratic monomials!).
    """

    def __init__(
        self,
        params: ColloidP5Params = COLLOID_PRG_P5_128,
        seed_g: bytes = b"Colloid-P5-Hypergraph-v1".ljust(32, b"\x00"),
    ) -> None:
        self.params = params
        self.seed_g = seed_g
        edges = np.empty((params.m, 5), dtype=np.intp)
        used_quad_pairs: set[tuple[int, int]] = set()
        start = params.n - 5
        stream_ctr = 0
        raw = _shake256(b"Colloid-P5-Edges|" + seed_g + stream_ctr.to_bytes(4, "little"), params.m * 6 * 8)
        words = np.frombuffer(raw, dtype="<u8")
        w_pos = 0

        for e in range(params.m):
            while True:
                if w_pos + 5 > words.size:
                    stream_ctr += 1
                    raw = _shake256(b"Colloid-P5-Edges|" + seed_g + stream_ctr.to_bytes(4, "little"), 4096)
                    words = np.frombuffer(raw, dtype="<u8")
                    w_pos = 0
                seen: set[int] = set()
                tup: list[int] = []
                for k in range(5):
                    i = start + k
                    r_pos = (int(words[w_pos]) * (i + 1)) >> 64
                    w_pos += 1
                    val = i if r_pos in seen else r_pos
                    seen.add(val)
                    tup.append(val)
                q_pair = (tup[3], tup[4]) if tup[3] < tup[4] else (tup[4], tup[3])
                if q_pair not in used_quad_pairs:
                    used_quad_pairs.add(q_pair)
                    edges[e] = tup
                    break
        self.edges = edges
        self.distinct_quad_pairs = len(used_quad_pairs)

    def evaluate(self, seed_bytes: bytes) -> bytes:
        p = self.params
        if len(seed_bytes) != p.n // 8:
            raise ValueError(f"Expected {p.n // 8}-byte seed.")
        bits = np.unpackbits(np.frombuffer(seed_bytes, dtype=np.uint8), bitorder="little")[: p.n]
        z = bits[self.edges]
        out_bits = z[:, 0] ^ z[:, 1] ^ z[:, 2] ^ (z[:, 3] & z[:, 4])
        return np.packbits(out_bits.astype(np.uint8), bitorder="little").tobytes()
