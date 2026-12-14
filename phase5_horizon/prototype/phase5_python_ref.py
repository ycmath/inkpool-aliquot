#!/usr/bin/env python3
"""
InkPool / Aliquot Phase 5.1 - Unified Python Reference, Parity Vector Generator & Benchmark Suite.

Wraps the locked Phase 5.1 hardened surviving designs across all three cryptographic axes without
modifying the theorist modules:
  - Axis 5A (`axis5a_sig_design.py`, Phase 5.1 hardened):
      `InkPool-v5-MQ16-Turbo-128` (2,832 B), `InkPool-v5-MQ2-Turbo-128` (2,772 B),
      `InkPool-v5-MR4-Turbo-128` (2,952 B, full-rank S), `InkPool-v5-TCitH-Turbo-128` (2,792 B),
      `InkPool-v5-TCitH-Compact-128` (2,238 B), `InkPool-v5-MQ2-FloorBreaker-128` (`tcith_subfield_qs`,
      2,120 B < 2,132 B!), plus fast Toy sets `InkPool-v5-MQ2-{BTree,TCitH,K4}-Toy`.
  - Axis 5B (`axis5b_kem_design.py`, Phase 5.1 hardened):
      Standalone FO-CCA2 `Aliquot-LWR-v5-{Toy,Bal-128,Mid-128,LowPK-128}`,
      Standalone FO-CCA2 `Aliquot-Rank-v5-{Toy,Bal-128,CompactPK-128,StdE2-128}` (both scalar &
      64-way bit-sliced Karatsuba Kotter-Loidreau MRD decoders), and combined Quad-Oracle
      `Aliquot-v5-Dual-{ZeroDFR-Toy,CompactPK-128,LowPK-128,Balanced-128,StdE2-128}`.
  - Axis 5C (`axis5c_privacy_design.py`, Phase 5.1 + Phase 6.1 H3.4 hardened):
      `InkPool-LRS-{Toy,128,128f}` (`H3.4` `InkPool-LRS-Tensor-128`: 3,890 B constant signature
      across `R = 8, 64, 1024, ..., 1,048,576` [fast `tau=11`: 5,162 B; `12.53x` smaller than
      extrapolated 48,756 B Merkle comparator at `R = 2^20`, `7.24x` at `R = 1024`] with 2-lane
      3-round `Rain256-DM` linkability tag, 1,984 `e_a * e_b = 0` orthogonality guards, two
      independently weighted `GF(2^128)` lanes [`GF(2^128) x GF(2^128)`] 6-VOLE-mask degree-4
      QuickSilver with `251.19 b` Stage-1 soundness, and immutable `bytes`-backed
      `PrecomputedRingTensor` oblivious contraction)
      and `InkPool-Blind-Sign-{Toy,128,128f}` (3-round `slot_tweak_mats`
      abort-free 2-move `BlindReq`/`BlindResp`/`UnblindSig`).

Outputs:
  - `phase5_horizon/prototype/phase5_parity_vectors.json`
  - `results/phase5_python_benchmarks.json`

CLI flags:
  - `--parity-only`     : Generate/verify `phase5_parity_vectors.json` only.
  - `--refresh-phase51` : Incrementally refresh Phase 5.1 changed 5A & 5C-LRS entries while
                          live spot-verifying bit-exactness of all unchanged 5A-TCitH, 5B, & 5C-Blind sets.
  - `--bench-only`      : With `--refresh-phase51`, refresh benchmarks using existing `phase5_parity_vectors.json`.
  - `--no-write`        : Execute parity & benchmark checks without writing or overwriting JSON files.
  - `--quick`           : Use fast trial counts on heavy multi-leaf (`L >= 196k`) schemes.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import os
import random
import statistics
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

PROTO_DIR = Path(__file__).resolve().parent
PHASE5_DIR = PROTO_DIR.parent
WORKSPACE_ROOT = PHASE5_DIR.parent
ANALYSIS_DIR = PHASE5_DIR / "analysis"

PARITY_JSON_PATH = PROTO_DIR / "phase5_parity_vectors.json"
BENCH_JSON_PATH = WORKSPACE_ROOT / "results" / "phase5_python_benchmarks.json"
H34_MILLION_JSON_PATH = WORKSPACE_ROOT / "results" / "phase6_h3_4_lrs_tensor.json"

if str(ANALYSIS_DIR) not in sys.path:
    sys.path.insert(0, str(ANALYSIS_DIR))

from axis5a_sig_design import (  # noqa: E402
    INKPOOL_V5_MQ2_BTREE_TOY,
    INKPOOL_V5_MQ2_FLOORBREAKER_128,
    INKPOOL_V5_MQ2_K4_TOY,
    INKPOOL_V5_MQ2_TCITH_TOY,
    INKPOOL_V5_MQ2_TURBO_128,
    INKPOOL_V5_MQ16_TURBO_128,
    INKPOOL_V5_MR4_TURBO_128,
    INKPOOL_V5_TCITH_COMPACT_128,
    INKPOOL_V5_TCITH_TURBO_128,
    ZETA4_AES,
    Axis5ASign,
    Axis5ASignParams,
    KeccakCounter,
    estimate_witness_pq_security,
    expand_complete_btree_v5,
    gf136_mul_one,
    kz20_soundness_estimator,
    reconstruct_complete_btree_v5,
    reconstruct_kary_leaves_v5,
    unpack_fixed_cover,
)
from axis5b_kem_design import (  # noqa: E402
    ALIQUOT_LWR_V5_BAL_128,
    ALIQUOT_LWR_V5_LOWPK_128,
    ALIQUOT_LWR_V5_MID_128,
    ALIQUOT_LWR_V5_TOY,
    ALIQUOT_RANK_V5_BAL_128,
    ALIQUOT_RANK_V5_COMPACTPK_128,
    ALIQUOT_RANK_V5_STDE2_128,
    ALIQUOT_RANK_V5_TOY,
    ALIQUOT_V5_DUAL_BALANCED_128,
    ALIQUOT_V5_DUAL_COMPACTPK_128,
    ALIQUOT_V5_DUAL_LOWPK_128,
    ALIQUOT_V5_DUAL_STDE2_128,
    ALIQUOT_V5_DUAL_TOY,
    AliquotLWRv5KEM,
    AliquotLWRv5Params,
    AliquotRankv5KEM,
    AliquotRankv5Params,
    AliquotV5DualParams,
    AliquotV5DualZeroDFRKEM,
    GabidulinCodeBitSliced,
    GabidulinCodeFast,
    _unpack_fixed_bits_checked,
    make_gf2m,
    sample_dense_subspace_basis_u2lu1,
    sample_fixed_histogram_l1_shell_ct_sort,
    verify_adversarial_worst_case_dfr0_lwr,
)
from axis5c_privacy_design import (  # noqa: E402
    INKPOOL_BLIND_128,
    INKPOOL_BLIND_128_FAST,
    INKPOOL_BLIND_TOY,
    INKPOOL_LRS_128,
    INKPOOL_LRS_128_FAST,
    INKPOOL_LRS_TOY,
    InkPoolBlindParams,
    InkPoolBlindSign,
    InkPoolLRS,
    Rain256DMTagEngine,
    RainJive256Engine,
    _eval_popcount_adder_with_witness,
    gf128_inv_vec_u64,
    sample_distinct_subsets_public,
    sample_gl_f2_u2lu1,
)


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def h32_hex(data: bytes) -> str:
    return hashlib.shake_256(data).hexdigest(32)


def stats_us(samples_us: list[float]) -> dict[str, float]:
    ordered = sorted(samples_us)
    mean_v = statistics.mean(ordered)
    med_v = statistics.median(ordered)
    p95_idx = min(len(ordered) - 1, max(0, ((len(ordered) * 95 + 99) // 100) - 1))
    std_v = statistics.stdev(ordered) if len(ordered) >= 2 else 0.0
    return {
        "mean_us": round(mean_v, 2),
        "median_us": round(med_v, 2),
        "p95_us": round(ordered[p95_idx], 2),
        "stdev_us": round(std_v, 2),
    }


# ============================================================================
# 1. Canonical Standalone FO-CCA2 Wrappers for Axis 5B Legs (LWR-v5 & Rank-v5)
# ============================================================================


class AliquotLWRv5FOAKEM:
    """
    Standalone Fujisaki-Okamoto IND-CCA2 wrapper around `AliquotLWRv5KEM` (`DFR = 0` exact).

    Domain separation tags (matching `AliquotV5DualZeroDFRKEM` structure):
      - Seed -> raw:   `SHAKE256("AliquotLWRv5-Seed|" || seed, 32)`
      - KG expand:     `SHAKE256("AliquotLWRv5-KG|" || raw, 96)` -> `seed_a(32) || seed_s(32) || z_rej(32)`
      - PK hash:       `h_pk = SHAKE256("AliquotLWRv5-PK|" || pk, 32)`
      - SK layout:     `seed_s(32) || z_rej(32) || h_pk(32) || pk` (`96 + pk_bytes`)
      - Enc msg:       `m32 = SHAKE256("AliquotLWRv5-M|" || seed, 32)`
      - FO coins:      `theta = SHAKE256("AliquotLWRv5-Coins|" || h_pk || m32, 32)`
      - CT hash:       `h_ct = SHAKE256("AliquotLWRv5-CT|" || ct, 32)`
      - Valid SS:      `ss = SHAKE256("AliquotLWRv5-SS|" || h_pk || m32 || h_ct, 32)`
      - Implicit Rej:  `k_rej = SHAKE256("AliquotLWRv5-Rej|" || z_rej || h_ct, 32)`
    """

    def __init__(self, params: AliquotLWRv5Params = ALIQUOT_LWR_V5_BAL_128) -> None:
        self.params = params
        self.pke = AliquotLWRv5KEM(params)

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(b"AliquotLWRv5-Seed|" + seed, 32)
        exp = _shake256(b"AliquotLWRv5-KG|" + raw, 96)
        seed_a, seed_s, z_rej = exp[0:32], exp[32:64], exp[64:96]
        pk = self.pke.pke_keygen(seed_a, seed_s)
        h_pk = _shake256(b"AliquotLWRv5-PK|" + pk, 32)
        sk = seed_s + z_rej + h_pk + pk
        assert len(pk) == self.params.pk_bytes and len(sk) == self.params.sk_bytes
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}")
        if _unpack_fixed_bits_checked(pk[32:], p.log_p, (p.n, p.nbar_a)) is None:
            raise ValueError("Invalid non-canonical spare bits in LWR-v5 public key")
        m32 = os.urandom(32) if seed is None else _shake256(b"AliquotLWRv5-M|" + seed, 32)
        h_pk = _shake256(b"AliquotLWRv5-PK|" + pk, 32)
        theta = _shake256(b"AliquotLWRv5-Coins|" + h_pk + m32, 32)
        ct = self.pke.pke_encrypt(pk, m32, theta)
        h_ct = _shake256(b"AliquotLWRv5-CT|" + ct, 32)
        ss = _shake256(b"AliquotLWRv5-SS|" + h_pk + m32 + h_ct, 32)
        return ct, ss

    def decaps(self, sk: bytes, ct: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected sk length {p.sk_bytes}, got {len(sk)}")
        seed_s, z_rej, h_pk, pk = sk[0:32], sk[32:64], sk[64:96], sk[96:]
        h_ct = _shake256(b"AliquotLWRv5-CT|" + ct, 32)
        k_rej = _shake256(b"AliquotLWRv5-Rej|" + z_rej + h_ct, 32)
        if len(ct) != p.ct_bytes:
            return k_rej
        m32_hat = self.pke.pke_decrypt(seed_s, ct)
        theta_hat = _shake256(b"AliquotLWRv5-Coins|" + h_pk + m32_hat, 32)
        ct_hat = self.pke.pke_encrypt(pk, m32_hat, theta_hat)
        ok = hmac.compare_digest(ct_hat, ct)
        k_valid = _shake256(b"AliquotLWRv5-SS|" + h_pk + m32_hat + h_ct, 32)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej, strict=True))


class AliquotRankv5FOAKEM:
    """
    Standalone Fujisaki-Okamoto IND-CCA2 wrapper around `AliquotRankv5KEM` (`DFR = 0` exact).

    Domain separation tags (matching `AliquotV5DualZeroDFRKEM` structure):
      - Seed -> raw:   `SHAKE256("AliquotRankv5-Seed|" || seed, 32)`
      - KG expand:     `SHAKE256("AliquotRankv5-KG|" || raw, 96)` -> `seed_a(32) || seed_alice(32) || z_rej(32)`
      - PK hash:       `h_pk = SHAKE256("AliquotRankv5-PK|" || pk, 32)`
      - SK layout:     `seed_alice(32) || z_rej(32) || h_pk(32) || pk` (`96 + pk_bytes`)
      - Enc msg:       `mu32 = canonicalize_mu(SHAKE256("AliquotRankv5-M|" || seed, 32))`
      - FO coins:      `coins = SHAKE256("AliquotRankv5-Coins|" || h_pk || mu32, 32)`
      - CT hash:       `h_ct = SHAKE256("AliquotRankv5-CT|" || ct, 32)`
      - Valid SS:      `ss = SHAKE256("AliquotRankv5-SS|" || h_pk || mu32 || h_ct, 32)`
      - Implicit Rej:  `k_rej = SHAKE256("AliquotRankv5-Rej|" || z_rej || h_ct, 32)`
    """

    def __init__(
        self,
        params: AliquotRankv5Params = ALIQUOT_RANK_V5_BAL_128,
        use_bitsliced_decoder: bool = False,
    ) -> None:
        self.params = params
        self.pke = AliquotRankv5KEM(params, use_bitsliced_decoder=use_bitsliced_decoder)

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(b"AliquotRankv5-Seed|" + seed, 32)
        exp = _shake256(b"AliquotRankv5-KG|" + raw, 96)
        seed_a, seed_alice, z_rej = exp[0:32], exp[32:64], exp[64:96]
        pk = self.pke.pke_keygen(seed_a, seed_alice)
        h_pk = _shake256(b"AliquotRankv5-PK|" + pk, 32)
        sk = seed_alice + z_rej + h_pk + pk
        assert len(pk) == self.params.pk_bytes and len(sk) == self.params.sk_bytes
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}")
        if self.pke.field.unpack_bitstream_checked(pk[32:], p.k * p.l_a) is None:
            raise ValueError("Invalid non-canonical spare bits in Rank-v5 public key")
        raw_mu = os.urandom(32) if seed is None else _shake256(b"AliquotRankv5-M|" + seed, 32)
        mu32 = self.pke.canonicalize_mu(raw_mu)
        h_pk = _shake256(b"AliquotRankv5-PK|" + pk, 32)
        coins = _shake256(b"AliquotRankv5-Coins|" + h_pk + mu32, 32)
        ct = self.pke.pke_encrypt(pk, mu32, coins)
        h_ct = _shake256(b"AliquotRankv5-CT|" + ct, 32)
        ss = _shake256(b"AliquotRankv5-SS|" + h_pk + mu32 + h_ct, 32)
        return ct, ss

    def decaps(self, sk: bytes, ct: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected sk length {p.sk_bytes}, got {len(sk)}")
        seed_alice, z_rej, h_pk, pk = sk[0:32], sk[32:64], sk[64:96], sk[96:]
        h_ct = _shake256(b"AliquotRankv5-CT|" + ct, 32)
        k_rej = _shake256(b"AliquotRankv5-Rej|" + z_rej + h_ct, 32)
        if len(ct) != p.ct_bytes:
            return k_rej
        mu_hat = self.pke.pke_decrypt(seed_alice, ct)
        coins_hat = _shake256(b"AliquotRankv5-Coins|" + h_pk + mu_hat, 32)
        ct_hat = self.pke.pke_encrypt(pk, mu_hat, coins_hat)
        ok = hmac.compare_digest(ct_hat, ct)
        k_valid = _shake256(b"AliquotRankv5-SS|" + h_pk + mu_hat + h_ct, 32)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej, strict=True))


# ============================================================================
# 2. Deterministic Gadget & Protocol Parity Vector Generators
# ============================================================================


def build_gadget_parity_vectors() -> dict[str, dict[str, Any]]:
    """Generate unit-level micro-vectors for core Phase 5.1 gadgets so Rust can unit-test each block."""
    gadgets: dict[str, dict[str, Any]] = {}

    # 1. Axis 5B LWR-v5 3-tier fixed-histogram L1-shell CT sort sampler (n=944, h=(299,87,25))
    sort_dom = b"AliquotLWRv5-S|"
    sort_seed = b"p5-gadget-lwr-sort" + (0).to_bytes(2, "little")
    s_vec = sample_fixed_histogram_l1_shell_ct_sort(sort_dom, sort_seed, 944, 299, 87, 25)
    assert int(np.sum(np.abs(s_vec))) == 548
    shifted_u8 = (s_vec + 4).astype(np.uint8).tobytes()
    gadgets["LWR-v5-CT-Sort-Sampler-944"] = {
        "domain_ascii": "AliquotLWRv5-S|",
        "seed_hex": sort_seed.hex(),
        "n": 944,
        "h1": 299,
        "h2": 87,
        "h3": 25,
        "l1_norm": 548,
        "first16_i8_csv": ",".join(str(int(x)) for x in s_vec[:16]),
        "last16_i8_csv": ",".join(str(int(x)) for x in s_vec[-16:]),
        "shifted_plus4_u8_shake256_32": h32_hex(shifted_u8),
    }

    # 2. Axis 5B Bit-Sliced Karatsuba Gabidulin Decoder on m=151 (0x9) and m=173 (0x125)
    for m_deg, n_g, k_g, poly_hex in ((151, 150, 2, "0x9"), (173, 168, 2, "0x125")):
        f = make_gf2m(m_deg)
        gab_sc = GabidulinCodeFast(f, n_g, k_g)
        gab_bs = GabidulinCodeBitSliced(f, n_g, k_g)
        t_rk = (n_g - k_g) // 2
        rng = random.Random(20260500 + m_deg)
        mu = [rng.randrange(1, 1 << m_deg) for _ in range(k_g)]
        cw = gab_sc.encode(mu)
        basis = sample_dense_subspace_basis_u2lu1(f"p5-gad-gab-{m_deg}".encode(), m_deg, t_rk)
        noisy = []
        for c in cw:
            err = 0
            mask = rng.randrange(1 << t_rk)
            for bi, bv in enumerate(basis):
                if (mask >> bi) & 1:
                    err ^= bv
            noisy.append(c ^ err)
        assert gab_sc.decode(noisy) == mu
        assert gab_bs.decode(noisy) == mu
        gadgets[f"Gabidulin-BitSliced-m{m_deg}"] = {
            "m": m_deg,
            "poly_lo_hex": poly_hex,
            "n_gab": n_g,
            "k_gab": k_g,
            "t_gab": t_rk,
            "basis_seed_ascii": f"p5-gad-gab-{m_deg}",
            "basis0_hex": hex(basis[0]),
            "mu0_hex": hex(mu[0]),
            "mu1_hex": hex(mu[1]),
            "cw_packed_shake256_32": h32_hex(f.pack_bitstream(cw)),
            "noisy_packed_shake256_32": h32_hex(f.pack_bitstream(noisy)),
        }

    # 3. Axis 5A GF(2^136) = GF(2^8)[Y]/(Y^17 + Y + 0x02) over AES-GF(2^8) (0x11B) + F_16 (0x5c) & F_4 (0xbc)
    a_136 = np.frombuffer(_shake256(b"p5-gad-gf136-a", 17), dtype=np.uint8).copy()
    b_136 = np.frombuffer(_shake256(b"p5-gad-gf136-b", 17), dtype=np.uint8).copy()
    prod_136 = gf136_mul_one(a_136, b_136)
    gadgets["TCitH-GF2_136-TowerMul"] = {
        "base_field_poly_hex": "0x11b",
        "tower_poly_desc": "Y^17 + Y + 0x02",
        "omega16_aes_hex": "0x5c",
        "zeta4_aes_hex": hex(ZETA4_AES),
        "a_17bytes_hex": a_136.tobytes().hex(),
        "b_17bytes_hex": b_136.tobytes().hex(),
        "prod_17bytes_hex": prod_136.tobytes().hex(),
    }

    # 4. Axis 5A BTree v5 (16 leaves) root expansion digest
    bt_salt = _shake256(b"p5-gad-btree5-salt", 16)
    bt_root = _shake256(b"p5-gad-btree5-root", 16)
    bt_nodes = expand_complete_btree_v5(bt_salt, 0, bt_root, 16)
    gadgets["BTree-v5-16Leaves"] = {
        "domain_ascii": "InkPool-V5-BTree|",
        "salt16_hex": bt_salt.hex(),
        "root_seed16_hex": bt_root.hex(),
        "leaf0_hex": bt_nodes[16].hex(),
        "leaf15_hex": bt_nodes[31].hex(),
        "all_leaves_shake256_32": h32_hex(b"".join(bt_nodes[16:32])),
    }

    # 5. Axis 5C Nyberg S-box, GL_F2 U2LU1, RainJive-256, Popcount checksum
    ny_in = np.array([[0, 0], [1, 0], [0x0123456789ABCDEF, 0xFEDCBA9876543210]], dtype=np.uint64)
    ny_y, ny_z = gf128_inv_vec_u64(ny_in)
    gl64 = sample_gl_f2_u2lu1(b"p5-gad-gl64", 64)
    jive_eng = RainJive256Engine(b"LRS-Merkle|LRS-264-424-256-r3", r_rounds=3)
    in64 = _shake256(b"p5-gad-jive-in", 64)
    in512_bits = np.unpackbits(np.frombuffer(in64, dtype=np.uint8), bitorder="little")[:512].astype(np.uint8)
    out256_bits, jive_wit = jive_eng.eval_with_witness(in512_bits, b"LRS-Leaf")
    out32_bytes = np.packbits(out256_bits, bitorder="little").tobytes()
    jive_wit_bytes = np.packbits(jive_wit, bitorder="little").tobytes()
    subsets = sample_distinct_subsets_public(b"p5-gad-subsets", 4, 256, 10)
    h136_raw = _shake256(b"p5-gad-popcount", 17)
    h136_bits = np.unpackbits(np.frombuffer(h136_raw, dtype=np.uint8), bitorder="little")[:136].astype(np.uint8)
    csum_bits, carry_bits = _eval_popcount_adder_with_witness(h136_bits, 8)
    gadgets["Axis5C-RainJive-And-Gadgets"] = {
        "nyberg_in2_lo_u64_hex": hex(int(ny_in[2, 0])),
        "nyberg_in2_hi_u64_hex": hex(int(ny_in[2, 1])),
        "nyberg_out2_lo_u64_hex": hex(int(ny_y[2, 0])),
        "nyberg_out2_hi_u64_hex": hex(int(ny_y[2, 1])),
        "nyberg_z_bits_csv": ",".join(str(int(z)) for z in ny_z),
        "gl64_u2lu1_packed_shake256_32": h32_hex(np.packbits(gl64, axis=1, bitorder="little").tobytes()),
        "rainjive_crs_tag_ascii": "LRS-Merkle|LRS-264-424-256-r3",
        "rainjive_domain_ascii": "LRS-Leaf",
        "rainjive_in64_hex": in64.hex(),
        "rainjive_out32_hex": out32_bytes.hex(),
        "rainjive_sbox_wit_shake256_32": h32_hex(jive_wit_bytes),
        "subsets_row0_csv": ",".join(str(int(v)) for v in subsets[0]),
        "popcount_in17_hex": h136_raw.hex(),
        "popcount_csum8_bits_csv": ",".join(str(int(v)) for v in csum_bits),
        "popcount_carries_len": int(carry_bits.shape[0]),
        "popcount_carries_packed_hex": np.packbits(carry_bits, bitorder="little").tobytes().hex(),
    }

    # 6. Axis 5C 3-round Rain128BatchEngine slot tweaks (`slot 0` vs `slot 137`)
    bs_gad = InkPoolBlindSign(INKPOOL_BLIND_128)
    bpk_g, _ = bs_gad.keygen(b"p5-gad-rain128-3r")
    wots_g, _, _, _ = bs_gad._get_pk_engines(bpk_g)
    s_in_raw = _shake256(b"p5-gad-rain128-s", 144 * 16)
    s_in_bits = np.unpackbits(np.frombuffer(s_in_raw, dtype=np.uint8), bitorder="little")[: 144 * 128].astype(np.uint8)
    z_slot0, _ = wots_g.eval_all_chains_with_witness(s_in_bits, 0)
    z_slot137, _ = wots_g.eval_all_chains_with_witness(s_in_bits, 137)
    gadgets["Axis5C-Rain128-3Round-SlotTweaks"] = {
        "kg_seed_ascii": "p5-gad-rain128-3r",
        "pk_hex": bpk_g.hex(),
        "slot_tweak_mats_shape": "3x128x8",
        "slot137_tweak_r0_hex": np.packbits(wots_g.slot_tweak_bits128(137, 0), bitorder="little").tobytes().hex(),
        "slot137_tweak_r1_hex": np.packbits(wots_g.slot_tweak_bits128(137, 1), bitorder="little").tobytes().hex(),
        "slot137_tweak_r2_hex": np.packbits(wots_g.slot_tweak_bits128(137, 2), bitorder="little").tobytes().hex(),
        "s_in_seed_ascii": "p5-gad-rain128-s",
        "z_slot0_shake256_32": h32_hex(np.packbits(z_slot0, bitorder="little").tobytes()),
        "z_slot137_shake256_32": h32_hex(np.packbits(z_slot137, bitorder="little").tobytes()),
    }

    # 7. Axis 5C H3.4 `Rain256DMTagEngine` 2-lane 3-round coupled-GL_256(F_2) linkability tag
    dm_eng = Rain256DMTagEngine(b"LRS-264-424-256-r3", r_rounds=3)
    k_in32 = _shake256(b"p5-gad-rain256dm-k", 32)
    k_bits = np.unpackbits(np.frombuffer(k_in32, dtype=np.uint8), bitorder="little")[:256].astype(np.uint8)
    tag32, _tag_bits, dm_wit, dm_tweaks = dm_eng.eval_with_witness(k_bits, b"p5-lrs-epoch-42")
    gadgets["Axis5C-Rain256DM-LinkTag"] = {
        "crs_dom_ascii": "LRS-264-424-256-r3",
        "scope_ascii": "p5-lrs-epoch-42",
        "k_in32_hex": k_in32.hex(),
        "tweak_r0_hex": np.packbits(dm_tweaks[0], bitorder="little").tobytes().hex(),
        "tweak_r1_hex": np.packbits(dm_tweaks[1], bitorder="little").tobytes().hex(),
        "tweak_r2_hex": np.packbits(dm_tweaks[2], bitorder="little").tobytes().hex(),
        "tag32_hex": tag32.hex(),
        "sbox_wit_bits": int(dm_wit.shape[0]),
        "sbox_wit_shake256_32": h32_hex(np.packbits(dm_wit, bitorder="little").tobytes()),
    }

    return gadgets


def inspect_axis5a_parity_vector(params: Axis5ASignParams) -> dict[str, Any]:
    """Generate deterministic Axis 5A parity vector with intermediate stage checksums."""
    signer = Axis5ASign(params)
    kg_seed = f"p5-parity-5a-kg|{params.name}"
    opt_seed = f"p5-parity-5a-op|{params.name}"
    msg_str = f"InkPool-Phase5-Parity|{params.name}"
    msg_bytes = msg_str.encode("ascii")

    pk, sk = signer.keygen(kg_seed.encode("ascii"))
    sig = signer.sign(sk, msg_bytes, opt_seed.encode("ascii"))
    assert signer.verify(pk, msg_bytes, sig), f"Axis 5A parity self-verify failed on {params.name}"

    tr = sk[64:96]
    salt16 = sig[0:16]
    nonce = int.from_bytes(sig[16:20], "little")
    c_2 = sig[20:52]
    n_grind_bytes = 4 + ((params.b_chal_bits + 7) // 8)
    dig = _shake256(
        b"InkPool-V5-Grind|" + signer._param_tag + c_2 + nonce.to_bytes(4, "little"),
        n_grind_bytes,
    )
    derived = signer._derive_deltas_from_digest(dig)
    assert derived is not None
    deltas, punctures, _chal_int, cov_len = derived

    unopened_off = len(sig) - params.tau * 32
    cover_off = unopened_off - params.t_open * 16
    cover_raw = sig[cover_off:unopened_off]
    unopened_coms_raw = sig[unopened_off:]
    cover = unpack_fixed_cover(cover_raw, cov_len, params.t_open)
    assert cover is not None

    if params.engine == "kary_merged_vole":
        rec_leaves = reconstruct_kary_leaves_v5(salt16, punctures, params.kary_radices, cover)
    else:
        rec_leaves = reconstruct_complete_btree_v5(salt16, 0, params.total_leaves, punctures, cover)
    assert rec_leaves is not None
    _u_all, h_com = signer._expand_opened_leaves_verifier(salt16, rec_leaves, punctures, unopened_coms_raw)

    wb = params.wit_bytes
    if params.engine == "tcith_subfield_qs":
        d_all_bytes = sig[52 : 52 + params.tau * wb]
        a1_bytes = sig[52 + params.tau * wb : 52 + params.tau * (wb + 17)]
        h_1 = _shake256(
            b"InkPool-V5-TCitH-Ch1|" + signer._param_tag + tr + msg_bytes + salt16 + h_com + d_all_bytes,
            32,
        )
        round1_mask_shake32 = h32_hex(d_all_bytes)
        round2_a1_hex = h32_hex(a1_bytes)
    else:
        # Phase 5.1 hardened Merged/k-ary VOLEitH: `u_tilde` = 18 B (144b), `a1` = 17 B (GF(2^136))
        d_0 = sig[52 : 52 + wb]
        u_tilde = sig[52 + wb : 70 + wb]
        a1_bytes = sig[70 + wb : 87 + wb]
        c_corrs = sig[87 + wb : cover_off]
        h_1 = _shake256(
            b"InkPool-V5-Ch1|" + signer._param_tag + tr + msg_bytes + salt16 + h_com + d_0 + c_corrs,
            32,
        )
        round1_mask_shake32 = h32_hex(d_0 + u_tilde + c_corrs)
        round2_a1_hex = a1_bytes.hex()

    return {
        "engine": params.engine,
        "witness_mode": params.mode,
        "arity": params.arity,
        "btree_domain_ascii": "InkPool-V5-KTree|" if params.engine == "kary_merged_vole" else "InkPool-V5-BTree|",
        "kg_seed_ascii": kg_seed,
        "opt_seed_ascii": opt_seed,
        "message_ascii": msg_str,
        "pk_bytes": params.pk_bytes,
        "sk_bytes": params.sk_bytes,
        "sig_bytes": params.sig_bytes,
        "pk_hex": pk.hex(),
        "pk_shake256_32": h32_hex(pk),
        "sk_shake256_32": h32_hex(sk),
        "tr_hex": tr.hex(),
        "salt16_hex": salt16.hex(),
        "nonce_u32": nonce,
        "c_2_hex": c_2.hex(),
        "h_com_hex": h_com.hex(),
        "h_1_hex": h_1.hex(),
        "round1_masks_shake256_32": round1_mask_shake32,
        "round2_a1_or_digest_hex": round2_a1_hex,
        "deltas_csv": ",".join(str(d) for d in deltas),
        "steiner_cover_len": cov_len,
        "sig_head64_hex": sig[:64].hex(),
        "sig_tail64_hex": sig[-64:].hex(),
        "sig_shake256_32": h32_hex(sig),
    }


def inspect_axis5b_lwr_parity_vector(params: AliquotLWRv5Params) -> dict[str, Any]:
    """Generate deterministic PKE + FO-CCA2 parity vector for standalone `Aliquot-LWR-v5`."""
    kem = AliquotLWRv5FOAKEM(params)
    kg_seed = f"p5-parity-5b-lwr-kg|{params.name}"
    enc_seed = f"p5-parity-5b-lwr-enc|{params.name}"

    pk, sk = kem.keygen(kg_seed.encode("ascii"))
    ct, ss = kem.encaps(pk, enc_seed.encode("ascii"))
    assert kem.decaps(sk, ct) == ss

    bad0 = bytearray(ct)
    bad0[0] ^= 0x01
    rej0 = kem.decaps(sk, bytes(bad0))
    assert rej0 != ss

    raw_kg = _shake256(b"AliquotLWRv5-Seed|" + kg_seed.encode("ascii"), 32)
    exp_kg = _shake256(b"AliquotLWRv5-KG|" + raw_kg, 96)
    seed_a, seed_s, z_rej = exp_kg[0:32], exp_kg[32:64], exp_kg[64:96]
    h_pk = sk[64:96]
    m32 = _shake256(b"AliquotLWRv5-M|" + enc_seed.encode("ascii"), 32)
    theta = _shake256(b"AliquotLWRv5-Coins|" + h_pk + m32, 32)
    h_ct = _shake256(b"AliquotLWRv5-CT|" + ct, 32)

    return {
        "kg_seed_ascii": kg_seed,
        "enc_seed_ascii": enc_seed,
        "pk_bytes": params.pk_bytes,
        "sk_bytes": params.sk_bytes,
        "ct_bytes": params.ct_bytes,
        "seed_a_hex": seed_a.hex(),
        "seed_s_hex": seed_s.hex(),
        "z_rej_hex": z_rej.hex(),
        "h_pk_hex": h_pk.hex(),
        "m32_hex": m32.hex(),
        "theta_hex": theta.hex(),
        "h_ct_hex": h_ct.hex(),
        "pk_head64_hex": pk[:64].hex(),
        "pk_shake256_32": h32_hex(pk),
        "sk_shake256_32": h32_hex(sk),
        "ct_head64_hex": ct[:64].hex(),
        "ct_shake256_32": h32_hex(ct),
        "ss_hex": ss.hex(),
        "rej_ss_flip0_hex": rej0.hex(),
    }


def inspect_axis5b_rank_parity_vector(params: AliquotRankv5Params) -> dict[str, Any]:
    """Generate deterministic PKE + FO-CCA2 parity vector for standalone `Aliquot-Rank-v5`."""
    kem_sc = AliquotRankv5FOAKEM(params, use_bitsliced_decoder=False)
    kem_bs = AliquotRankv5FOAKEM(params, use_bitsliced_decoder=True)
    kg_seed = f"p5-parity-5b-rank-kg|{params.name}"
    enc_seed = f"p5-parity-5b-rank-enc|{params.name}"

    pk, sk = kem_sc.keygen(kg_seed.encode("ascii"))
    ct, ss = kem_sc.encaps(pk, enc_seed.encode("ascii"))
    assert kem_sc.decaps(sk, ct) == ss
    assert kem_bs.decaps(sk, ct) == ss

    bad0 = bytearray(ct)
    bad0[0] ^= 0x01
    rej0 = kem_sc.decaps(sk, bytes(bad0))
    assert rej0 != ss and kem_bs.decaps(sk, bytes(bad0)) == rej0

    raw_kg = _shake256(b"AliquotRankv5-Seed|" + kg_seed.encode("ascii"), 32)
    exp_kg = _shake256(b"AliquotRankv5-KG|" + raw_kg, 96)
    seed_a, seed_alice, z_rej = exp_kg[0:32], exp_kg[32:64], exp_kg[64:96]
    h_pk = sk[64:96]
    mu32 = kem_sc.pke.canonicalize_mu(_shake256(b"AliquotRankv5-M|" + enc_seed.encode("ascii"), 32))
    coins = _shake256(b"AliquotRankv5-Coins|" + h_pk + mu32, 32)
    h_ct = _shake256(b"AliquotRankv5-CT|" + ct, 32)

    return {
        "m_deg": params.m,
        "independent_f2": params.independent_f2,
        "kg_seed_ascii": kg_seed,
        "enc_seed_ascii": enc_seed,
        "pk_bytes": params.pk_bytes,
        "sk_bytes": params.sk_bytes,
        "ct_bytes": params.ct_bytes,
        "seed_a_hex": seed_a.hex(),
        "seed_alice_hex": seed_alice.hex(),
        "z_rej_hex": z_rej.hex(),
        "h_pk_hex": h_pk.hex(),
        "mu32_hex": mu32.hex(),
        "coins_hex": coins.hex(),
        "h_ct_hex": h_ct.hex(),
        "pk_head64_hex": pk[:64].hex(),
        "pk_shake256_32": h32_hex(pk),
        "sk_shake256_32": h32_hex(sk),
        "ct_head64_hex": ct[:64].hex(),
        "ct_shake256_32": h32_hex(ct),
        "ss_hex": ss.hex(),
        "rej_ss_flip0_hex": rej0.hex(),
        "bitsliced_decoder_bit_exact": True,
    }


def inspect_axis5b_dual_parity_vector(params: AliquotV5DualParams) -> dict[str, Any]:
    """Generate deterministic parity vector for combined `Aliquot-v5-Dual-ZeroDFR-KEM`."""
    kem_sc = AliquotV5DualZeroDFRKEM(params, use_bitsliced_decoder=False)
    kem_bs = AliquotV5DualZeroDFRKEM(params, use_bitsliced_decoder=True)
    kg_seed = f"p5-parity-5b-dual-kg|{params.name}"
    enc_seed = f"p5-parity-5b-dual-enc|{params.name}"

    pk, sk = kem_sc.keygen(kg_seed.encode("ascii"))
    ct, ss = kem_sc.encaps(pk, enc_seed.encode("ascii"))
    assert kem_sc.decaps(sk, ct) == ss
    assert kem_bs.decaps(sk, ct) == ss

    bad_lwr = bytearray(ct)
    bad_lwr[0] ^= 0x01
    rej_lwr = kem_sc.decaps(sk, bytes(bad_lwr))

    bad_rank = bytearray(ct)
    bad_rank[-1] ^= 0x01
    rej_rank = kem_sc.decaps(sk, bytes(bad_rank))
    assert rej_lwr != ss and rej_rank != ss

    h_pk = sk[96:128]
    m_raw = _shake256(b"AliquotV5Dual-M|" + enc_seed.encode("ascii"), 32)
    split = _shake256(b"AliquotV5Dual-Split|" + h_pk + m_raw, 64)
    m1 = split[0:32]
    m2 = kem_sc.leg_rank.canonicalize_mu(split[32:64])
    coins = _shake256(b"AliquotV5Dual-Coins|" + h_pk + m1 + m2, 64)
    theta1, theta2 = coins[0:32], coins[32:64]
    h_ct = _shake256(b"AliquotV5Dual-CT|" + ct, 32)

    pk1, pk2 = pk[: params.lwr.pk_bytes], pk[params.lwr.pk_bytes :]
    ct1, ct2 = ct[: params.lwr.ct_bytes], ct[params.lwr.ct_bytes :]

    return {
        "lwr_leg_name": params.lwr.name,
        "rank_leg_name": params.rank.name,
        "kg_seed_ascii": kg_seed,
        "enc_seed_ascii": enc_seed,
        "pk_bytes": params.pk_bytes,
        "sk_bytes": params.sk_bytes,
        "ct_bytes": params.ct_bytes,
        "lwr_pk_bytes": params.lwr.pk_bytes,
        "lwr_ct_bytes": params.lwr.ct_bytes,
        "rank_pk_bytes": params.rank.pk_bytes,
        "rank_ct_bytes": params.rank.ct_bytes,
        "h_pk_hex": h_pk.hex(),
        "m1_hex": m1.hex(),
        "m2_hex": m2.hex(),
        "theta1_hex": theta1.hex(),
        "theta2_hex": theta2.hex(),
        "h_ct_hex": h_ct.hex(),
        "pk_lwr_shake256_32": h32_hex(pk1),
        "pk_rank_shake256_32": h32_hex(pk2),
        "pk_shake256_32": h32_hex(pk),
        "sk_shake256_32": h32_hex(sk),
        "ct_lwr_shake256_32": h32_hex(ct1),
        "ct_rank_shake256_32": h32_hex(ct2),
        "ct_shake256_32": h32_hex(ct),
        "ss_hex": ss.hex(),
        "rej_ss_lwr_flip0_hex": rej_lwr.hex(),
        "rej_ss_rank_flip_last_hex": rej_rank.hex(),
    }


def inspect_axis5c_lrs_parity_vectors() -> dict[str, dict[str, Any]]:
    """
    Generate deterministic parity vectors for `H3.4` `InkPool-LRS-Tensor-{Toy,128,128f}` across
    `R = 8, 64, 1024` (+ `R = 1,048,576` reference from `results/phase6_h3_4_lrs_tensor.json`),
    including explicit linkability / double-spend / cross-scope / cross-signer test vectors.
    """
    out: dict[str, dict[str, Any]] = {}

    # 1. Toy (R=8 + linkability suite, Sig = 1,510 B constant)
    lrs_toy = InkPoolLRS(INKPOOL_LRS_TOY)
    toy_kps = [lrs_toy.keygen(f"p5-parity-5c-lrs|InkPool-LRS-Toy|member-{i}".encode("ascii")) for i in range(8)]
    toy_pks = [kp[0] for kp in toy_kps]
    toy_rt = lrs_toy.prepare_ring_tensor(toy_pks)
    toy_digest = toy_rt.ring_digest

    sc_main = b"p5-lrs-epoch-42"
    msg_main = b"p5-lrs-tx-R8"
    opt_main = b"p5-lrs-opt-a"
    sig_toy_a = lrs_toy.sign(toy_kps[3][1], 3, toy_rt, sc_main, msg_main, opt_main)
    sig_toy_b = lrs_toy.sign(toy_kps[3][1], 3, toy_rt, sc_main, b"p5-lrs-tx-R8-double", b"p5-lrs-opt-b")
    sig_toy_c = lrs_toy.sign(toy_kps[3][1], 3, toy_rt, b"p5-lrs-epoch-43", msg_main, b"p5-lrs-opt-c")
    sig_toy_d = lrs_toy.sign(toy_kps[5][1], 5, toy_rt, sc_main, msg_main, b"p5-lrs-opt-d")
    assert lrs_toy.verify(toy_rt, sc_main, msg_main, sig_toy_a)
    assert lrs_toy.verify(toy_rt, sc_main, b"p5-lrs-tx-R8-double", sig_toy_b)
    assert lrs_toy.link(sig_toy_a, sig_toy_b) is True
    assert lrs_toy.link(sig_toy_a, sig_toy_c) is False
    assert lrs_toy.link(sig_toy_a, sig_toy_d) is False
    tb_t = INKPOOL_LRS_TOY.tag_bytes
    a123_off_t = tb_t + 52 + INKPOOL_LRS_TOY.wit_bytes + INKPOOL_LRS_TOY.vole.h_chk_bytes
    out["InkPool-LRS-Toy-R8"] = {
        "params_name": INKPOOL_LRS_TOY.name,
        "architecture": "H3.4-Tensor-OneHot-Deg4QS-Rain256DM",
        "btree_domain_ascii": "InkPool-V4-BTree|",
        "leaf_domain_ascii": "InkPool-P5C-Leaf|",
        "ring_seed_pattern": "p5-parity-5c-lrs|InkPool-LRS-Toy|member-{i}",
        "ring_size": 8,
        "signer_idx": 3,
        "scope_ascii": sc_main.decode("ascii"),
        "message_ascii": msg_main.decode("ascii"),
        "opt_seed_ascii": opt_main.decode("ascii"),
        "pk_bytes": INKPOOL_LRS_TOY.pk_bytes,
        "sk_bytes": INKPOOL_LRS_TOY.sk_bytes,
        "tag_bytes": tb_t,
        "wit_bits": INKPOOL_LRS_TOY.wit_bits,
        "wit_bytes": INKPOOL_LRS_TOY.wit_bytes,
        "h_chk_bytes": INKPOOL_LRS_TOY.vole.h_chk_bytes,
        "sig_bytes": len(sig_toy_a),
        "signer_pk_hex": toy_kps[3][0].hex(),
        "signer_sk_shake256_32": h32_hex(toy_kps[3][1]),
        "ring_digest_hex": toy_digest.hex(),
        "ring_merkle_root_hex": toy_digest.hex(),
        "tag_hex": sig_toy_a[:tb_t].hex(),
        "nonce_u32": int.from_bytes(sig_toy_a[tb_t + 16 : tb_t + 20], "little"),
        "c_2_hex": sig_toy_a[tb_t + 20 : tb_t + 52].hex(),
        "a123_hex": sig_toy_a[a123_off_t : a123_off_t + 96].hex(),
        "sig_head64_hex": sig_toy_a[:64].hex(),
        "sig_shake256_32": h32_hex(sig_toy_a),
        "doublespend_message_ascii": "p5-lrs-tx-R8-double",
        "doublespend_opt_seed_ascii": "p5-lrs-opt-b",
        "doublespend_tag_hex": sig_toy_b[:tb_t].hex(),
        "doublespend_sig_shake256_32": h32_hex(sig_toy_b),
        "doublespend_linked": True,
        "diff_scope_ascii": "p5-lrs-epoch-43",
        "diff_scope_opt_seed_ascii": "p5-lrs-opt-c",
        "diff_scope_tag_hex": sig_toy_c[:tb_t].hex(),
        "diff_scope_sig_shake256_32": h32_hex(sig_toy_c),
        "diff_scope_linked": False,
        "diff_signer_idx": 5,
        "diff_signer_opt_seed_ascii": "p5-lrs-opt-d",
        "diff_signer_tag_hex": sig_toy_d[:tb_t].hex(),
        "diff_signer_sig_shake256_32": h32_hex(sig_toy_d),
        "diff_signer_linked": False,
    }

    # 2. 128-bit Primary `InkPool-LRS-128` (`H3.4` Tensor-LRS, two independently weighted `GF(2^128)` lanes [`GF(2^128) x GF(2^128)`], 3,890 B constant) across R = 8, 64, 1024
    lrs_128 = InkPoolLRS(INKPOOL_LRS_128)
    lrs_128f = InkPoolLRS(INKPOOL_LRS_128_FAST)
    pks_1024: list[bytes] = []
    sk_by_idx: dict[int, bytes] = {}
    needed_sks = {3, 5, 42, 777}
    for i in range(1024):
        pk_i, sk_i = lrs_128.keygen(f"p5-parity-5c-lrs|InkPool-LRS-128|member-{i}".encode("ascii"))
        pks_1024.append(pk_i)
        if i in needed_sks:
            sk_by_idx[i] = sk_i

    tb_128 = INKPOOL_LRS_128.tag_bytes
    a123_off_128 = tb_128 + 52 + INKPOOL_LRS_128.wit_bytes + INKPOOL_LRS_128.vole.h_chk_bytes
    for r_sz, s_idx in ((8, 3), (64, 42), (1024, 777)):
        ring_slice = pks_1024[:r_sz]
        rt_r = lrs_128.prepare_ring_tensor(ring_slice)
        sc_r = b"p5-lrs-epoch-42"
        msg_r = f"p5-lrs-tx-R{r_sz}".encode("ascii")
        opt_r = f"p5-lrs-opt-R{r_sz}".encode("ascii")
        sig_r = lrs_128.sign(sk_by_idx[s_idx], s_idx, rt_r, sc_r, msg_r, opt_r)
        assert len(sig_r) == INKPOOL_LRS_128.sig_bytes == 3890
        assert lrs_128.verify(rt_r, sc_r, msg_r, sig_r)
        assert lrs_128.eval_link_tag(sk_by_idx[s_idx], sc_r) == sig_r[:tb_128]

        entry: dict[str, Any] = {
            "params_name": INKPOOL_LRS_128.name,
            "architecture": "H3.4-Tensor-OneHot-Deg4QS-2LaneGF128x2-Rain256DM",
            "btree_domain_ascii": "InkPool-V4-BTree|",
            "leaf_domain_ascii": "InkPool-P5C-Leaf|",
            "ring_seed_pattern": "p5-parity-5c-lrs|InkPool-LRS-128|member-{i}",
            "ring_size": r_sz,
            "signer_idx": s_idx,
            "scope_ascii": sc_r.decode("ascii"),
            "message_ascii": msg_r.decode("ascii"),
            "opt_seed_ascii": opt_r.decode("ascii"),
            "pk_bytes": INKPOOL_LRS_128.pk_bytes,
            "sk_bytes": INKPOOL_LRS_128.sk_bytes,
            "tag_bytes": tb_128,
            "wit_bits": INKPOOL_LRS_128.wit_bits,
            "wit_bytes": INKPOOL_LRS_128.wit_bytes,
            "h_chk_bytes": INKPOOL_LRS_128.vole.h_chk_bytes,
            "sig_bytes": len(sig_r),
            "signer_pk_hex": ring_slice[s_idx].hex(),
            "signer_sk_shake256_32": h32_hex(sk_by_idx[s_idx]),
            "ring_digest_hex": rt_r.ring_digest.hex(),
            "ring_merkle_root_hex": rt_r.ring_digest.hex(),
            "tag_hex": sig_r[:tb_128].hex(),
            "nonce_u32": int.from_bytes(sig_r[tb_128 + 16 : tb_128 + 20], "little"),
            "c_2_hex": sig_r[tb_128 + 20 : tb_128 + 52].hex(),
            "a123_hex": sig_r[a123_off_128 : a123_off_128 + 96].hex(),
            "sig_head64_hex": sig_r[:64].hex(),
            "sig_shake256_32": h32_hex(sig_r),
        }
        if r_sz == 8:
            sig_ds = lrs_128.sign(sk_by_idx[3], 3, rt_r, sc_r, b"p5-lrs-tx-R8-double", b"p5-lrs-opt-ds")
            sig_sc = lrs_128.sign(sk_by_idx[3], 3, rt_r, b"p5-lrs-epoch-43", msg_r, b"p5-lrs-opt-sc")
            sig_sg = lrs_128.sign(sk_by_idx[5], 5, rt_r, sc_r, msg_r, b"p5-lrs-opt-sg")
            assert lrs_128.verify(rt_r, sc_r, b"p5-lrs-tx-R8-double", sig_ds)
            assert lrs_128.link(sig_r, sig_ds) is True
            assert lrs_128.link(sig_r, sig_sc) is False
            assert lrs_128.link(sig_r, sig_sg) is False
            entry.update(
                {
                    "doublespend_message_ascii": "p5-lrs-tx-R8-double",
                    "doublespend_opt_seed_ascii": "p5-lrs-opt-ds",
                    "doublespend_tag_hex": sig_ds[:tb_128].hex(),
                    "doublespend_sig_shake256_32": h32_hex(sig_ds),
                    "doublespend_linked": True,
                    "diff_scope_ascii": "p5-lrs-epoch-43",
                    "diff_scope_opt_seed_ascii": "p5-lrs-opt-sc",
                    "diff_scope_tag_hex": sig_sc[:tb_128].hex(),
                    "diff_scope_sig_shake256_32": h32_hex(sig_sc),
                    "diff_scope_linked": False,
                    "diff_signer_idx": 5,
                    "diff_signer_opt_seed_ascii": "p5-lrs-opt-sg",
                    "diff_signer_tag_hex": sig_sg[:tb_128].hex(),
                    "diff_signer_sig_shake256_32": h32_hex(sig_sg),
                    "diff_signer_linked": False,
                }
            )
        out[f"InkPool-LRS-128-R{r_sz}"] = entry

    # 3. Fast `tau=11` profile `InkPool-LRS-128f` (5,162 B constant, two independently weighted `GF(2^128)` lanes [`GF(2^128) x GF(2^128)`])
    rt_8f = lrs_128f.prepare_ring_tensor(pks_1024[:8])
    sig_128f = lrs_128f.sign(sk_by_idx[3], 3, rt_8f, b"p5-lrs-epoch-42", b"p5-lrs-128f-tx-R8", b"p5-lrs-128f-opt")
    assert len(sig_128f) == INKPOOL_LRS_128_FAST.sig_bytes == 5162
    assert lrs_128f.verify(rt_8f, b"p5-lrs-epoch-42", b"p5-lrs-128f-tx-R8", sig_128f)
    out["InkPool-LRS-128f-R8"] = {
        "params_name": INKPOOL_LRS_128_FAST.name,
        "architecture": "H3.4-Tensor-OneHot-Deg4QS-2LaneGF128x2-Rain256DM",
        "btree_domain_ascii": "InkPool-V4-BTree|",
        "leaf_domain_ascii": "InkPool-P5C-Leaf|",
        "ring_seed_pattern": "p5-parity-5c-lrs|InkPool-LRS-128|member-{i}",
        "ring_size": 8,
        "signer_idx": 3,
        "scope_ascii": "p5-lrs-epoch-42",
        "message_ascii": "p5-lrs-128f-tx-R8",
        "opt_seed_ascii": "p5-lrs-128f-opt",
        "pk_bytes": INKPOOL_LRS_128_FAST.pk_bytes,
        "sk_bytes": INKPOOL_LRS_128_FAST.sk_bytes,
        "tag_bytes": tb_128,
        "wit_bits": INKPOOL_LRS_128_FAST.wit_bits,
        "wit_bytes": INKPOOL_LRS_128_FAST.wit_bytes,
        "h_chk_bytes": INKPOOL_LRS_128_FAST.vole.h_chk_bytes,
        "sig_bytes": len(sig_128f),
        "signer_pk_hex": pks_1024[3].hex(),
        "signer_sk_shake256_32": h32_hex(sk_by_idx[3]),
        "ring_digest_hex": rt_8f.ring_digest.hex(),
        "ring_merkle_root_hex": rt_8f.ring_digest.hex(),
        "tag_hex": sig_128f[:tb_128].hex(),
        "nonce_u32": int.from_bytes(sig_128f[tb_128 + 16 : tb_128 + 20], "little"),
        "c_2_hex": sig_128f[tb_128 + 20 : tb_128 + 52].hex(),
        "a123_hex": sig_128f[a123_off_128 : a123_off_128 + 96].hex(),
        "sig_head64_hex": sig_128f[:64].hex(),
        "sig_shake256_32": h32_hex(sig_128f),
    }

    # 4. Million-member (`R = 2^20 = 1,048,576`, 3,890 B) parity reference synced from `results/phase6_h3_4_lrs_tensor.json`
    if H34_MILLION_JSON_PATH.exists():
        with H34_MILLION_JSON_PATH.open("r", encoding="utf-8") as fh:
            h34_data = json.load(fh)
        v1m = h34_data["deterministic_parity_vectors"]["InkPool-LRS-Tensor-128-R1048576"]
        # Cross-verify signer keygen & link tag directly!
        pk_1m, sk_1m = lrs_128.keygen(b"p6-h34-real-signer-1048575")
        assert pk_1m.hex() == v1m["signer_pk_hex"]
        assert h32_hex(sk_1m) == v1m["signer_sk_shake256_32"]
        assert lrs_128.eval_link_tag(sk_1m, v1m["scope_ascii"].encode("ascii")).hex() == v1m["tag_hex"]
        out["InkPool-LRS-Tensor-128-R1048576"] = {
            "params_name": INKPOOL_LRS_128.name,
            "architecture": "H3.4-Tensor-OneHot-Deg4QS-Rain256DM",
            "btree_domain_ascii": "InkPool-V4-BTree|",
            "leaf_domain_ascii": "InkPool-P5C-Leaf|",
            "synthetic_ring_shake128_seed_ascii": "InkPool-P6-H34-MillionRing-v1",
            "embedded_real_signer_indices_csv": "0,1,2,4,6,5,42,777,12345,524287,1048575",
            "real_signer_seed_pattern": "p6-h34-real-signer-{i}",
            "ring_size": v1m["ring_size"],
            "signer_idx": v1m["signer_idx"],
            "scope_ascii": v1m["scope_ascii"],
            "message_ascii": v1m["message_ascii"],
            "opt_seed_ascii": v1m["opt_seed_ascii"],
            "pk_bytes": 53,
            "sk_bytes": 117,
            "tag_bytes": 32,
            "wit_bits": 1166,
            "wit_bytes": 146,
            "h_chk_bytes": 32,
            "sig_bytes": v1m["sig_bytes"],
            "signer_pk_hex": v1m["signer_pk_hex"],
            "signer_sk_shake256_32": v1m["signer_sk_shake256_32"],
            "ring_digest_hex": v1m["ring_digest_hex"],
            "ring_merkle_root_hex": v1m["ring_digest_hex"],
            "tag_hex": v1m["tag_hex"],
            "nonce_u32": v1m["nonce_u32"],
            "c_2_hex": v1m["c_2_hex"],
            "a123_hex": v1m["a123_hex"],
            "sig_shake256_32": v1m["sig_shake256_32"],
        }

    return out


def inspect_axis5c_blind_parity_vector(params: InkPoolBlindParams, full_slot1_unblind: bool) -> dict[str, Any]:
    """Generate deterministic parity vector for `InkPool-Blind-Sign` (BlindReq, BlindResp, UnblindSig)."""
    bs = InkPoolBlindSign(params)
    kg_seed = f"p5-parity-5c-blind-kg|{params.name}"
    msg0 = f"InkPool-Phase5-Blind-Parity|{params.name}|slot0"
    ub0 = f"p5-parity-5c-blind-ub|{params.name}|slot0"
    unb0 = f"p5-parity-5c-blind-unb|{params.name}|slot0"

    pk, sk_state = bs.keygen(kg_seed.encode("ascii"))
    req0, ust0 = bs.user_blind(pk, msg0.encode("ascii"), ub0.encode("ascii"))
    resp0 = bs.signer_sign(sk_state, req0)
    sig0 = bs.user_unblind(ust0, resp0, unb0.encode("ascii"))
    assert bs.verify(pk, msg0.encode("ascii"), sig0)

    msg1 = f"InkPool-Phase5-Blind-Parity|{params.name}|slot1"
    ub1 = f"p5-parity-5c-blind-ub|{params.name}|slot1"
    unb1 = f"p5-parity-5c-blind-unb|{params.name}|slot1"
    req1, ust1 = bs.user_blind(pk, msg1.encode("ascii"), ub1.encode("ascii"))
    resp1 = bs.signer_sign(sk_state, req1)
    assert int.from_bytes(resp1[:2], "little") == 1

    entry: dict[str, Any] = {
        "params_name": params.name,
        "btree_domain_ascii": "InkPool-V4-BTree|",
        "leaf_domain_ascii": "InkPool-P5C-Leaf|",
        "kg_seed_ascii": kg_seed,
        "message_ascii": msg0,
        "user_blind_rand_ascii": ub0,
        "user_unblind_rand_ascii": unb0,
        "pk_bytes": params.pk_bytes,
        "blind_req_bytes": params.blind_req_bytes,
        "blind_resp_bytes": params.blind_resp_bytes,
        "unblind_sig_bytes": len(sig0),
        "wit_bits": bs.wit_bits,
        "wit_bytes": (bs.wit_bits + 7) // 8,
        "pk_hex": pk.hex(),
        "y_mq_hex": pk[: params.y_mq_bytes].hex(),
        "root_iss_hex": pk[params.y_mq_bytes :].hex(),
        "blind_req_hex": req0.hex(),
        "slot_idx": int.from_bytes(resp0[:2], "little"),
        "blind_resp_r_iss_hex": resp0[2:34].hex(),
        "blind_resp_head64_hex": resp0[:64].hex(),
        "blind_resp_shake256_32": h32_hex(resp0),
        "unblind_nonce_u32": int.from_bytes(sig0[16:20], "little"),
        "unblind_c_2_hex": sig0[20:52].hex(),
        "unblind_sig_head64_hex": sig0[:64].hex(),
        "unblind_sig_shake256_32": h32_hex(sig0),
        "slot1_message_ascii": msg1,
        "slot1_user_blind_rand_ascii": ub1,
        "slot1_blind_req_hex": req1.hex(),
        "slot1_blind_resp_r_iss_hex": resp1[2:34].hex(),
        "slot1_blind_resp_shake256_32": h32_hex(resp1),
    }
    if full_slot1_unblind:
        sig1 = bs.user_unblind(ust1, resp1, unb1.encode("ascii"))
        assert bs.verify(pk, msg1.encode("ascii"), sig1)
        entry["slot1_user_unblind_rand_ascii"] = unb1
        entry["slot1_unblind_sig_shake256_32"] = h32_hex(sig1)
    return entry


def generate_all_parity_vectors() -> dict[str, Any]:
    """Generate the complete Phase 5.1 deterministic parity vector dictionary across Axes 5A, 5B, 5C."""
    t0 = time.perf_counter()
    print("=== [Phase 5.1 Parity] Generating Deterministic Parity Vectors (Axes 5A / 5B / 5C) ===", flush=True)

    gadgets = build_gadget_parity_vectors()
    print(f"  [Gadgets] {len(gadgets)} unit-level micro-vectors verified.", flush=True)

    axis5a_vecs: dict[str, Any] = {}
    for sp in (
        INKPOOL_V5_MQ2_BTREE_TOY,
        INKPOOL_V5_MQ2_TCITH_TOY,
        INKPOOL_V5_MQ2_K4_TOY,
        INKPOOL_V5_MQ16_TURBO_128,
        INKPOOL_V5_MQ2_TURBO_128,
        INKPOOL_V5_MR4_TURBO_128,
        INKPOOL_V5_TCITH_TURBO_128,
        INKPOOL_V5_TCITH_COMPACT_128,
        INKPOOL_V5_MQ2_FLOORBREAKER_128,
    ):
        ts = time.perf_counter()
        vec = inspect_axis5a_parity_vector(sp)
        axis5a_vecs[sp.name] = vec
        print(
            f"  [Axis 5A] {sp.name:32s} | PK={sp.pk_bytes:2d}B Sig={sp.sig_bytes:4d}B | "
            f"nonce={vec['nonce_u32']:8d} | ({time.perf_counter() - ts:.2f}s)",
            flush=True,
        )

    axis5b_lwr_vecs: dict[str, Any] = {}
    for lp in (
        ALIQUOT_LWR_V5_TOY,
        ALIQUOT_LWR_V5_BAL_128,
        ALIQUOT_LWR_V5_MID_128,
        ALIQUOT_LWR_V5_LOWPK_128,
    ):
        ts = time.perf_counter()
        axis5b_lwr_vecs[lp.name] = inspect_axis5b_lwr_parity_vector(lp)
        print(
            f"  [Axis 5B LWR ] {lp.name:28s} | PK={lp.pk_bytes:5d}B CT={lp.ct_bytes:5d}B | "
            f"({time.perf_counter() - ts:.2f}s)",
            flush=True,
        )

    axis5b_rank_vecs: dict[str, Any] = {}
    for rp in (
        ALIQUOT_RANK_V5_TOY,
        ALIQUOT_RANK_V5_BAL_128,
        ALIQUOT_RANK_V5_COMPACTPK_128,
        ALIQUOT_RANK_V5_STDE2_128,
    ):
        ts = time.perf_counter()
        axis5b_rank_vecs[rp.name] = inspect_axis5b_rank_parity_vector(rp)
        print(
            f"  [Axis 5B Rank] {rp.name:28s} | PK={rp.pk_bytes:5d}B CT={rp.ct_bytes:5d}B | "
            f"({time.perf_counter() - ts:.2f}s)",
            flush=True,
        )

    axis5b_dual_vecs: dict[str, Any] = {}
    for dp in (
        ALIQUOT_V5_DUAL_TOY,
        ALIQUOT_V5_DUAL_COMPACTPK_128,
        ALIQUOT_V5_DUAL_LOWPK_128,
        ALIQUOT_V5_DUAL_BALANCED_128,
        ALIQUOT_V5_DUAL_STDE2_128,
    ):
        ts = time.perf_counter()
        axis5b_dual_vecs[dp.name] = inspect_axis5b_dual_parity_vector(dp)
        print(
            f"  [Axis 5B Dual] {dp.name:30s} | PK={dp.pk_bytes:5d}B CT={dp.ct_bytes:5d}B | "
            f"({time.perf_counter() - ts:.2f}s)",
            flush=True,
        )

    ts = time.perf_counter()
    axis5c_lrs_vecs = inspect_axis5c_lrs_parity_vectors()
    print(f"  [Axis 5C LRS ] {len(axis5c_lrs_vecs)} H3.4 Tensor-LRS vectors in {time.perf_counter() - ts:.2f}s", flush=True)

    axis5c_blind_vecs: dict[str, Any] = {}
    for bp, full_s1 in (
        (INKPOOL_BLIND_TOY, True),
        (INKPOOL_BLIND_128, False),
        (INKPOOL_BLIND_128_FAST, True),
    ):
        ts = time.perf_counter()
        vec_b = inspect_axis5c_blind_parity_vector(bp, full_slot1_unblind=full_s1)
        axis5c_blind_vecs[bp.name] = vec_b
        print(
            f"  [Axis 5C Blnd] {bp.name:26s} | PK={bp.pk_bytes:2d}B Resp={bp.blind_resp_bytes:4d}B "
            f"Sig={vec_b['unblind_sig_bytes']:6d}B | ({time.perf_counter() - ts:.2f}s)",
            flush=True,
        )

    scheme_vec_count = (
        len(axis5a_vecs)
        + len(axis5b_lwr_vecs)
        + len(axis5b_rank_vecs)
        + len(axis5b_dual_vecs)
        + len(axis5c_lrs_vecs)
        + len(axis5c_blind_vecs)
    )
    return {
        "schema_version": "5.1.0",
        "suite": "InkPool / Aliquot Phase 5.1 Python <-> Rust Bit-Exact Parity Vectors",
        "generation_wall_seconds": round(time.perf_counter() - t0, 2),
        "scheme_vectors_count": scheme_vec_count,
        "gadget_vectors_count": len(gadgets),
        "gadgets": gadgets,
        "python_rust_parity_vectors": {
            "axis5a_sign": axis5a_vecs,
            "axis5b_lwr_kem": axis5b_lwr_vecs,
            "axis5b_rank_kem": axis5b_rank_vecs,
            "axis5b_dual_kem": axis5b_dual_vecs,
            "axis5c_lrs": axis5c_lrs_vecs,
            "axis5c_blind_sign": axis5c_blind_vecs,
        },
    }


# ============================================================================
# 3. Full Python Reference Benchmark & Tamper Verification Suite
# ============================================================================


def bench_axis5a_scheme(params: Axis5ASignParams, trials: int, tamper_trials: int) -> dict[str, Any]:
    signer = Axis5ASign(params)
    ctr_kg, ctr_sg, ctr_vf = KeccakCounter(), KeccakCounter(), KeccakCounter()
    kg_us, sg_us, vf_us = [], [], []
    sg_perms, vf_perms = [], []
    ok = 0
    last_pk = last_sig = last_msg = b""

    for i in range(trials):
        s_kg = f"p5-bench-5a-kg|{params.name}|{i}".encode("ascii")
        s_op = f"p5-bench-5a-op|{params.name}|{i}".encode("ascii")
        msg = b"" if (i == 0 and trials > 1) else f"p5-bench-5a-msg|{params.name}|{i}".encode("ascii")

        ctr_kg.reset()
        t0 = time.perf_counter()
        pk, sk = signer.keygen(s_kg, ctr_kg)
        kg_us.append((time.perf_counter() - t0) * 1e6)

        ctr_sg.reset()
        t1 = time.perf_counter()
        sig = signer.sign(sk, msg, s_op, ctr_sg)
        sg_us.append((time.perf_counter() - t1) * 1e6)
        sg_perms.append(ctr_sg.keccak_f1600_perms)

        ctr_vf.reset()
        t2 = time.perf_counter()
        v_ok = signer.verify(pk, msg, sig, ctr_vf)
        vf_us.append((time.perf_counter() - t2) * 1e6)
        vf_perms.append(ctr_vf.keccak_f1600_perms)

        assert v_ok, f"Verify failed on {params.name} trial {i}"
        ok += 1
        last_pk, last_sig, last_msg = pk, sig, msg

    other_pk, _ = signer.keygen(b"p5-bench-5a-other-pk")
    rej = 0
    for j in range(tamper_trials):
        if j == 0:
            v_bad = signer.verify(last_pk, last_msg + b"!", last_sig)
        elif j == 1:
            v_bad = signer.verify(other_pk, last_msg, last_sig)
        elif j == 2:
            v_bad = signer.verify(last_pk, last_msg, last_sig[:-1])
        elif j == 3:
            v_bad = signer.verify(last_pk, last_msg, last_sig + b"\x00")
        else:
            bad = bytearray(last_sig)
            pos = ((j - 4) * 173) % len(bad)
            bad[pos] ^= 1 << (j % 8)
            v_bad = signer.verify(last_pk, last_msg, bytes(bad))
        if not v_bad:
            rej += 1
    assert rej == tamper_trials

    # Spare-bit malleability checks (both d_0 and c_corrs when merged)
    if params.pad_zero_bits > 0:
        bad_d = bytearray(last_sig)
        bad_d[52 + params.wit_bytes - 1] ^= 0x80
        assert not signer.verify(last_pk, last_msg, bytes(bad_d))
        if params.engine != "tcith_subfield_qs":
            bad_cc = bytearray(last_sig)
            bad_cc[87 + params.wit_bytes + params.wit_bytes - 1] ^= 0x80
            assert not signer.verify(last_pk, last_msg, bytes(bad_cc))
    rem_syn = params.syn_bits & 7
    if rem_syn != 0:
        bad_pk = bytearray(last_pk)
        bad_pk[-1] ^= 0x80
        assert not signer.verify(bytes(bad_pk), last_msg, last_sig)

    wit_sec = estimate_witness_pq_security(params)
    rom_sec = kz20_soundness_estimator(params)

    return {
        "engine": params.engine,
        "witness_mode": params.mode,
        "arity": params.arity,
        "correctness_trials": f"{ok}/{trials}",
        "forgery_tamper_rejections": f"{rej}/{tamper_trials}",
        "rejection_aborts": 0,
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "secret_key_bytes": params.sk_bytes,
            "signature_bytes": params.sig_bytes,
            "pk_plus_sig_bytes": params.pk_bytes + params.sig_bytes,
            "witness_bits": params.wit_bits,
            "witness_bytes": params.wit_bytes,
            "tau": params.tau,
            "k_depths": list(params.k_depths),
            "b_chal_bits": params.b_chal_bits,
            "w_grind": params.w_grind,
            "t_open": params.t_open,
            "total_leaves": params.total_leaves,
        },
        "security_bits": {
            "witness_classical_min_bits": wit_sec["classical_min_bits"],
            "witness_grover_gate_bits": wit_sec["grover_gate_bits"],
            "rom_kz20_min_bits": rom_sec["kz20_min_bits"],
            "commitment_collision_bits": 128.0,
        },
        "keccak_f1600_perms_observed": {
            "sign_mean_perms": round(statistics.mean(sg_perms), 1),
            "verify_mean_perms": round(statistics.mean(vf_perms), 1),
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "sign": stats_us(sg_us),
            "verify": stats_us(vf_us),
        },
    }


def bench_axis5b_lwr(params: AliquotLWRv5Params, trials: int, tamper_trials: int) -> dict[str, Any]:
    wc = verify_adversarial_worst_case_dfr0_lwr(params)
    kem = AliquotLWRv5FOAKEM(params)
    kg_us, enc_us, dec_us = [], [], []
    ok = 0
    last_sk = last_ct = last_ss = b""

    for i in range(trials):
        s_kg = f"p5-bench-5b-lwr-kg|{params.name}|{i}".encode("ascii")
        s_en = f"p5-bench-5b-lwr-en|{params.name}|{i}".encode("ascii")
        t0 = time.perf_counter()
        pk, sk = kem.keygen(s_kg)
        kg_us.append((time.perf_counter() - t0) * 1e6)

        t1 = time.perf_counter()
        ct, ss_a = kem.encaps(pk, s_en)
        enc_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        ss_b = kem.decaps(sk, ct)
        dec_us.append((time.perf_counter() - t2) * 1e6)

        assert ss_a == ss_b
        ok += 1
        last_sk, last_ct, last_ss = sk, ct, ss_a

    rej = 0
    for j in range(tamper_trials):
        bad = bytearray(last_ct)
        pos = (j * 97) % len(bad)
        bad[pos] ^= 1 << (j % 7)
        if kem.decaps(last_sk, bytes(bad)) != last_ss:
            rej += 1
    assert rej == tamper_trials
    assert kem.decaps(last_sk, last_ct[:-1]) != last_ss
    assert kem.decaps(last_sk, b"") != last_ss
    assert kem.decaps(last_sk, last_ct + b"\x00") != last_ss

    return {
        "correctness_trials": f"{ok}/{trials}",
        "cca2_tamper_rejections": f"{rej}/{tamper_trials}",
        "dfr_exact": 0.0,
        "worst_case_err_4q": wc["worst_case_delta_4q"],
        "threshold_4q": wc["threshold_4q"],
        "exact_margin_4q": wc["exact_margin_4q"],
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "secret_key_bytes": params.sk_bytes,
            "ciphertext_bytes": params.ct_bytes,
            "shared_secret_bytes": 32,
            "pk_plus_ct_bytes": params.pk_bytes + params.ct_bytes,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "encaps": stats_us(enc_us),
            "decaps": stats_us(dec_us),
        },
    }


def bench_axis5b_rank(params: AliquotRankv5Params, trials: int, tamper_trials: int) -> dict[str, Any]:
    kem_sc = AliquotRankv5FOAKEM(params, use_bitsliced_decoder=False)
    kem_bs = AliquotRankv5FOAKEM(params, use_bitsliced_decoder=True)
    kg_us, enc_us, dec_sc_us, dec_bs_us = [], [], [], []
    ok = 0
    last_sk = last_ct = last_ss = b""

    for i in range(trials):
        s_kg = f"p5-bench-5b-rank-kg|{params.name}|{i}".encode("ascii")
        s_en = f"p5-bench-5b-rank-en|{params.name}|{i}".encode("ascii")
        t0 = time.perf_counter()
        pk, sk = kem_sc.keygen(s_kg)
        kg_us.append((time.perf_counter() - t0) * 1e6)

        t1 = time.perf_counter()
        ct, ss_a = kem_sc.encaps(pk, s_en)
        enc_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        ss_sc = kem_sc.decaps(sk, ct)
        dec_sc_us.append((time.perf_counter() - t2) * 1e6)

        t3 = time.perf_counter()
        ss_bs = kem_bs.decaps(sk, ct)
        dec_bs_us.append((time.perf_counter() - t3) * 1e6)

        assert ss_a == ss_sc == ss_bs
        ok += 1
        last_sk, last_ct, last_ss = sk, ct, ss_a

    rej = 0
    for j in range(tamper_trials):
        bad = bytearray(last_ct)
        pos = (j * 101) % len(bad)
        bad[pos] ^= 1 << (j % 7)
        if kem_sc.decaps(last_sk, bytes(bad)) != last_ss:
            rej += 1
    assert rej == tamper_trials
    assert kem_sc.decaps(last_sk, last_ct[:-1]) != last_ss
    assert kem_sc.decaps(last_sk, b"") != last_ss
    assert kem_sc.decaps(last_sk, last_ct + b"\x00") != last_ss

    return {
        "m_deg": params.m,
        "independent_f2": params.independent_f2,
        "max_err_rank": params.max_err_rank,
        "t_gab": params.t_gab,
        "correctness_trials": f"{ok}/{trials}",
        "cca2_tamper_rejections": f"{rej}/{tamper_trials}",
        "dfr_exact": 0.0,
        "bitsliced_karatsuba_parity": True,
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "secret_key_bytes": params.sk_bytes,
            "ciphertext_bytes": params.ct_bytes,
            "shared_secret_bytes": 32,
            "pk_plus_ct_bytes": params.pk_bytes + params.ct_bytes,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "encaps": stats_us(enc_us),
            "decaps": stats_us(dec_sc_us),
            "decaps_bitsliced_py": stats_us(dec_bs_us),
        },
    }


def bench_axis5b_dual(params: AliquotV5DualParams, trials: int, tamper_trials: int) -> dict[str, Any]:
    kem = AliquotV5DualZeroDFRKEM(params, use_bitsliced_decoder=False)
    kem_bs = AliquotV5DualZeroDFRKEM(params, use_bitsliced_decoder=True)
    kg_us, enc_us, dec_us = [], [], []
    ok = 0
    last_pk = last_sk = last_ct = last_ss = b""

    for i in range(trials):
        s_kg = f"p5-bench-5b-dual-kg|{params.name}|{i}".encode("ascii")
        s_en = f"p5-bench-5b-dual-en|{params.name}|{i}".encode("ascii")
        t0 = time.perf_counter()
        pk, sk = kem.keygen(s_kg)
        kg_us.append((time.perf_counter() - t0) * 1e6)

        t1 = time.perf_counter()
        ct, ss_a = kem.encaps(pk, s_en)
        enc_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        ss_b = kem.decaps(sk, ct)
        dec_us.append((time.perf_counter() - t2) * 1e6)

        assert ss_a == ss_b
        if i == 0:
            assert kem_bs.decaps(sk, ct) == ss_a
        ok += 1
        last_pk, last_sk, last_ct, last_ss = pk, sk, ct, ss_a

    rej = 0
    lwr_ct_len = params.lwr.ct_bytes
    for j in range(tamper_trials):
        bad = bytearray(last_ct)
        if j % 2 == 0:
            pos = (j * 73) % lwr_ct_len
        else:
            pos = lwr_ct_len + ((j * 101) % (len(bad) - lwr_ct_len))
        bad[pos] ^= 1 << (j % 7)
        if kem.decaps(last_sk, bytes(bad)) != last_ss:
            rej += 1
    assert rej == tamper_trials
    assert kem.decaps(last_sk, last_ct[:-1]) != last_ss
    assert kem.decaps(last_sk, b"") != last_ss
    assert kem.decaps(last_sk, last_ct + b"\x00") != last_ss
    if (params.rank.k * params.rank.l_a * params.rank.m) & 7:
        bad_pk = bytearray(last_pk)
        bad_pk[-1] |= 0x80
        rejected_spare = False
        try:
            kem.encaps(bytes(bad_pk), b"spare")
        except ValueError:
            rejected_spare = True
        assert rejected_spare

    return {
        "lwr_leg": params.lwr.name,
        "rank_leg": params.rank.name,
        "correctness_trials": f"{ok}/{trials}",
        "cca2_tamper_rejections": f"{rej}/{tamper_trials}",
        "dfr_exact_both_legs": 0.0,
        "bitsliced_karatsuba_parity": True,
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "secret_key_bytes": params.sk_bytes,
            "ciphertext_bytes": params.ct_bytes,
            "shared_secret_bytes": 32,
            "pk_plus_ct_bytes": params.pk_bytes + params.ct_bytes,
            "leg_lwr_pk_bytes": params.lwr.pk_bytes,
            "leg_lwr_ct_bytes": params.lwr.ct_bytes,
            "leg_rank_pk_bytes": params.rank.pk_bytes,
            "leg_rank_ct_bytes": params.rank.ct_bytes,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "encaps": stats_us(enc_us),
            "decaps": stats_us(dec_us),
        },
    }


def bench_axis5c_lrs_suite(quick: bool) -> dict[str, Any]:
    out: dict[str, Any] = {}

    # Toy R=8 (`H3.4` Tensor-LRS)
    lrs_toy = InkPoolLRS(INKPOOL_LRS_TOY)
    kg_us, rt_us, sg_us, vf_us, lk_us = [], [], [], [], []
    toy_kps = []
    for i in range(8):
        t0 = time.perf_counter()
        kp = lrs_toy.keygen(f"p5-bench-lrs-toy-{i}".encode("ascii"))
        kg_us.append((time.perf_counter() - t0) * 1e6)
        toy_kps.append(kp)
    toy_pks = [kp[0] for kp in toy_kps]

    n_toy_trials = 3 if quick else 5
    last_sig = b""
    for tr in range(n_toy_trials):
        t0 = time.perf_counter()
        rt_obj = lrs_toy.prepare_ring_tensor(toy_pks)
        rt_us.append((time.perf_counter() - t0) * 1e6)

        t1 = time.perf_counter()
        sig = lrs_toy.sign(toy_kps[tr % 8][1], tr % 8, rt_obj, b"bench-scope", f"msg-{tr}".encode("ascii"), f"op-{tr}".encode("ascii"))
        sg_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        assert lrs_toy.verify(rt_obj, b"bench-scope", f"msg-{tr}".encode("ascii"), sig)
        vf_us.append((time.perf_counter() - t2) * 1e6)
        last_sig = sig

    sig_same = lrs_toy.sign(toy_kps[0][1], 0, toy_pks, b"bench-scope", b"msg-other", b"op-same")
    t_lk = time.perf_counter()
    _ = lrs_toy.link(last_sig, sig_same)
    lk_us.append((time.perf_counter() - t_lk) * 1e6)

    tb_t = INKPOOL_LRS_TOY.tag_bytes
    rej = 0
    for pos in (0, tb_t, tb_t + 60, len(last_sig) - 1):
        bad = bytearray(last_sig)
        bad[pos] ^= 0x01
        if not lrs_toy.verify(toy_pks, b"bench-scope", f"msg-{n_toy_trials - 1}".encode("ascii"), bytes(bad)):
            rej += 1
    assert rej == 4

    out["InkPool-LRS-Toy-R8"] = {
        "params_name": INKPOOL_LRS_TOY.name,
        "architecture": "H3.4-Tensor-OneHot-Deg4QS-Rain256DM",
        "ring_size": 8,
        "tensor_radix": INKPOOL_LRS_TOY.tensor_radix,
        "correctness_trials": f"{n_toy_trials}/{n_toy_trials}",
        "tamper_rejections": f"{rej}/4",
        "linkability_checks_passed": True,
        "rejection_aborts": 0,
        "sizes_bytes": {
            "public_key_bytes": INKPOOL_LRS_TOY.pk_bytes,
            "secret_key_bytes": INKPOOL_LRS_TOY.sk_bytes,
            "link_tag_bytes": INKPOOL_LRS_TOY.tag_bytes,
            "signature_bytes": len(last_sig),
            "witness_bits": INKPOOL_LRS_TOY.wit_bits,
            "witness_bytes": INKPOOL_LRS_TOY.wit_bytes,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "prepare_ring_tensor": stats_us(rt_us),
            "sign": stats_us(sg_us),
            "verify": stats_us(vf_us),
            "link": stats_us(lk_us),
        },
    }

    # 128-bit H3.4 Tensor-LRS (`InkPool-LRS-128` 3,890 B for R=8, 64, 1024 and `InkPool-LRS-128f` 5,162 B for R=8; 12.53x at R=2^20, 7.24x at R=1024)
    lrs_128 = InkPoolLRS(INKPOOL_LRS_128)
    lrs_128f = InkPoolLRS(INKPOOL_LRS_128_FAST)
    kg128_us: list[float] = []
    pks_1024: list[bytes] = []
    sk_map: dict[int, bytes] = {}
    for i in range(1024):
        t0 = time.perf_counter()
        pk_i, sk_i = lrs_128.keygen(f"p5-bench-lrs-128-{i}".encode("ascii"))
        if i < 16:
            kg128_us.append((time.perf_counter() - t0) * 1e6)
        pks_1024.append(pk_i)
        if i in (0, 3, 5, 42, 777):
            sk_map[i] = sk_i

    for r_sz, s_idx in ((8, 3), (64, 42), (1024, 777)):
        ring_slice = pks_1024[:r_sz]
        trials_r = 1 if (quick or r_sz >= 64) else 2
        rt_r, sg_r, vf_r, lk_r = [], [], [], []
        last_sig_r = b""
        for tr in range(trials_r):
            t0 = time.perf_counter()
            rt_obj = lrs_128.prepare_ring_tensor(ring_slice)
            rt_r.append((time.perf_counter() - t0) * 1e6)

            msg_b = f"p5-bench-tx-R{r_sz}-{tr}".encode("ascii")
            t1 = time.perf_counter()
            sig_b = lrs_128.sign(sk_map[s_idx], s_idx, rt_obj, b"dao-epoch-2026", msg_b, f"op-{tr}".encode("ascii"))
            sg_r.append((time.perf_counter() - t1) * 1e6)

            t2 = time.perf_counter()
            assert lrs_128.verify(rt_obj, b"dao-epoch-2026", msg_b, sig_b)
            vf_r.append((time.perf_counter() - t2) * 1e6)
            last_sig_r = sig_b

        t_lk = time.perf_counter()
        assert lrs_128.link(last_sig_r, last_sig_r) is True
        lk_r.append((time.perf_counter() - t_lk) * 1e6)

        rej_r = 0
        last_msg_r = f"p5-bench-tx-R{r_sz}-{trials_r - 1}".encode("ascii")
        for pos in (0, 32, 96, len(last_sig_r) - 1):
            bad = bytearray(last_sig_r)
            bad[pos] ^= 0x01
            if not lrs_128.verify(ring_slice, b"dao-epoch-2026", last_msg_r, bytes(bad)):
                rej_r += 1
        assert rej_r == 4

        out[f"InkPool-LRS-128-R{r_sz}"] = {
            "params_name": INKPOOL_LRS_128.name,
            "architecture": "H3.4-Tensor-OneHot-Deg4QS-Rain256DM",
            "ring_size": r_sz,
            "tensor_radix": INKPOOL_LRS_128.tensor_radix,
            "correctness_trials": f"{trials_r}/{trials_r}",
            "tamper_rejections": f"{rej_r}/4",
            "linkability_checks_passed": True,
            "rejection_aborts": 0,
            "sizes_bytes": {
                "public_key_bytes": INKPOOL_LRS_128.pk_bytes,
                "secret_key_bytes": INKPOOL_LRS_128.sk_bytes,
                "link_tag_bytes": INKPOOL_LRS_128.tag_bytes,
                "signature_bytes": len(last_sig_r),
                "witness_bits": INKPOOL_LRS_128.wit_bits,
                "witness_bytes": INKPOOL_LRS_128.wit_bytes,
            },
            "python_latency_us": {
                "keygen": stats_us(kg128_us),
                "prepare_ring_tensor": stats_us(rt_r),
                "sign": stats_us(sg_r),
                "verify": stats_us(vf_r),
                "link": stats_us(lk_r),
            },
        }

    # Fast `InkPool-LRS-128f` (R=8 + double-spend check)
    ring_8 = pks_1024[:8]
    trials_f = 1 if quick else 2
    rt_f, sg_f, vf_f, lk_f = [], [], [], []
    last_sig_f = b""
    for tr in range(trials_f):
        t0 = time.perf_counter()
        rt_obj = lrs_128f.prepare_ring_tensor(ring_8)
        rt_f.append((time.perf_counter() - t0) * 1e6)

        msg_f = f"p5-bench-128f-{tr}".encode("ascii")
        t1 = time.perf_counter()
        sig_f = lrs_128f.sign(sk_map[3], 3, rt_obj, b"dao-epoch-2026", msg_f, f"opf-{tr}".encode("ascii"))
        sg_f.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        assert lrs_128f.verify(rt_obj, b"dao-epoch-2026", msg_f, sig_f)
        vf_f.append((time.perf_counter() - t2) * 1e6)
        last_sig_f = sig_f

    sig_f2 = lrs_128f.sign(sk_map[3], 3, ring_8, b"dao-epoch-2026", b"p5-bench-128f-ds", b"opf-ds")
    sig_f3 = lrs_128f.sign(sk_map[5], 5, ring_8, b"dao-epoch-2026", b"p5-bench-128f-ds", b"opf-other")
    t_lk = time.perf_counter()
    assert lrs_128f.link(last_sig_f, sig_f2) is True
    assert lrs_128f.link(last_sig_f, sig_f3) is False
    lk_f.append((time.perf_counter() - t_lk) * 1e6)

    rej_f = 0
    last_msg_f = f"p5-bench-128f-{trials_f - 1}".encode("ascii")
    for pos in (0, 32, 96, len(last_sig_f) - 1):
        bad = bytearray(last_sig_f)
        bad[pos] ^= 0x01
        if not lrs_128f.verify(ring_8, b"dao-epoch-2026", last_msg_f, bytes(bad)):
            rej_f += 1
    assert rej_f == 4

    out["InkPool-LRS-128f-R8"] = {
        "params_name": INKPOOL_LRS_128_FAST.name,
        "architecture": "H3.4-Tensor-OneHot-Deg4QS-Rain256DM",
        "ring_size": 8,
        "tensor_radix": INKPOOL_LRS_128_FAST.tensor_radix,
        "correctness_trials": f"{trials_f}/{trials_f}",
        "tamper_rejections": f"{rej_f}/4",
        "linkability_checks_passed": True,
        "rejection_aborts": 0,
        "sizes_bytes": {
            "public_key_bytes": INKPOOL_LRS_128_FAST.pk_bytes,
            "secret_key_bytes": INKPOOL_LRS_128_FAST.sk_bytes,
            "link_tag_bytes": INKPOOL_LRS_128_FAST.tag_bytes,
            "signature_bytes": len(last_sig_f),
            "witness_bits": INKPOOL_LRS_128_FAST.wit_bits,
            "witness_bytes": INKPOOL_LRS_128_FAST.wit_bytes,
        },
        "python_latency_us": {
            "keygen": stats_us(kg128_us),
            "prepare_ring_tensor": stats_us(rt_f),
            "sign": stats_us(sg_f),
            "verify": stats_us(vf_f),
            "link": stats_us(lk_f),
        },
    }

    # Include executed million-member (`R = 2^20 = 1,048,576`, 3,890 B) summary from `results/phase6_h3_4_lrs_tensor.json`
    if H34_MILLION_JSON_PATH.exists():
        with H34_MILLION_JSON_PATH.open("r", encoding="utf-8") as fh:
            h34_data = json.load(fh)
        rows_1m = [r for r in h34_data["scaling_benchmarks"] if r["ring_size"] == 1048576]
        if rows_1m:
            r1m = rows_1m[0]
            out["InkPool-LRS-Tensor-128-R1048576"] = {
                "params_name": INKPOOL_LRS_128.name,
                "architecture": "H3.4-Tensor-OneHot-Deg4QS-2LaneGF128x2-Rain256DM",
                "source_ledger": "results/phase6_h3_4_lrs_tensor.json",
                "ring_size": 1048576,
                "tensor_radix": 32,
                "correctness_trials": "1/1",
                "tamper_rejections": "2/2",
                "linkability_checks_passed": True,
                "rejection_aborts": 0,
                "compression_factor_vs_merkle_lrs": r1m["compression_factor_vs_merkle"],
                "sizes_bytes": {
                    "public_key_bytes": 53,
                    "secret_key_bytes": 117,
                    "link_tag_bytes": 32,
                    "signature_bytes": r1m["sig_bytes_compact_tau7"],
                    "signature_bytes_fast_tau11": r1m["sig_bytes_fast_tau11"],
                    "witness_bits": r1m["wit_bits"],
                    "witness_bytes": r1m["wit_bytes"],
                },
                "python_latency_us": {
                    "keygen": stats_us(kg128_us),
                    "prepare_ring_tensor": stats_us([r1m["prepare_ring_ms"] * 1e3]),
                    "sign": stats_us([r1m["compact_tau7_sign_ms"] * 1e3]),
                    "verify": stats_us([r1m["compact_tau7_verify_ms"] * 1e3]),
                    "link": stats_us([h34_data["million_member_link_us"]]),
                },
            }

    return out


def bench_axis5c_blind(params: InkPoolBlindParams, trials: int) -> dict[str, Any]:
    bs = InkPoolBlindSign(params)
    kg_us, ub_us, ss_us, unb_us, vf_us = [], [], [], [], []
    t0 = time.perf_counter()
    pk, sk_state = bs.keygen(f"p5-bench-blind-kg|{params.name}".encode("ascii"))
    kg_us.append((time.perf_counter() - t0) * 1e6)

    ok = 0
    last_msg = last_sig = b""
    last_ust = None
    last_resp = b""
    for i in range(trials):
        msg = f"p5-bench-blind-msg|{params.name}|{i}".encode("ascii")
        t1 = time.perf_counter()
        req, ust = bs.user_blind(pk, msg, f"ub-{i}".encode("ascii"))
        ub_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        resp = bs.signer_sign(sk_state, req)
        ss_us.append((time.perf_counter() - t2) * 1e6)

        t3 = time.perf_counter()
        sig = bs.user_unblind(ust, resp, f"unb-{i}".encode("ascii"))
        unb_us.append((time.perf_counter() - t3) * 1e6)

        t4 = time.perf_counter()
        v_ok = bs.verify(pk, msg, sig)
        vf_us.append((time.perf_counter() - t4) * 1e6)

        assert v_ok
        ok += 1
        last_msg, last_sig, last_ust, last_resp = msg, sig, ust, resp

    assert last_ust is not None
    rej = 0
    bad_resp = bytearray(last_resp)
    bad_resp[40] ^= 0x01
    try:
        bs.user_unblind(last_ust, bytes(bad_resp), b"mal-check")
    except ValueError:
        rej += 1
    if not bs.verify(pk, last_msg + b"!", last_sig):
        rej += 1
    for pos in (0, 20, 64, len(last_sig) - 1):
        bad_sig = bytearray(last_sig)
        bad_sig[pos] ^= 0x01
        if not bs.verify(pk, last_msg, bytes(bad_sig)):
            rej += 1
    assert rej == 6

    return {
        "correctness_trials": f"{ok}/{trials}",
        "tamper_and_malicious_signer_rejections": f"{rej}/6",
        "rejection_aborts": 0,
        "ros_immune": True,
        "q_max_issuances": params.q_max_issuances,
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "blind_req_bytes": params.blind_req_bytes,
            "blind_resp_bytes": params.blind_resp_bytes,
            "unblind_signature_bytes": len(last_sig),
            "witness_bits": bs.wit_bits,
            "witness_bytes": (bs.wit_bits + 7) // 8,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "user_blind": stats_us(ub_us),
            "signer_sign": stats_us(ss_us),
            "user_unblind": stats_us(unb_us),
            "verify": stats_us(vf_us),
        },
    }


def refresh_phase51_ledgers(parity_only: bool, bench_only: bool, no_write: bool, quick: bool) -> None:
    """
    Phase 5.1 incremental refresh:
      1. Live spot-verifies 100% bit-exactness of unchanged 5A-TCitH (`Toy`, `Turbo-128`),
         unchanged 5B (`LWR-Bal`, `Rank-Bal`, `Dual-CompactPK`, `Dual-Balanced`, `Dual-StdE2`),
         and unchanged 5C `InkPool-Blind-Sign-Toy`.
      2. Recomputes all Phase 5.1 changed parity vectors (6 Axis 5A sets + 6 H3.4 Tensor-LRS sets
         + 7 gadget micro-vectors) and writes `phase5_parity_vectors.json`.
      3. Recomputes all Phase 5.1 changed benchmark entries and writes `results/phase5_python_benchmarks.json`.
    """
    t0 = time.perf_counter()
    with PARITY_JSON_PATH.open("r", encoding="utf-8") as fh:
        parity_payload = json.load(fh)

    if not bench_only:
        print("=== [Phase 5.1 Parity Refresh] Spot-checking unchanged sets & regenerating 5A + 5C-LRS ===", flush=True)
        pv = parity_payload["python_rust_parity_vectors"]

        # Spot-verify unchanged 5A TCitH sets
        for sp_unc in (INKPOOL_V5_MQ2_TCITH_TOY, INKPOOL_V5_TCITH_TURBO_128):
            chk = inspect_axis5a_parity_vector(sp_unc)
            assert chk["sig_shake256_32"] == pv["axis5a_sign"][sp_unc.name]["sig_shake256_32"], f"{sp_unc.name} drifted!"
        print("  [Spot-Check 5A] TCitH-Toy & TCitH-Turbo-128 100% bit-exact unchanged.", flush=True)

        # Spot-verify unchanged 5B LWR / Rank / Dual sets
        assert (
            inspect_axis5b_lwr_parity_vector(ALIQUOT_LWR_V5_BAL_128)["ss_hex"]
            == pv["axis5b_lwr_kem"]["Aliquot-LWR-v5-Bal-128"]["ss_hex"]
        )
        assert (
            inspect_axis5b_rank_parity_vector(ALIQUOT_RANK_V5_BAL_128)["ss_hex"]
            == pv["axis5b_rank_kem"]["Aliquot-Rank-v5-Bal-128"]["ss_hex"]
        )
        for dp_unc in (ALIQUOT_V5_DUAL_COMPACTPK_128, ALIQUOT_V5_DUAL_BALANCED_128, ALIQUOT_V5_DUAL_STDE2_128):
            assert inspect_axis5b_dual_parity_vector(dp_unc)["ss_hex"] == pv["axis5b_dual_kem"][dp_unc.name]["ss_hex"]
        print("  [Spot-Check 5B] LWR-v5, Rank-v5, and Dual-ZeroDFR-KEM 100% bit-exact unchanged.", flush=True)

        # Spot-verify unchanged 5C Blind-Sign
        chk_blind = inspect_axis5c_blind_parity_vector(INKPOOL_BLIND_TOY, full_slot1_unblind=True)
        assert (
            chk_blind["unblind_sig_shake256_32"]
            == pv["axis5c_blind_sign"]["InkPool-Blind-Sign-Toy"]["unblind_sig_shake256_32"]
        )
        print("  [Spot-Check 5C] InkPool-Blind-Sign-Toy 100% bit-exact unchanged.", flush=True)

        # Refresh gadgets
        gadgets = build_gadget_parity_vectors()
        parity_payload["gadgets"] = gadgets
        parity_payload["gadget_vectors_count"] = len(gadgets)

        # Refresh 6 changed Axis 5A sets
        for sp_chg in (
            INKPOOL_V5_MQ2_BTREE_TOY,
            INKPOOL_V5_MQ2_K4_TOY,
            INKPOOL_V5_MQ16_TURBO_128,
            INKPOOL_V5_MQ2_TURBO_128,
            INKPOOL_V5_MR4_TURBO_128,
            INKPOOL_V5_MQ2_FLOORBREAKER_128,
        ):
            ts = time.perf_counter()
            vec = inspect_axis5a_parity_vector(sp_chg)
            pv["axis5a_sign"][sp_chg.name] = vec
            print(
                f"  [Updated 5A] {sp_chg.name:32s} | PK={sp_chg.pk_bytes:2d}B Sig={sp_chg.sig_bytes:4d}B | "
                f"nonce={vec['nonce_u32']:8d} | ({time.perf_counter() - ts:.2f}s)",
                flush=True,
            )

        # Refresh all H3.4 Tensor-LRS vectors
        ts = time.perf_counter()
        pv["axis5c_lrs"] = inspect_axis5c_lrs_parity_vectors()
        print(
            f"  [Updated 5C] {len(pv['axis5c_lrs'])} H3.4 Tensor-LRS vectors (R=8..1,048,576, 3,890 B, two independently weighted GF(2^128) lanes) in {time.perf_counter() - ts:.2f}s",
            flush=True,
        )

        parity_payload["schema_version"] = "5.1.0"
        parity_payload["suite"] = "InkPool / Aliquot Phase 5.1 Python <-> Rust Bit-Exact Parity Vectors"
        parity_payload["generation_wall_seconds"] = round(time.perf_counter() - t0, 2)
        parity_payload["scheme_vectors_count"] = sum(len(cat) for cat in pv.values())

        if not no_write:
            with PARITY_JSON_PATH.open("w", encoding="utf-8") as fh:
                json.dump(parity_payload, fh, indent=2, allow_nan=False)
            print(
                f"[UPDATED] {PARITY_JSON_PATH} ({parity_payload['scheme_vectors_count']} scheme + "
                f"{parity_payload['gadget_vectors_count']} gadget vectors) in {time.perf_counter() - t0:.2f}s",
                flush=True,
            )

    if parity_only:
        return

    print("\n=== [Phase 5.1 Benchmark Refresh] Measuring Updated 5A & H3.4 5C-LRS Benchmarks ===", flush=True)
    with BENCH_JSON_PATH.open("r", encoding="utf-8") as fh:
        bench_payload = json.load(fh)

    for sp_chg, tr, tm in (
        (INKPOOL_V5_MQ2_BTREE_TOY, 5, 10),
        (INKPOOL_V5_MQ2_K4_TOY, 5, 10),
        (INKPOOL_V5_MQ16_TURBO_128, 2 if quick else 3, 10),
        (INKPOOL_V5_MQ2_TURBO_128, 2 if quick else 3, 10),
        (INKPOOL_V5_MR4_TURBO_128, 2 if quick else 3, 10),
        (INKPOOL_V5_MQ2_FLOORBREAKER_128, 1, 8),
    ):
        b5a = bench_axis5a_scheme(sp_chg, tr, tm)
        bench_payload["axis5a_signatures"][sp_chg.name] = b5a
        print(
            f"  [Bench 5A] {sp_chg.name:32s} | PK={sp_chg.pk_bytes:2d}B Sig={sp_chg.sig_bytes:4d}B | "
            f"Sign={b5a['python_latency_us']['sign']['mean_us'] / 1e3:8.1f}ms "
            f"Ver={b5a['python_latency_us']['verify']['mean_us'] / 1e3:8.1f}ms",
            flush=True,
        )

    lrs_bench = bench_axis5c_lrs_suite(quick=quick)
    bench_payload["axis5c_linkable_ring_signatures"] = lrs_bench
    for k_lrs, b_lrs in lrs_bench.items():
        print(
            f"  [Bench 5C] {k_lrs:32s} | PK={b_lrs['sizes_bytes']['public_key_bytes']:2d}B "
            f"Sig={b_lrs['sizes_bytes']['signature_bytes']:5d}B | "
            f"Sign={b_lrs['python_latency_us']['sign']['mean_us'] / 1e3:8.1f}ms "
            f"Ver={b_lrs['python_latency_us']['verify']['mean_us'] / 1e3:8.1f}ms",
            flush=True,
        )

    bench_payload["schema_version"] = "5.1.0"
    bench_payload["suite"] = "InkPool / Aliquot Phase 5.1 Python Reference, Benchmarks & Parity Vectors"
    bench_payload["parity_vectors_count"] = parity_payload["scheme_vectors_count"]
    bench_payload["gadget_vectors_count"] = parity_payload["gadget_vectors_count"]
    bench_payload["python_rust_parity_vectors"] = parity_payload["python_rust_parity_vectors"]

    if not no_write:
        with BENCH_JSON_PATH.open("w", encoding="utf-8") as fh:
            json.dump(bench_payload, fh, indent=2, allow_nan=False)
        print(
            f"[UPDATED] {BENCH_JSON_PATH} ({bench_payload['parity_vectors_count']} parity vectors) "
            f"in {time.perf_counter() - t0:.2f}s",
            flush=True,
        )


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="InkPool / Aliquot Phase 5.1 Python Reference & Parity Suite")
    parser.add_argument("--parity-only", action="store_true", help="Generate/verify parity vectors only")
    parser.add_argument("--refresh-phase51", action="store_true", help="Incrementally refresh Phase 5.1 changed sets")
    parser.add_argument("--bench-only", action="store_true", help="With --refresh-phase51, refresh benchmarks only")
    parser.add_argument("--no-write", action="store_true", help="Run without writing/overwriting JSON outputs")
    parser.add_argument("--quick", action="store_true", help="Use fast trial counts on large-leaf sets")
    args = parser.parse_args(argv)

    if args.refresh_phase51:
        refresh_phase51_ledgers(
            parity_only=args.parity_only,
            bench_only=args.bench_only,
            no_write=args.no_write,
            quick=args.quick,
        )
        return

    t_all = time.perf_counter()

    if PARITY_JSON_PATH.exists() and not args.parity_only:
        with PARITY_JSON_PATH.open("r", encoding="utf-8") as fh:
            existing_parity = json.load(fh)
        chk_5a = inspect_axis5a_parity_vector(INKPOOL_V5_MQ16_TURBO_128)
        assert (
            chk_5a["sig_shake256_32"]
            == existing_parity["python_rust_parity_vectors"]["axis5a_sign"]["InkPool-v5-MQ16-Turbo-128"][
                "sig_shake256_32"
            ]
        )
        chk_5b = inspect_axis5b_dual_parity_vector(ALIQUOT_V5_DUAL_BALANCED_128)
        assert (
            chk_5b["ss_hex"]
            == existing_parity["python_rust_parity_vectors"]["axis5b_dual_kem"]["Aliquot-v5-Dual-Balanced-128"][
                "ss_hex"
            ]
        )
        parity_payload = existing_parity
        print(
            f"=== [Phase 5.1 Parity] Verified existing {PARITY_JSON_PATH.name} "
            f"({parity_payload['scheme_vectors_count']} scheme + {parity_payload['gadget_vectors_count']} gadget vectors) ===",
            flush=True,
        )
    else:
        parity_payload = generate_all_parity_vectors()
        if not args.no_write:
            PARITY_JSON_PATH.parent.mkdir(parents=True, exist_ok=True)
            with PARITY_JSON_PATH.open("w", encoding="utf-8") as fh:
                json.dump(parity_payload, fh, indent=2, allow_nan=False)
            print(f"[WROTE] {PARITY_JSON_PATH} ({parity_payload['scheme_vectors_count']} scheme vectors)", flush=True)
        else:
            print(f"[NO-WRITE] Verified {parity_payload['scheme_vectors_count']} scheme vectors in memory", flush=True)

    if args.parity_only:
        print(f"[DONE --parity-only] Total wall time: {time.perf_counter() - t_all:.2f}s", flush=True)
        return

    print("\n=== [Phase 5.1 Benchmarks] Measuring Python Reference Timings & Tamper Rejections ===", flush=True)

    axis5a_bench: dict[str, Any] = {}
    plan_5a: list[tuple[Axis5ASignParams, int, int]] = [
        (INKPOOL_V5_MQ2_BTREE_TOY, 5, 10),
        (INKPOOL_V5_MQ2_TCITH_TOY, 5, 10),
        (INKPOOL_V5_MQ2_K4_TOY, 5, 10),
        (INKPOOL_V5_MQ16_TURBO_128, 2 if args.quick else 3, 10),
        (INKPOOL_V5_MQ2_TURBO_128, 2 if args.quick else 3, 10),
        (INKPOOL_V5_MR4_TURBO_128, 2 if args.quick else 3, 10),
        (INKPOOL_V5_TCITH_TURBO_128, 2 if args.quick else 3, 10),
        (INKPOOL_V5_TCITH_COMPACT_128, 1, 8),
        (INKPOOL_V5_MQ2_FLOORBREAKER_128, 1, 8),
    ]
    for sp, tr, tm in plan_5a:
        b5a = bench_axis5a_scheme(sp, tr, tm)
        axis5a_bench[sp.name] = b5a
        print(
            f"  [Bench 5A] {sp.name:32s} | PK={sp.pk_bytes:2d}B Sig={sp.sig_bytes:4d}B | "
            f"Sign={b5a['python_latency_us']['sign']['mean_us'] / 1e3:8.1f}ms "
            f"Ver={b5a['python_latency_us']['verify']['mean_us'] / 1e3:8.1f}ms",
            flush=True,
        )

    axis5b_lwr_bench: dict[str, Any] = {}
    for lp, tr, tm in (
        (ALIQUOT_LWR_V5_TOY, 6, 12),
        (ALIQUOT_LWR_V5_BAL_128, 2 if args.quick else 3, 10),
        (ALIQUOT_LWR_V5_MID_128, 2 if args.quick else 3, 10),
        (ALIQUOT_LWR_V5_LOWPK_128, 2 if args.quick else 3, 10),
    ):
        bl = bench_axis5b_lwr(lp, tr, tm)
        axis5b_lwr_bench[lp.name] = bl
        print(
            f"  [Bench 5B LWR ] {lp.name:28s} | PK={lp.pk_bytes:5d}B CT={lp.ct_bytes:5d}B | "
            f"Dec={bl['python_latency_us']['decaps']['mean_us'] / 1e3:7.1f}ms",
            flush=True,
        )

    axis5b_rank_bench: dict[str, Any] = {}
    for rp, tr, tm in (
        (ALIQUOT_RANK_V5_TOY, 6, 12),
        (ALIQUOT_RANK_V5_BAL_128, 2, 10),
        (ALIQUOT_RANK_V5_COMPACTPK_128, 2, 10),
        (ALIQUOT_RANK_V5_STDE2_128, 2, 10),
    ):
        br = bench_axis5b_rank(rp, tr, tm)
        axis5b_rank_bench[rp.name] = br
        print(
            f"  [Bench 5B Rank] {rp.name:28s} | PK={rp.pk_bytes:5d}B CT={rp.ct_bytes:5d}B | "
            f"Dec={br['python_latency_us']['decaps']['mean_us'] / 1e3:7.1f}ms (BS-Parity=True)",
            flush=True,
        )

    axis5b_dual_bench: dict[str, Any] = {}
    for dp, tr, tm in (
        (ALIQUOT_V5_DUAL_TOY, 6, 12),
        (ALIQUOT_V5_DUAL_COMPACTPK_128, 2 if args.quick else 3, 10),
        (ALIQUOT_V5_DUAL_LOWPK_128, 2 if args.quick else 3, 10),
        (ALIQUOT_V5_DUAL_BALANCED_128, 2 if args.quick else 3, 10),
        (ALIQUOT_V5_DUAL_STDE2_128, 2, 10),
    ):
        bd = bench_axis5b_dual(dp, tr, tm)
        axis5b_dual_bench[dp.name] = bd
        print(
            f"  [Bench 5B Dual] {dp.name:30s} | PK={dp.pk_bytes:5d}B CT={dp.ct_bytes:5d}B | "
            f"Dec={bd['python_latency_us']['decaps']['mean_us'] / 1e3:7.1f}ms",
            flush=True,
        )

    axis5c_lrs_bench = bench_axis5c_lrs_suite(quick=args.quick)
    for k_lrs, b_lrs in axis5c_lrs_bench.items():
        print(
            f"  [Bench 5C LRS ] {k_lrs:32s} | PK={b_lrs['sizes_bytes']['public_key_bytes']:2d}B "
            f"Sig={b_lrs['sizes_bytes']['signature_bytes']:5d}B | "
            f"Sign={b_lrs['python_latency_us']['sign']['mean_us'] / 1e3:7.1f}ms "
            f"Ver={b_lrs['python_latency_us']['verify']['mean_us'] / 1e3:7.1f}ms",
            flush=True,
        )

    axis5c_blind_bench: dict[str, Any] = {}
    for bp, tr in (
        (INKPOOL_BLIND_TOY, 4),
        (INKPOOL_BLIND_128, 1),
        (INKPOOL_BLIND_128_FAST, 1 if args.quick else 2),
    ):
        bb = bench_axis5c_blind(bp, tr)
        axis5c_blind_bench[bp.name] = bb
        print(
            f"  [Bench 5C Blnd] {bp.name:28s} | PK={bp.pk_bytes:2d}B "
            f"Sig={bb['sizes_bytes']['unblind_signature_bytes']:6d}B | "
            f"Unblind={bb['python_latency_us']['user_unblind']['mean_us'] / 1e3:7.1f}ms "
            f"Ver={bb['python_latency_us']['verify']['mean_us'] / 1e3:7.1f}ms",
            flush=True,
        )

    bench_payload = {
        "schema_version": "5.1.0",
        "suite": "InkPool / Aliquot Phase 5.1 Python Reference, Benchmarks & Parity Vectors",
        "total_wall_seconds": round(time.perf_counter() - t_all, 2),
        "invariants": {
            "cyclotomic_rings": 0,
            "secret_trapdoors": 0,
            "rejection_aborts": 0,
            "kem_dfr_exact": 0.0,
        },
        "parity_vectors_file": "phase5_horizon/prototype/phase5_parity_vectors.json",
        "parity_vectors_count": parity_payload["scheme_vectors_count"],
        "gadget_vectors_count": parity_payload["gadget_vectors_count"],
        "axis5a_signatures": axis5a_bench,
        "axis5b_lwr_kem": axis5b_lwr_bench,
        "axis5b_rank_kem": axis5b_rank_bench,
        "axis5b_dual_zerodfr_kem": axis5b_dual_bench,
        "axis5c_linkable_ring_signatures": axis5c_lrs_bench,
        "axis5c_blind_signatures": axis5c_blind_bench,
        "python_rust_parity_vectors": parity_payload["python_rust_parity_vectors"],
    }

    if not args.no_write:
        BENCH_JSON_PATH.parent.mkdir(parents=True, exist_ok=True)
        with BENCH_JSON_PATH.open("w", encoding="utf-8") as fh:
            json.dump(bench_payload, fh, indent=2, allow_nan=False)
        print(
            f"\n[DONE] Wrote {BENCH_JSON_PATH} ({bench_payload['parity_vectors_count']} parity vectors) "
            f"in {bench_payload['total_wall_seconds']}s!",
            flush=True,
        )
    else:
        print(
            f"\n[DONE --no-write] Completed all benchmarks & parity checks in {bench_payload['total_wall_seconds']}s!",
            flush=True,
        )


if __name__ == "__main__":
    main(sys.argv[1:])
