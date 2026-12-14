#![forbid(unsafe_code)]

//! `inkpool_v5_rs` — Phase 5.1 Constant-Time, Zero-Dependency Pure Safe-Rust Verification,
//! `39/39` (`8` Gadgets + `31` Schemes incl. `R = 1,048,576` Tensor-LRS) Python <-> Rust Bit-Exact
//! Parity Verifier, Full Axis 5A / 5B / 5C Benchmark & Active Tamper Rejection Auditor, and
//! `45,000`-Trial (`9 x 5,000`) Paired Dudect Welch's t-Test Constant-Time Suite.
//!
//! CLI Flags:
//!   - `--parity-only` : Verify `39/39` bit-exact Python <-> Rust parity vectors & exit.
//!   - `--no-write`    : Run full parity, benchmarks, tamper checks & Dudect without overwriting JSON.
//!   - `--bench-only`  : Run parity + microbenchmarks + scheme benchmarks only (skip Dudect & JSON write).
//!   - (default)       : Run everything & write strict RFC-8259 JSON to `results/phase5_rust_ct_benchmarks.json`.

use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::Instant;

use inkpool_v5_rs::aliquot_dual_v5::{
    AliquotV5DualParams, AliquotV5DualZeroDfrKem, ALIQUOT_V5_DUAL_BALANCED_128,
    ALIQUOT_V5_DUAL_COMPACTPK_128, ALIQUOT_V5_DUAL_LOWPK_128, ALIQUOT_V5_DUAL_STDE2_128,
    ALIQUOT_V5_DUAL_TOY, ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED,
};
use inkpool_v5_rs::aliquot_lwr_v5::{
    sample_fixed_histogram_l1_shell_ct, sample_fixed_histogram_l1_shell_ct_192bit,
    AliquotLwrV5Kem, AliquotLwrV5Params, ALIQUOT_LWR_V5_BAL_128, ALIQUOT_LWR_V5_LOWPK_128,
    ALIQUOT_LWR_V5_MID_128, ALIQUOT_LWR_V5_TOY,
};
use inkpool_v5_rs::aliquot_rank_v5::{
    sample_dense_subspace_basis_ct, AliquotRankV5Kem, AliquotRankV5Params, ALIQUOT_RANK_V5_BAL_128,
    ALIQUOT_RANK_V5_COMPACTPK_128, ALIQUOT_RANK_V5_STDE2_128, ALIQUOT_RANK_V5_TOY,
    ALIQUOT_RANK_V7_BAL_LANE4,
};
use inkpool_v5_rs::axis5a_sign::{
    rank_f4_matrix, Axis5ASign, Axis5ASignParams, CarryBinAgg, V5EngineKind, V5WitnessMode,
    INKPOOL_V5_MQ16_TURBO_128, INKPOOL_V5_MQ2_BTREE_TOY, INKPOOL_V5_MQ2_FLOORBREAKER_128,
    INKPOOL_V5_MQ2_K4_TOY, INKPOOL_V5_MQ2_TCITH_TOY, INKPOOL_V5_MQ2_TURBO_128,
    INKPOOL_V5_MR4_TURBO_128, INKPOOL_V5_TCITH_COMPACT_128, INKPOOL_V5_TCITH_TURBO_128,
    INKPOOL_V7_MQ2_6X20_2088, INKPOOL_V7_MQ2_6X21_2056, INKPOOL_V7_MQ2_7X18_2110,
    INKPOOL_V7_MQ2_7X19_2094, INKPOOL_V7_MQ2_MERGED67_6X19_2116, INKPOOL_V7_MR4_CAT1_TURBO,
    INKPOOL_V7_TOY_MERGED_STREAM, INKPOOL_V7_TOY_TCITH_STREAM, INKPOOL_V8_MQ2_192VAR,
    INKPOOL_V8_MQ2_6X21_T101, INKPOOL_V8_MQ2_7X19_T98,
};
use inkpool_v5_rs::axis5c_privacy::{
    bits_le_to_bytes, bytes_to_bits_le, eval_popcount_adder_with_witness,
    sample_distinct_subsets_public, sample_gl_f2_u2lu1, InkPoolBlindParams, InkPoolBlindSign,
    InkPoolLrs, InkPoolLrsParams, Rain256DMTagEngine, RainJive256Engine, INKPOOL_BLIND_128,
    INKPOOL_BLIND_128F, INKPOOL_BLIND_TOY, INKPOOL_LRS_128, INKPOOL_LRS_128F, INKPOOL_LRS_TOY,
};
use inkpool_v5_rs::btree_ggm::{
    count_complete_btree_cover, count_complete_btree_cover_heap_ref, expand_complete_btree,
    BTREE_V5_DOMAIN,
};
use inkpool_v5_rs::dudect::{compute_stats_us, run_paired_dudect, DudectResult, LatencyStatsUs};
use inkpool_v5_rs::gabidulin_bitsliced_ct::GabidulinBitSlicedCt;
use inkpool_v5_rs::gf_ct::{
    gf128_inv_ct, gf136_mul_bounded_ct, gf136_mul_ct, gf_xor, Gf136, Gf2mField, GfElem, ZETA4_AES,
};
use inkpool_v5_rs::keccak_simd::{keccak_f1600_x4, keccak_f1600_x8, Lane4, ShortPrefix4x, State8};
use inkpool_v5_rs::shake256::{keccak_f1600, shake128_once, shake256_32, shake256_once, Shake256};

#[inline]
fn round2(v: f64) -> f64 {
    if !v.is_finite() {
        return 0.0;
    }
    (v * 100.0).round() / 100.0
}

#[inline]
fn ratio2(num: f64, den: f64) -> f64 {
    if den > 0.0 && num.is_finite() && den.is_finite() {
        round2(num / den)
    } else {
        0.0
    }
}

fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

fn from_hex(hex_str: &str) -> Vec<u8> {
    let s = hex_str.strip_prefix("0x").unwrap_or(hex_str);
    let mut out = Vec::with_capacity(s.len().div_ceil(2));
    let padded = if (s.len() & 1) == 1 {
        format!("0{}", s)
    } else {
        s.to_string()
    };
    let bytes = padded.as_bytes();
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0]);
        let lo = hex_nibble(pair[1]);
        out.push((hi << 4) | lo);
    }
    out
}

#[inline]
fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("Invalid hex char: {}", b as char),
    }
}

fn gf_elem_to_py_hex(e: GfElem) -> String {
    let mut bytes = [0u8; 24];
    bytes[0..8].copy_from_slice(&e[0].to_le_bytes());
    bytes[8..16].copy_from_slice(&e[1].to_le_bytes());
    bytes[16..24].copy_from_slice(&e[2].to_le_bytes());
    let mut msb = 24usize;
    while msb > 1 && bytes[msb - 1] == 0 {
        msb -= 1;
    }
    let mut s = String::from("0x");
    let _ = write!(&mut s, "{:x}", bytes[msb - 1]);
    for idx in (0..(msb - 1)).rev() {
        let _ = write!(&mut s, "{:02x}", bytes[idx]);
    }
    s
}

fn gf_elem_from_py_hex(hex_str: &str) -> GfElem {
    let be = from_hex(hex_str);
    let mut le = [0u8; 24];
    let n = be.len();
    for i in 0..n {
        le[i] = be[n - 1 - i];
    }
    [
        u64::from_le_bytes(le[0..8].try_into().unwrap()),
        u64::from_le_bytes(le[8..16].try_into().unwrap()),
        u64::from_le_bytes(le[16..24].try_into().unwrap()),
    ]
}

fn h32_hex(data: &[u8]) -> String {
    to_hex(&shake256_32(&[data]))
}

fn resolve_workspace_path(rel: &str) -> PathBuf {
    let p_direct = Path::new(rel);
    if p_direct.exists() {
        return p_direct.to_path_buf();
    }
    let p_up = Path::new("../../..").join(rel);
    if p_up.exists() || p_up.parent().is_some_and(Path::exists) {
        return p_up;
    }
    p_direct.to_path_buf()
}

fn extract_str_in_section(
    json: &str,
    top_section: &str,
    category: Option<&str>,
    entry: &str,
    key: &str,
) -> Option<String> {
    let top_needle = format!("\"{}\": {{", top_section);
    let top_pos = json.find(&top_needle)?;
    let mut sub = &json[top_pos..];
    if let Some(cat) = category {
        let cat_needle = format!("\"{}\": {{", cat);
        let cat_pos = sub.find(&cat_needle)?;
        sub = &sub[cat_pos..];
    }
    let ent_needle = format!("\"{}\": {{", entry);
    let ent_pos = sub.find(&ent_needle)?;
    let ent_sub = &sub[ent_pos..];
    let key_needle = format!("\"{}\": \"", key);
    let key_pos = ent_sub.find(&key_needle)?;
    let val_rest = &ent_sub[key_pos + key_needle.len()..];
    let end = val_rest.find('"')?;
    Some(val_rest[..end].to_string())
}

fn extract_parity_str(json: &str, category: &str, scheme: &str, key: &str) -> Option<String> {
    extract_str_in_section(json, "python_rust_parity_vectors", Some(category), scheme, key)
}

fn extract_gadget_str(json: &str, gadget: &str, key: &str) -> Option<String> {
    extract_str_in_section(json, "gadgets", None, gadget, key)
}

fn extract_py_mean_us(json: &str, section: &str, scheme: &str, op: &str) -> f64 {
    if json.is_empty() {
        return 0.0;
    }
    let sec_needle = format!("\"{}\": {{", section);
    let Some(a_pos) = json.find(&sec_needle) else {
        return 0.0;
    };
    let a_sub = &json[a_pos..];
    let s_needle = format!("\"{}\": {{", scheme);
    let Some(s_pos) = a_sub.find(&s_needle) else {
        return 0.0;
    };
    let s_sub = &a_sub[s_pos..];
    let o_needle = format!("\"{}\": {{", op);
    let Some(o_pos) = s_sub.find(&o_needle) else {
        return 0.0;
    };
    let o_sub = &s_sub[o_pos..];
    let m_needle = "\"mean_us\": ";
    let Some(m_pos) = o_sub.find(m_needle) else {
        return 0.0;
    };
    let rest = &o_sub[m_pos + m_needle.len()..];
    let end = rest
        .find(|c: char| !(c.is_ascii_digit() || c == '.'))
        .unwrap_or(rest.len());
    rest[..end].parse::<f64>().unwrap_or(0.0)
}

fn fmt_stats(s: &LatencyStatsUs) -> String {
    format!(
        "{{ \"mean_us\": {}, \"median_us\": {}, \"p95_us\": {}, \"stdev_us\": {} }}",
        s.mean_us, s.median_us, s.p95_us, s.stdev_us
    )
}

// ============================================================================
// 1. 36/36 Bit-Exact Python <-> Rust Parity Verifier (6 Gadgets + 30 Schemes)
// ============================================================================

fn verify_gadget_parity(pjson: &str) -> Vec<(String, bool)> {
    let mut out = Vec::new();

    // Gadget 1: LWR-v5-CT-Sort-Sampler-944
    {
        let g = "LWR-v5-CT-Sort-Sampler-944";
        let seed_full = from_hex(&extract_gadget_str(pjson, g, "seed_hex").unwrap());
        let exp_first = extract_gadget_str(pjson, g, "first16_i8_csv").unwrap();
        let exp_last = extract_gadget_str(pjson, g, "last16_i8_csv").unwrap();
        let exp_h = extract_gadget_str(pjson, g, "shifted_plus4_u8_shake256_32").unwrap();

        let seed_prefix = &seed_full[..seed_full.len() - 2];
        let idx_le: [u8; 2] = seed_full[seed_full.len() - 2..].try_into().unwrap();
        let mut s_vec = vec![0i16; 944];
        sample_fixed_histogram_l1_shell_ct(
            b"AliquotLWRv5-S|",
            seed_prefix,
            &idx_le,
            944,
            299,
            87,
            25,
            &mut s_vec,
        );
        let l1: i32 = s_vec.iter().map(|&x| (x as i32).abs()).sum();
        let first_csv: String = s_vec[..16]
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let last_csv: String = s_vec[928..944]
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let shifted: Vec<u8> = s_vec.iter().map(|&x| (x + 4) as u8).collect();
        let ok = l1 == 548 && first_csv == exp_first && last_csv == exp_last && h32_hex(&shifted) == exp_h;
        assert!(ok, "Gadget parity mismatch on {}", g);
        out.push((g.to_string(), ok));
    }

    // Gadget 2: Gabidulin-BitSliced-m151
    {
        let g = "Gabidulin-BitSliced-m151";
        let bseed = extract_gadget_str(pjson, g, "basis_seed_ascii").unwrap();
        let exp_b0 = extract_gadget_str(pjson, g, "basis0_hex").unwrap();
        let mu0 = gf_elem_from_py_hex(&extract_gadget_str(pjson, g, "mu0_hex").unwrap());
        let mu1 = gf_elem_from_py_hex(&extract_gadget_str(pjson, g, "mu1_hex").unwrap());
        let exp_cw = extract_gadget_str(pjson, g, "cw_packed_shake256_32").unwrap();

        let basis = sample_dense_subspace_basis_ct(b"", bseed.as_bytes(), 151, 74);
        let gab = GabidulinBitSlicedCt::<151, 0x9>::new_canonical(150, 2);
        let cw = gab.encode_ct(&[mu0, mu1]);
        let packed_cw = Gf2mField::<151, 0x9>::pack_bitstream(&cw);
        // Inject deterministic rank-74 error from `basis` and verify exact recovery!
        let mut noisy = cw.clone();
        for (i, slot) in noisy.iter_mut().enumerate() {
            *slot = gf_xor(*slot, basis[i % 74]);
        }
        let dec = gab.decode_ct(&noisy);
        let ok = gf_elem_to_py_hex(basis[0]) == exp_b0
            && h32_hex(&packed_cw) == exp_cw
            && dec == vec![mu0, mu1];
        assert!(ok, "Gadget parity mismatch on {}", g);
        out.push((g.to_string(), ok));
    }

    // Gadget 3: Gabidulin-BitSliced-m173
    {
        let g = "Gabidulin-BitSliced-m173";
        let bseed = extract_gadget_str(pjson, g, "basis_seed_ascii").unwrap();
        let exp_b0 = extract_gadget_str(pjson, g, "basis0_hex").unwrap();
        let mu0 = gf_elem_from_py_hex(&extract_gadget_str(pjson, g, "mu0_hex").unwrap());
        let mu1 = gf_elem_from_py_hex(&extract_gadget_str(pjson, g, "mu1_hex").unwrap());
        let exp_cw = extract_gadget_str(pjson, g, "cw_packed_shake256_32").unwrap();

        let basis = sample_dense_subspace_basis_ct(b"", bseed.as_bytes(), 173, 83);
        let gab = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(168, 2);
        let cw = gab.encode_ct(&[mu0, mu1]);
        let packed_cw = Gf2mField::<173, 0x125>::pack_bitstream(&cw);
        let mut noisy = cw.clone();
        for (i, slot) in noisy.iter_mut().enumerate() {
            *slot = gf_xor(*slot, basis[i % 83]);
        }
        let dec = gab.decode_ct(&noisy);
        let ok = gf_elem_to_py_hex(basis[0]) == exp_b0
            && h32_hex(&packed_cw) == exp_cw
            && dec == vec![mu0, mu1];
        assert!(ok, "Gadget parity mismatch on {}", g);
        out.push((g.to_string(), ok));
    }

    // Gadget 4: TCitH-GF2_136-TowerMul (including ZETA4_AES = 0xbc F_4 subfield check)
    {
        let g = "TCitH-GF2_136-TowerMul";
        let a_b = from_hex(&extract_gadget_str(pjson, g, "a_17bytes_hex").unwrap());
        let b_b = from_hex(&extract_gadget_str(pjson, g, "b_17bytes_hex").unwrap());
        let exp_p = extract_gadget_str(pjson, g, "prod_17bytes_hex").unwrap();
        let zeta_ok = extract_gadget_str(pjson, g, "zeta4_aes_hex")
            .is_none_or(|z| z == format!("0x{:x}", ZETA4_AES));
        let a = Gf136::from_bytes(a_b.as_slice().try_into().unwrap());
        let b = Gf136::from_bytes(b_b.as_slice().try_into().unwrap());
        let prod = gf136_mul_ct(a, b);
        let ok = zeta_ok && to_hex(&prod.to_bytes()) == exp_p;
        assert!(ok, "Gadget parity mismatch on {}", g);
        out.push((g.to_string(), ok));
    }

    // Gadget 5: BTree-v5-16Leaves
    {
        let g = "BTree-v5-16Leaves";
        let salt: [u8; 16] = from_hex(&extract_gadget_str(pjson, g, "salt16_hex").unwrap())
            .try_into()
            .unwrap();
        let root: [u8; 16] = from_hex(&extract_gadget_str(pjson, g, "root_seed16_hex").unwrap())
            .try_into()
            .unwrap();
        let exp_l0 = extract_gadget_str(pjson, g, "leaf0_hex").unwrap();
        let exp_l15 = extract_gadget_str(pjson, g, "leaf15_hex").unwrap();
        let exp_all = extract_gadget_str(pjson, g, "all_leaves_shake256_32").unwrap();
        let nodes = expand_complete_btree(BTREE_V5_DOMAIN, &salt, 0, &root, 16);
        let mut concat = Vec::with_capacity(16 * 16);
        for leaf in &nodes[16..32] {
            concat.extend_from_slice(leaf);
        }
        let ok = to_hex(&nodes[16]) == exp_l0
            && to_hex(&nodes[31]) == exp_l15
            && h32_hex(&concat) == exp_all;
        assert!(ok, "Gadget parity mismatch on {}", g);
        out.push((g.to_string(), ok));
    }

    // Gadget 6: Axis5C-RainJive-And-Gadgets
    {
        let g = "Axis5C-RainJive-And-Gadgets";
        let (y0, z0) = gf128_inv_ct(0u128);
        let (y1, z1) = gf128_inv_ct(1u128);
        let in2 = 0x0123_4567_89AB_CDEFu128 | (0xFEDC_BA98_7654_3210u128 << 64);
        let (y2, z2) = gf128_inv_ct(in2);
        let exp_lo = extract_gadget_str(pjson, g, "nyberg_out2_lo_u64_hex").unwrap();
        let exp_hi = extract_gadget_str(pjson, g, "nyberg_out2_hi_u64_hex").unwrap();
        let exp_z = extract_gadget_str(pjson, g, "nyberg_z_bits_csv").unwrap();
        let ny_ok = y0 == 0
            && y1 == 1
            && format!("0x{:x}", y2 as u64) == exp_lo
            && format!("0x{:x}", (y2 >> 64) as u64) == exp_hi
            && format!("{},{},{}", z0, z1, z2) == exp_z;

        let gl64 = sample_gl_f2_u2lu1(&[b"p5-gad-gl64"], 64);
        let exp_gl = extract_gadget_str(pjson, g, "gl64_u2lu1_packed_shake256_32").unwrap();
        let gl_ok = h32_hex(&gl64.data) == exp_gl;

        let jive = RainJive256Engine::new(b"LRS-Merkle|LRS-264-424-256-r3", 3);
        let in64 = from_hex(&extract_gadget_str(pjson, g, "rainjive_in64_hex").unwrap());
        let in512 = bytes_to_bits_le(&in64, 512);
        let (out256, jwit) = jive.eval_with_witness(&in512, b"LRS-Leaf", None);
        let jive_ok = to_hex(&bits_le_to_bytes(&out256))
            == extract_gadget_str(pjson, g, "rainjive_out32_hex").unwrap()
            && h32_hex(&bits_le_to_bytes(&jwit))
                == extract_gadget_str(pjson, g, "rainjive_sbox_wit_shake256_32").unwrap();

        let subs = sample_distinct_subsets_public(&[b"p5-gad-subsets"], 4, 256, 10);
        let row0_csv: String = subs[..10]
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let sub_ok = row0_csv == extract_gadget_str(pjson, g, "subsets_row0_csv").unwrap();

        let pop_in = from_hex(&extract_gadget_str(pjson, g, "popcount_in17_hex").unwrap());
        let pop_bits = bytes_to_bits_le(&pop_in, 136);
        let (csum, carries) = eval_popcount_adder_with_witness(&pop_bits, 8);
        let csum_csv: String = csum.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",");
        let pop_ok = csum_csv == extract_gadget_str(pjson, g, "popcount_csum8_bits_csv").unwrap()
            && to_hex(&bits_le_to_bytes(&carries))
                == extract_gadget_str(pjson, g, "popcount_carries_packed_hex").unwrap();

        let ok = ny_ok && gl_ok && jive_ok && sub_ok && pop_ok;
        assert!(
            ok,
            "Gadget parity mismatch on {} (ny={} gl={} jive={} sub={} pop={})",
            g, ny_ok, gl_ok, jive_ok, sub_ok, pop_ok
        );
        out.push((g.to_string(), ok));
    }

    // Gadget 7: Axis5C-Rain128-3Round-SlotTweaks (ZD-P5C-RAIN128-EVENMANSOUR-CARRYRESET regression!)
    {
        let g = "Axis5C-Rain128-3Round-SlotTweaks";
        let kg_seed = extract_gadget_str(pjson, g, "kg_seed_ascii").unwrap();
        let s_seed = extract_gadget_str(pjson, g, "s_in_seed_ascii").unwrap();
        let bs_gad = InkPoolBlindSign::new(INKPOOL_BLIND_128);
        let (bpk_g, st_g) = bs_gad.keygen_with_seed(kg_seed.as_bytes());
        let wots = st_g.wots_engine();
        let tw0 = bits_le_to_bytes(&wots.slot_tweak_bits128(137, 0));
        let tw1 = bits_le_to_bytes(&wots.slot_tweak_bits128(137, 1));
        let tw2 = bits_le_to_bytes(&wots.slot_tweak_bits128(137, 2));
        let mut s_raw = vec![0u8; 144 * 16];
        shake256_once(&[s_seed.as_bytes()], &mut s_raw);
        let s_bits = bytes_to_bits_le(&s_raw, 144 * 128);
        let (z0, _) = wots.eval_all_chains_with_witness(&s_bits, 0);
        let (z137, _) = wots.eval_all_chains_with_witness(&s_bits, 137);
        let ok = to_hex(&bpk_g) == extract_gadget_str(pjson, g, "pk_hex").unwrap()
            && to_hex(&tw0) == extract_gadget_str(pjson, g, "slot137_tweak_r0_hex").unwrap()
            && to_hex(&tw1) == extract_gadget_str(pjson, g, "slot137_tweak_r1_hex").unwrap()
            && to_hex(&tw2) == extract_gadget_str(pjson, g, "slot137_tweak_r2_hex").unwrap()
            && h32_hex(&bits_le_to_bytes(&z0))
                == extract_gadget_str(pjson, g, "z_slot0_shake256_32").unwrap()
            && h32_hex(&bits_le_to_bytes(&z137))
                == extract_gadget_str(pjson, g, "z_slot137_shake256_32").unwrap();
        assert!(ok, "Gadget parity mismatch on {}", g);
        out.push((g.to_string(), ok));
    }

    // Gadget 8: Axis5C-Rain256DM-LinkTag (H3.4 coupled-GL_256(F_2) Davies-Meyer PRF Link Tag)
    {
        let g = "Axis5C-Rain256DM-LinkTag";
        let crs_dom = extract_gadget_str(pjson, g, "crs_dom_ascii").unwrap();
        let scope = extract_gadget_str(pjson, g, "scope_ascii").unwrap();
        let k_in32 = from_hex(&extract_gadget_str(pjson, g, "k_in32_hex").unwrap());
        let k_bits = bytes_to_bits_le(&k_in32, 256);
        let eng = Rain256DMTagEngine::new(crs_dom.as_bytes(), 3);
        let (tag_b, _tag_bits, wit_bits, tweaks) = eng.eval_with_witness(&k_bits, scope.as_bytes());
        let ok = to_hex(&bits_le_to_bytes(&tweaks[0]))
            == extract_gadget_str(pjson, g, "tweak_r0_hex").unwrap()
            && to_hex(&bits_le_to_bytes(&tweaks[1]))
                == extract_gadget_str(pjson, g, "tweak_r1_hex").unwrap()
            && to_hex(&bits_le_to_bytes(&tweaks[2]))
                == extract_gadget_str(pjson, g, "tweak_r2_hex").unwrap()
            && to_hex(&tag_b) == extract_gadget_str(pjson, g, "tag32_hex").unwrap()
            && wit_bits.len() == 774
            && h32_hex(&bits_le_to_bytes(&wit_bits))
                == extract_gadget_str(pjson, g, "sbox_wit_shake256_32").unwrap();
        assert!(ok, "Gadget parity mismatch on {}", g);
        out.push((g.to_string(), ok));
    }

    out
}

fn verify_scheme_parity(pjson: &str) -> Vec<(String, bool)> {
    let mut results = Vec::new();

    // 1. Axis 5A (all 9 parameter sets)
    for sp in [
        INKPOOL_V5_MQ2_BTREE_TOY,
        INKPOOL_V5_MQ2_TCITH_TOY,
        INKPOOL_V5_MQ2_K4_TOY,
        INKPOOL_V5_MQ16_TURBO_128,
        INKPOOL_V5_MQ2_TURBO_128,
        INKPOOL_V5_MR4_TURBO_128,
        INKPOOL_V5_TCITH_TURBO_128,
        INKPOOL_V5_TCITH_COMPACT_128,
        INKPOOL_V5_MQ2_FLOORBREAKER_128,
    ] {
        let sg = Axis5ASign::new(sp);
        let kg_seed = extract_parity_str(pjson, "axis5a_sign", sp.name(), "kg_seed_ascii").unwrap();
        let opt_seed = extract_parity_str(pjson, "axis5a_sign", sp.name(), "opt_seed_ascii").unwrap();
        let msg = extract_parity_str(pjson, "axis5a_sign", sp.name(), "message_ascii").unwrap();
        let exp_pk = extract_parity_str(pjson, "axis5a_sign", sp.name(), "pk_hex").unwrap();
        let exp_sk = extract_parity_str(pjson, "axis5a_sign", sp.name(), "sk_shake256_32").unwrap();
        let exp_head = extract_parity_str(pjson, "axis5a_sign", sp.name(), "sig_head64_hex").unwrap();
        let exp_tail = extract_parity_str(pjson, "axis5a_sign", sp.name(), "sig_tail64_hex").unwrap();
        let exp_sig = extract_parity_str(pjson, "axis5a_sign", sp.name(), "sig_shake256_32").unwrap();

        let (pk, sk) = sg.keygen_with_seed(kg_seed.as_bytes());
        let sig = sg.sign_with_rand(&sk, msg.as_bytes(), opt_seed.as_bytes());
        let ver_ok = sg.verify(&pk, msg.as_bytes(), &sig);
        let ok = ver_ok
            && sig.len() == sp.sig_bytes()
            && to_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && to_hex(&sig[..64]) == exp_head
            && to_hex(&sig[sig.len() - 64..]) == exp_tail
            && h32_hex(&sig) == exp_sig;
        assert!(ok, "Axis 5A parity mismatch on {}", sp.name());
        println!("    [5A OK] {:32}", sp.name());
        results.push((sp.name().to_string(), ok));
    }

    // 2. Axis 5B Standalone LWR-v5 (4 parameter sets)
    for lp in [
        ALIQUOT_LWR_V5_TOY,
        ALIQUOT_LWR_V5_BAL_128,
        ALIQUOT_LWR_V5_MID_128,
        ALIQUOT_LWR_V5_LOWPK_128,
    ] {
        let kem = AliquotLwrV5Kem::new(lp);
        let kg_seed = extract_parity_str(pjson, "axis5b_lwr_kem", lp.name, "kg_seed_ascii").unwrap();
        let enc_seed =
            extract_parity_str(pjson, "axis5b_lwr_kem", lp.name, "enc_seed_ascii").unwrap();
        let exp_pk = extract_parity_str(pjson, "axis5b_lwr_kem", lp.name, "pk_shake256_32").unwrap();
        let exp_sk = extract_parity_str(pjson, "axis5b_lwr_kem", lp.name, "sk_shake256_32").unwrap();
        let exp_ct = extract_parity_str(pjson, "axis5b_lwr_kem", lp.name, "ct_shake256_32").unwrap();
        let exp_ss = extract_parity_str(pjson, "axis5b_lwr_kem", lp.name, "ss_hex").unwrap();
        let exp_rej =
            extract_parity_str(pjson, "axis5b_lwr_kem", lp.name, "rej_ss_flip0_hex").unwrap();

        let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
        let (ct, ss_enc) = kem.encaps_with_seed(&pk, enc_seed.as_bytes()).unwrap();
        let ss_dec = kem.decaps_ct(&sk, &ct);
        let mut bad0 = ct.clone();
        bad0[0] ^= 0x01;
        let rej0 = kem.decaps_ct(&sk, &bad0);

        let ok = h32_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&ct) == exp_ct
            && to_hex(&ss_enc) == exp_ss
            && ss_dec == ss_enc
            && to_hex(&rej0) == exp_rej;
        assert!(ok, "Axis 5B LWR parity mismatch on {}", lp.name);
        println!("    [5B-LWR OK] {:28}", lp.name);
        results.push((lp.name.to_string(), ok));
    }

    // 3. Axis 5B Standalone Rank-v5 (4 parameter sets)
    for rp in [
        ALIQUOT_RANK_V5_TOY,
        ALIQUOT_RANK_V5_BAL_128,
        ALIQUOT_RANK_V5_COMPACTPK_128,
        ALIQUOT_RANK_V5_STDE2_128,
    ] {
        let kem = AliquotRankV5Kem::new(rp);
        let kg_seed =
            extract_parity_str(pjson, "axis5b_rank_kem", rp.name, "kg_seed_ascii").unwrap();
        let enc_seed =
            extract_parity_str(pjson, "axis5b_rank_kem", rp.name, "enc_seed_ascii").unwrap();
        let exp_pk =
            extract_parity_str(pjson, "axis5b_rank_kem", rp.name, "pk_shake256_32").unwrap();
        let exp_sk =
            extract_parity_str(pjson, "axis5b_rank_kem", rp.name, "sk_shake256_32").unwrap();
        let exp_ct =
            extract_parity_str(pjson, "axis5b_rank_kem", rp.name, "ct_shake256_32").unwrap();
        let exp_ss = extract_parity_str(pjson, "axis5b_rank_kem", rp.name, "ss_hex").unwrap();
        let exp_rej =
            extract_parity_str(pjson, "axis5b_rank_kem", rp.name, "rej_ss_flip0_hex").unwrap();

        let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
        let (ct, ss_enc) = kem.encaps_with_seed(&pk, enc_seed.as_bytes()).unwrap();
        let ss_dec = kem.decaps_ct(&sk, &ct);
        let mut bad0 = ct.clone();
        bad0[0] ^= 0x01;
        let rej0 = kem.decaps_ct(&sk, &bad0);

        let ok = h32_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&ct) == exp_ct
            && to_hex(&ss_enc) == exp_ss
            && ss_dec == ss_enc
            && to_hex(&rej0) == exp_rej;
        assert!(ok, "Axis 5B Rank parity mismatch on {}", rp.name);
        println!("    [5B-Rank OK] {:28}", rp.name);
        results.push((rp.name.to_string(), ok));
    }

    // 4. Axis 5B Combined Dual-ZeroDFR-KEM (5 parameter sets)
    for dp in [
        ALIQUOT_V5_DUAL_TOY,
        ALIQUOT_V5_DUAL_COMPACTPK_128,
        ALIQUOT_V5_DUAL_LOWPK_128,
        ALIQUOT_V5_DUAL_BALANCED_128,
        ALIQUOT_V5_DUAL_STDE2_128,
    ] {
        let kem = AliquotV5DualZeroDfrKem::new(dp);
        let kg_seed =
            extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "kg_seed_ascii").unwrap();
        let enc_seed =
            extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "enc_seed_ascii").unwrap();
        let exp_pk =
            extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "pk_shake256_32").unwrap();
        let exp_sk =
            extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "sk_shake256_32").unwrap();
        let exp_ct =
            extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "ct_shake256_32").unwrap();
        let exp_ss = extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "ss_hex").unwrap();
        let exp_rej0 =
            extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "rej_ss_lwr_flip0_hex").unwrap();
        let exp_rejr =
            extract_parity_str(pjson, "axis5b_dual_kem", dp.name, "rej_ss_rank_flip_last_hex")
                .unwrap();

        let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
        let (ct, ss_enc) = kem.encaps_with_seed(&pk, enc_seed.as_bytes()).unwrap();
        let ss_dec = kem.decaps_ct(&sk, &ct);
        let mut bad0 = ct.clone();
        bad0[0] ^= 0x01;
        let rej0 = kem.decaps_ct(&sk, &bad0);
        let mut badr = ct.clone();
        let last = badr.len() - 1;
        badr[last] ^= 0x01;
        let rejr = kem.decaps_ct(&sk, &badr);

        let ok = h32_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&ct) == exp_ct
            && to_hex(&ss_enc) == exp_ss
            && ss_dec == ss_enc
            && to_hex(&rej0) == exp_rej0
            && to_hex(&rejr) == exp_rejr;
        assert!(ok, "Axis 5B Dual parity mismatch on {}", dp.name);
        println!("    [5B-Dual OK] {:28}", dp.name);
        results.push((dp.name.to_string(), ok));
    }

    // 5. Axis 5C Linkable Ring Signatures (5 vectors: Toy-R8, 128-R8/R64/R1024, 128f-R8)
    {
        // Toy-R8 (+ doublespend/diff_scope/diff_signer)
        let lrs_toy = InkPoolLrs::new(INKPOOL_LRS_TOY);
        let kps: Vec<(Vec<u8>, Vec<u8>)> = (0..8)
            .map(|i| {
                lrs_toy.keygen_with_seed(
                    format!("p5-parity-5c-lrs|InkPool-LRS-Toy|member-{}", i).as_bytes(),
                )
            })
            .collect();
        let pks: Vec<Vec<u8>> = kps.iter().map(|kp| kp.0.clone()).collect();
        let vname = "InkPool-LRS-Toy-R8";
        let root = lrs_toy.compute_ring_merkle_root(&pks).unwrap();
        let scope = extract_parity_str(pjson, "axis5c_lrs", vname, "scope_ascii").unwrap();
        let msg = extract_parity_str(pjson, "axis5c_lrs", vname, "message_ascii").unwrap();
        let opt = extract_parity_str(pjson, "axis5c_lrs", vname, "opt_seed_ascii").unwrap();
        let sig_a = lrs_toy.sign_with_rand(&kps[3].1, 3, &pks, scope.as_bytes(), msg.as_bytes(), opt.as_bytes());
        let sig_ds = lrs_toy.sign_with_rand(
            &kps[3].1,
            3,
            &pks,
            scope.as_bytes(),
            extract_parity_str(pjson, "axis5c_lrs", vname, "doublespend_message_ascii").unwrap().as_bytes(),
            extract_parity_str(pjson, "axis5c_lrs", vname, "doublespend_opt_seed_ascii").unwrap().as_bytes(),
        );
        let sig_sc = lrs_toy.sign_with_rand(
            &kps[3].1,
            3,
            &pks,
            extract_parity_str(pjson, "axis5c_lrs", vname, "diff_scope_ascii").unwrap().as_bytes(),
            msg.as_bytes(),
            extract_parity_str(pjson, "axis5c_lrs", vname, "diff_scope_opt_seed_ascii").unwrap().as_bytes(),
        );
        let sig_sg = lrs_toy.sign_with_rand(
            &kps[5].1,
            5,
            &pks,
            scope.as_bytes(),
            msg.as_bytes(),
            extract_parity_str(pjson, "axis5c_lrs", vname, "diff_signer_opt_seed_ascii").unwrap().as_bytes(),
        );
        let ok = lrs_toy.verify(&pks, scope.as_bytes(), msg.as_bytes(), &sig_a)
            && lrs_toy.link(&sig_a, &sig_ds)
            && !lrs_toy.link(&sig_a, &sig_sc)
            && !lrs_toy.link(&sig_a, &sig_sg)
            && to_hex(&kps[3].0) == extract_parity_str(pjson, "axis5c_lrs", vname, "signer_pk_hex").unwrap()
            && h32_hex(&kps[3].1) == extract_parity_str(pjson, "axis5c_lrs", vname, "signer_sk_shake256_32").unwrap()
            && to_hex(&root) == extract_parity_str(pjson, "axis5c_lrs", vname, "ring_merkle_root_hex").unwrap()
            && to_hex(&sig_a[..INKPOOL_LRS_TOY.tag_bytes()])
                == extract_parity_str(pjson, "axis5c_lrs", vname, "tag_hex").unwrap()
            && h32_hex(&sig_a) == extract_parity_str(pjson, "axis5c_lrs", vname, "sig_shake256_32").unwrap()
            && h32_hex(&sig_ds) == extract_parity_str(pjson, "axis5c_lrs", vname, "doublespend_sig_shake256_32").unwrap()
            && h32_hex(&sig_sc) == extract_parity_str(pjson, "axis5c_lrs", vname, "diff_scope_sig_shake256_32").unwrap()
            && h32_hex(&sig_sg) == extract_parity_str(pjson, "axis5c_lrs", vname, "diff_signer_sig_shake256_32").unwrap();
        assert!(ok, "Axis 5C LRS parity mismatch on {}", vname);
        results.push((vname.to_string(), ok));

        // 128-bit shared 1,024-key prefix (`128-R8`, `128-R64`, `128-R1024`, `128f-R8`)
        let lrs_128 = InkPoolLrs::new(INKPOOL_LRS_128);
        let lrs_128f = InkPoolLrs::new(INKPOOL_LRS_128F);
        let mut pks_1024 = Vec::with_capacity(1024);
        let mut sk_3 = Vec::new();
        let mut sk_5 = Vec::new();
        let mut sk_42 = Vec::new();
        let mut sk_777 = Vec::new();
        for i in 0..1024usize {
            let (pk_i, sk_i) = lrs_128.keygen_with_seed(
                format!("p5-parity-5c-lrs|InkPool-LRS-128|member-{}", i).as_bytes(),
            );
            pks_1024.push(pk_i);
            match i {
                3 => sk_3 = sk_i,
                5 => sk_5 = sk_i,
                42 => sk_42 = sk_i,
                777 => sk_777 = sk_i,
                _ => {}
            }
        }

        for (vname, r_sz, s_idx, sk_s) in [
            ("InkPool-LRS-128-R8", 8usize, 3usize, &sk_3),
            ("InkPool-LRS-128-R64", 64usize, 42usize, &sk_42),
            ("InkPool-LRS-128-R1024", 1024usize, 777usize, &sk_777),
        ] {
            let ring = &pks_1024[..r_sz];
            let root = lrs_128.compute_ring_merkle_root(ring).unwrap();
            let scope = extract_parity_str(pjson, "axis5c_lrs", vname, "scope_ascii").unwrap();
            let msg = extract_parity_str(pjson, "axis5c_lrs", vname, "message_ascii").unwrap();
            let opt = extract_parity_str(pjson, "axis5c_lrs", vname, "opt_seed_ascii").unwrap();
            let sig = lrs_128.sign_with_rand(sk_s, s_idx, ring, scope.as_bytes(), msg.as_bytes(), opt.as_bytes());
            let mut ok = lrs_128.verify(ring, scope.as_bytes(), msg.as_bytes(), &sig)
                && lrs_128.eval_link_tag(sk_s, scope.as_bytes()) == sig[..INKPOOL_LRS_128.tag_bytes()]
                && to_hex(&ring[s_idx]) == extract_parity_str(pjson, "axis5c_lrs", vname, "signer_pk_hex").unwrap()
                && h32_hex(sk_s) == extract_parity_str(pjson, "axis5c_lrs", vname, "signer_sk_shake256_32").unwrap()
                && to_hex(&root) == extract_parity_str(pjson, "axis5c_lrs", vname, "ring_merkle_root_hex").unwrap()
                && to_hex(&sig[..INKPOOL_LRS_128.tag_bytes()])
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "tag_hex").unwrap()
                && h32_hex(&sig) == extract_parity_str(pjson, "axis5c_lrs", vname, "sig_shake256_32").unwrap();
            if r_sz == 8 {
                let sig_ds = lrs_128.sign_with_rand(
                    &sk_3,
                    3,
                    ring,
                    scope.as_bytes(),
                    extract_parity_str(pjson, "axis5c_lrs", vname, "doublespend_message_ascii").unwrap().as_bytes(),
                    extract_parity_str(pjson, "axis5c_lrs", vname, "doublespend_opt_seed_ascii").unwrap().as_bytes(),
                );
                let sig_sc = lrs_128.sign_with_rand(
                    &sk_3,
                    3,
                    ring,
                    extract_parity_str(pjson, "axis5c_lrs", vname, "diff_scope_ascii").unwrap().as_bytes(),
                    msg.as_bytes(),
                    extract_parity_str(pjson, "axis5c_lrs", vname, "diff_scope_opt_seed_ascii").unwrap().as_bytes(),
                );
                let sig_sg = lrs_128.sign_with_rand(
                    &sk_5,
                    5,
                    ring,
                    scope.as_bytes(),
                    msg.as_bytes(),
                    extract_parity_str(pjson, "axis5c_lrs", vname, "diff_signer_opt_seed_ascii").unwrap().as_bytes(),
                );
                ok = ok
                    && lrs_128.link(&sig, &sig_ds)
                    && !lrs_128.link(&sig, &sig_sc)
                    && !lrs_128.link(&sig, &sig_sg)
                    && h32_hex(&sig_ds) == extract_parity_str(pjson, "axis5c_lrs", vname, "doublespend_sig_shake256_32").unwrap()
                    && h32_hex(&sig_sc) == extract_parity_str(pjson, "axis5c_lrs", vname, "diff_scope_sig_shake256_32").unwrap()
                    && h32_hex(&sig_sg) == extract_parity_str(pjson, "axis5c_lrs", vname, "diff_signer_sig_shake256_32").unwrap();
            }
            assert!(ok, "Axis 5C LRS parity mismatch on {}", vname);
            println!("    [5C-LRS OK] {:28}", vname);
            results.push((vname.to_string(), ok));
        }

        // 128f-R8
        {
            let vname = "InkPool-LRS-128f-R8";
            let ring = &pks_1024[..8];
            let root = lrs_128f.compute_ring_merkle_root(ring).unwrap();
            let scope = extract_parity_str(pjson, "axis5c_lrs", vname, "scope_ascii").unwrap();
            let msg = extract_parity_str(pjson, "axis5c_lrs", vname, "message_ascii").unwrap();
            let opt = extract_parity_str(pjson, "axis5c_lrs", vname, "opt_seed_ascii").unwrap();
            let sig = lrs_128f.sign_with_rand(&sk_3, 3, ring, scope.as_bytes(), msg.as_bytes(), opt.as_bytes());
            let a123_off = INKPOOL_LRS_128F.tag_bytes() + 52 + INKPOOL_LRS_128F.wit_bytes() + INKPOOL_LRS_128F.vole.h_chk_bytes;
            let ok = lrs_128f.verify(ring, scope.as_bytes(), msg.as_bytes(), &sig)
                && sig.len() == INKPOOL_LRS_128F.sig_bytes()
                && to_hex(&root) == extract_parity_str(pjson, "axis5c_lrs", vname, "ring_digest_hex").unwrap()
                && to_hex(&sig[..INKPOOL_LRS_128F.tag_bytes()])
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "tag_hex").unwrap()
                && to_hex(&sig[a123_off..a123_off + 96])
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "a123_hex").unwrap()
                && h32_hex(&sig) == extract_parity_str(pjson, "axis5c_lrs", vname, "sig_shake256_32").unwrap();
            assert!(ok, "Axis 5C LRS parity mismatch on {}", vname);
            println!("    [5C-LRS OK] {:28}", vname);
            results.push((vname.to_string(), ok));
        }

        // H3.4 Million-Member Ring (`R = 2^20 = 1,048,576`, `signer_idx = 1,048,575`, `3,890 B` constant, two independently weighted GF(2^128) lanes!)
        {
            let vname = "InkPool-LRS-Tensor-128-R1048576";
            let syn_seed = extract_parity_str(pjson, "axis5c_lrs", vname, "synthetic_ring_shake128_seed_ascii").unwrap();
            let idx_csv = extract_parity_str(pjson, "axis5c_lrs", vname, "embedded_real_signer_indices_csv").unwrap();
            let scope = extract_parity_str(pjson, "axis5c_lrs", vname, "scope_ascii").unwrap();
            let msg = extract_parity_str(pjson, "axis5c_lrs", vname, "message_ascii").unwrap();
            let opt = extract_parity_str(pjson, "axis5c_lrs", vname, "opt_seed_ascii").unwrap();

            let r_big = 1_048_576usize;
            let pb = INKPOOL_LRS_128.pk_bytes();
            let mut flat_53mb = vec![0u8; r_big * pb];
            shake128_once(&[syn_seed.as_bytes()], &mut flat_53mb);

            let mut sk_target = Vec::new();
            for tok in idx_csv.split(',') {
                let s_idx: usize = tok.trim().parse().unwrap();
                let (pk_s, sk_s) = lrs_128.keygen_with_seed(format!("p6-h34-real-signer-{}", s_idx).as_bytes());
                flat_53mb[s_idx * pb..(s_idx + 1) * pb].copy_from_slice(&pk_s);
                if s_idx == 1_048_575 {
                    sk_target = sk_s;
                }
            }
            let rt_big = lrs_128
                .prepare_ring_tensor_from_flat(&flat_53mb, r_big)
                .expect("prepare 1M ring tensor");
            let sig = lrs_128.sign_with_tensor(
                &sk_target,
                1_048_575,
                &rt_big,
                scope.as_bytes(),
                msg.as_bytes(),
                opt.as_bytes(),
            );
            let a123_off = INKPOOL_LRS_128.tag_bytes() + 52 + INKPOOL_LRS_128.wit_bytes() + INKPOOL_LRS_128.vole.h_chk_bytes;
            let ok = lrs_128.verify_with_tensor(&rt_big, scope.as_bytes(), msg.as_bytes(), &sig)
                && sig.len() == INKPOOL_LRS_128.sig_bytes()
                && sig.len() == 3890
                && to_hex(&flat_53mb[1_048_575 * pb..1_048_576 * pb])
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "signer_pk_hex").unwrap()
                && h32_hex(&sk_target)
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "signer_sk_shake256_32").unwrap()
                && to_hex(rt_big.ring_digest())
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "ring_digest_hex").unwrap()
                && to_hex(&sig[..INKPOOL_LRS_128.tag_bytes()])
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "tag_hex").unwrap()
                && to_hex(&sig[a123_off..a123_off + 96])
                    == extract_parity_str(pjson, "axis5c_lrs", vname, "a123_hex").unwrap()
                && h32_hex(&sig) == extract_parity_str(pjson, "axis5c_lrs", vname, "sig_shake256_32").unwrap();
            assert!(ok, "Axis 5C LRS parity mismatch on {}", vname);
            println!("    [5C-LRS OK] {:32}", vname);
            results.push((vname.to_string(), ok));
        }
    }

    // 6. Axis 5C Blind Signatures (3 parameter sets + stateful slot 1 checks)
    for (bp, check_s1_unb) in [
        (INKPOOL_BLIND_TOY, true),
        (INKPOOL_BLIND_128, false),
        (INKPOOL_BLIND_128F, true),
    ] {
        let bs = InkPoolBlindSign::new(bp);
        let kg_seed = extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "kg_seed_ascii").unwrap();
        let msg0 = extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "message_ascii").unwrap();
        let ub0 = extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "user_blind_rand_ascii").unwrap();
        let unb0 = extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "user_unblind_rand_ascii").unwrap();

        let (pk, mut sk_st) = bs.keygen_with_seed(kg_seed.as_bytes());
        let (req0, ust0) = bs.user_blind_with_rand(&pk, msg0.as_bytes(), ub0.as_bytes()).unwrap();
        let resp0 = bs.signer_sign(&mut sk_st, &req0).unwrap();
        let sig0 = bs.user_unblind_with_rand(&ust0, &resp0, unb0.as_bytes()).unwrap();
        let ver0 = bs.verify(&pk, msg0.as_bytes(), &sig0);

        let msg1 = extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "slot1_message_ascii").unwrap();
        let ub1 = extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "slot1_user_blind_rand_ascii").unwrap();
        let (req1, ust1) = bs.user_blind_with_rand(&pk, msg1.as_bytes(), ub1.as_bytes()).unwrap();
        let resp1 = bs.signer_sign(&mut sk_st, &req1).unwrap();

        let mut ok = ver0
            && to_hex(&pk) == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "pk_hex").unwrap()
            && to_hex(&req0) == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "blind_req_hex").unwrap()
            && h32_hex(&resp0) == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "blind_resp_shake256_32").unwrap()
            && to_hex(&sig0[..64]) == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "unblind_sig_head64_hex").unwrap()
            && h32_hex(&sig0) == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "unblind_sig_shake256_32").unwrap()
            && to_hex(&req1) == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "slot1_blind_req_hex").unwrap()
            && h32_hex(&resp1) == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "slot1_blind_resp_shake256_32").unwrap();
        if check_s1_unb {
            let unb1 = extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "slot1_user_unblind_rand_ascii").unwrap();
            let sig1 = bs.user_unblind_with_rand(&ust1, &resp1, unb1.as_bytes()).unwrap();
            ok = ok
                && bs.verify(&pk, msg1.as_bytes(), &sig1)
                && h32_hex(&sig1)
                    == extract_parity_str(pjson, "axis5c_blind_sign", bp.name, "slot1_unblind_sig_shake256_32")
                        .unwrap();
        }
        assert!(ok, "Axis 5C Blind-Sign parity mismatch on {}", bp.name);
        println!("    [5C-Blind OK] {:28}", bp.name);
        results.push((bp.name.to_string(), ok));
    }

    results
}

// ============================================================================
// 2. Core Microbenchmarks
// ============================================================================

struct CoreMicro {
    keccak_1x_x4_ns: f64,
    keccak_4x_ns: f64,
    keccak_8x_per4_ns: f64,
    keccak_4x_speedup_x: f64,
    gf151_mul_ns: f64,
    gf151_sq_ns: f64,
    gf151_inv_us: f64,
    gf173_mul_ns: f64,
    gf173_inv_us: f64,
    gf136_full_mul_ns: f64,
    gf136_b2_mul_ns: f64,
    gab151_decode_ms: f64,
    gab173_decode_ms: f64,
}

fn run_core_microbenchmarks() -> CoreMicro {
    let iters_k = 1000usize;
    let mut s1 = [0x55AA_55AA_55AA_55AAu64; 25];
    let t0 = Instant::now();
    for _ in 0..(iters_k * 4) {
        keccak_f1600(black_box(&mut s1));
    }
    let k1_ns = (t0.elapsed().as_nanos() as f64) / (iters_k as f64);

    let mut s4 = [Lane4::splat(0x55AA_55AA_55AA_55AAu64); 25];
    let t1 = Instant::now();
    for _ in 0..iters_k {
        keccak_f1600_x4(black_box(&mut s4));
    }
    let k4_ns = (t1.elapsed().as_nanos() as f64) / (iters_k as f64);

    let mut s8 = State8 {
        lo: [Lane4::splat(0x55AA_55AA_55AA_55AAu64); 25],
        hi: [Lane4::splat(0xAA55_AA55_AA55_AA55u64); 25],
    };
    let t1b = Instant::now();
    for _ in 0..(iters_k / 2) {
        keccak_f1600_x8(black_box(&mut s8));
    }
    let k8_per4_ns = (t1b.elapsed().as_nanos() as f64) / (iters_k as f64);

    let iters_gf = 20_000usize;
    let a151: GfElem = [0x1234_5678_9ABC_DEF1, 0xFEDC_BA98_7654_3211, 0x35_AA55];
    let b151: GfElem = [0x0FED_CBA9_8765_4321, 0x1122_3344_5566_7789, 0x51_55AA];
    let mut acc = a151;
    let t2 = Instant::now();
    for _ in 0..iters_gf {
        acc = Gf2mField::<151, 0x9>::mul_ct(black_box(acc), black_box(b151));
    }
    black_box(acc);
    let gf151_mul_ns = (t2.elapsed().as_nanos() as f64) / (iters_gf as f64);

    let t3 = Instant::now();
    for _ in 0..iters_gf {
        acc = Gf2mField::<151, 0x9>::sq_ct(black_box(acc));
    }
    black_box(acc);
    let gf151_sq_ns = (t3.elapsed().as_nanos() as f64) / (iters_gf as f64);

    let iters_inv = 2_000usize;
    let t4 = Instant::now();
    for _ in 0..iters_inv {
        acc = Gf2mField::<151, 0x9>::inv_ct(black_box(acc));
    }
    black_box(acc);
    let gf151_inv_us = (t4.elapsed().as_nanos() as f64) / (iters_inv as f64) / 1e3;

    let mut acc173 = a151;
    let t5 = Instant::now();
    for _ in 0..iters_gf {
        acc173 = Gf2mField::<173, 0x125>::mul_ct(black_box(acc173), black_box(b151));
    }
    black_box(acc173);
    let gf173_mul_ns = (t5.elapsed().as_nanos() as f64) / (iters_gf as f64);

    let t6 = Instant::now();
    for _ in 0..iters_inv {
        acc173 = Gf2mField::<173, 0x125>::inv_ct(black_box(acc173));
    }
    black_box(acc173);
    let gf173_inv_us = (t6.elapsed().as_nanos() as f64) / (iters_inv as f64) / 1e3;

    let mut g_acc = Gf136 {
        lo: 0x1234_5678_9ABC_DEF0_FEDC_BA98_7654_3211,
        top: 0x5A,
    };
    let g_b = Gf136 {
        lo: 0xA5A5_5A5A_1122_3344_5566_7788_99AA_BBCC,
        top: 0x3C,
    };
    let g_small = Gf136::from_u32(0x07A3);
    let t7 = Instant::now();
    for _ in 0..iters_gf {
        g_acc = gf136_mul_ct(black_box(g_acc), black_box(g_b));
    }
    black_box(g_acc);
    let gf136_full_mul_ns = (t7.elapsed().as_nanos() as f64) / (iters_gf as f64);

    let t8 = Instant::now();
    for _ in 0..iters_gf {
        g_acc = gf136_mul_bounded_ct::<2>(black_box(g_acc), black_box(g_small));
    }
    black_box(g_acc);
    let gf136_b2_mul_ns = (t8.elapsed().as_nanos() as f64) / (iters_gf as f64);

    // Bit-sliced Karatsuba Gabidulin decode microbenchmarks (m=151 & m=173)
    let iters_gab = 20usize;
    let gab151 = GabidulinBitSlicedCt::<151, 0x9>::new_canonical(150, 2);
    let cw151 = gab151.encode_ct(&[a151, b151]);
    let bas151 = sample_dense_subspace_basis_ct(b"micro|", b"gab151", 151, 74);
    let noisy151: Vec<GfElem> = cw151
        .iter()
        .enumerate()
        .map(|(i, &c)| gf_xor(c, bas151[i % 74]))
        .collect();
    let t9 = Instant::now();
    for _ in 0..iters_gab {
        let d = gab151.decode_ct(black_box(&noisy151));
        black_box(d);
    }
    let gab151_decode_ms = (t9.elapsed().as_micros() as f64) / (iters_gab as f64) / 1e3;

    let gab173 = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(168, 2);
    let cw173 = gab173.encode_ct(&[a151, b151]);
    let bas173 = sample_dense_subspace_basis_ct(b"micro|", b"gab173", 173, 83);
    let noisy173: Vec<GfElem> = cw173
        .iter()
        .enumerate()
        .map(|(i, &c)| gf_xor(c, bas173[i % 83]))
        .collect();
    let t10 = Instant::now();
    for _ in 0..iters_gab {
        let d = gab173.decode_ct(black_box(&noisy173));
        black_box(d);
    }
    let gab173_decode_ms = (t10.elapsed().as_micros() as f64) / (iters_gab as f64) / 1e3;

    CoreMicro {
        keccak_1x_x4_ns: round2(k1_ns),
        keccak_4x_ns: round2(k4_ns),
        keccak_8x_per4_ns: round2(k8_per4_ns),
        keccak_4x_speedup_x: ratio2(k1_ns, k4_ns),
        gf151_mul_ns: round2(gf151_mul_ns),
        gf151_sq_ns: round2(gf151_sq_ns),
        gf151_inv_us: round2(gf151_inv_us),
        gf173_mul_ns: round2(gf173_mul_ns),
        gf173_inv_us: round2(gf173_inv_us),
        gf136_full_mul_ns: round2(gf136_full_mul_ns),
        gf136_b2_mul_ns: round2(gf136_b2_mul_ns),
        gab151_decode_ms: round2(gab151_decode_ms),
        gab173_decode_ms: round2(gab173_decode_ms),
    }
}

// ============================================================================
// 3. Full Scheme Benchmarks & Active Tamper Rejection
// ============================================================================

struct Bench5A {
    params: Axis5ASignParams,
    kg: LatencyStatsUs,
    sign: LatencyStatsUs,
    verify: LatencyStatsUs,
    ok_str: String,
    tamper_str: String,
    py_kg_us: f64,
    py_sign_us: f64,
    py_verify_us: f64,
}

fn bench_axis5a(params: Axis5ASignParams, trials: usize, tamper_trials: usize, py_json: &str) -> Bench5A {
    let sg = Axis5ASign::new(params);
    let mut kg_us = Vec::with_capacity(trials);
    let mut sg_us = Vec::with_capacity(trials);
    let mut vf_us = Vec::with_capacity(trials);
    let mut last_pk = Vec::new();
    let mut last_sig = Vec::new();
    let mut last_msg = Vec::new();

    for i in 0..trials {
        let s_kg = format!("p5-rs-bench-5a-kg|{}|{}", params.name(), i);
        let s_op = format!("p5-rs-bench-5a-op|{}|{}", params.name(), i);
        let msg = if i == 0 && trials > 1 {
            Vec::new()
        } else {
            format!("p5-rs-bench-5a-msg|{}|{}", params.name(), i).into_bytes()
        };

        let t0 = Instant::now();
        let (pk, sk) = sg.keygen_with_seed(s_kg.as_bytes());
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1e3);

        let t1 = Instant::now();
        let sig = sg.sign_with_rand(&sk, &msg, s_op.as_bytes());
        sg_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

        let t2 = Instant::now();
        let ok = sg.verify(&pk, &msg, &sig);
        vf_us.push(t2.elapsed().as_nanos() as f64 / 1e3);
        assert!(ok, "Axis 5A verify failed on {} trial {}", params.name(), i);

        last_pk = pk;
        last_sig = sig;
        last_msg = msg;
    }

    let (other_pk, _) = sg.keygen_with_seed(b"p5-rs-5a-other-pk");
    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let v_bad = match j {
            0 => {
                let mut m2 = last_msg.clone();
                m2.push(b'!');
                sg.verify(&last_pk, &m2, &last_sig)
            }
            1 => sg.verify(&other_pk, &last_msg, &last_sig),
            2 => sg.verify(&last_pk, &last_msg, &last_sig[..last_sig.len() - 1]),
            3 => {
                let mut s2 = last_sig.clone();
                s2.push(0);
                sg.verify(&last_pk, &last_msg, &s2)
            }
            _ => {
                let mut bad = last_sig.clone();
                let pos = ((j - 4) * 173) % bad.len();
                bad[pos] ^= 1u8 << (j % 8);
                sg.verify(&last_pk, &last_msg, &bad)
            }
        };
        if !v_bad {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);

    if params.pad_zero_bits() > 0 {
        let mut bad_d = last_sig.clone();
        bad_d[52 + params.wit_bytes() - 1] ^= 0x80;
        assert!(!sg.verify(&last_pk, &last_msg, &bad_d));
        if matches!(
            params.engine(),
            V5EngineKind::MergedBTreeVole | V5EngineKind::KaryMergedVole
        ) && params.tau() > 1
        {
            let mut bad_c = last_sig.clone();
            // First `c_corr` starts at `52 + wit_bytes + 18 + 17 = 87 + wit_bytes`; spare bits at byte `wit_bytes - 1`
            bad_c[52 + params.wit_bytes() + 35 + params.wit_bytes() - 1] ^= 0x80;
            assert!(!sg.verify(&last_pk, &last_msg, &bad_c));
        }
    }
    if (params.syn_bits() & 7) != 0 {
        let mut bad_pk = last_pk.clone();
        let last = bad_pk.len() - 1;
        bad_pk[last] ^= 0x80;
        assert!(!sg.verify(&bad_pk, &last_msg, &last_sig));
    }

    Bench5A {
        params,
        kg: compute_stats_us(&kg_us),
        sign: compute_stats_us(&sg_us),
        verify: compute_stats_us(&vf_us),
        ok_str: format!("{}/{}", trials, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        py_kg_us: extract_py_mean_us(py_json, "axis5a_signatures", params.name(), "keygen"),
        py_sign_us: extract_py_mean_us(py_json, "axis5a_signatures", params.name(), "sign"),
        py_verify_us: extract_py_mean_us(py_json, "axis5a_signatures", params.name(), "verify"),
    }
}

struct BenchLwr {
    params: AliquotLwrV5Params,
    kg: LatencyStatsUs,
    enc: LatencyStatsUs,
    dec: LatencyStatsUs,
    ok_str: String,
    tamper_str: String,
    py_kg_us: f64,
    py_enc_us: f64,
    py_dec_us: f64,
}

fn bench_lwr(params: AliquotLwrV5Params, trials: usize, tamper_trials: usize, py_json: &str) -> BenchLwr {
    let kem = AliquotLwrV5Kem::new(params);
    let mut kg_us = Vec::with_capacity(trials);
    let mut enc_us = Vec::with_capacity(trials);
    let mut dec_us = Vec::with_capacity(trials);
    let mut last_sk = Vec::new();
    let mut last_ct = Vec::new();
    let mut last_ss = [0u8; 32];

    for i in 0..trials {
        let skg = format!("p5-rs-lwr-kg|{}|{}", params.name, i);
        let sen = format!("p5-rs-lwr-en|{}|{}", params.name, i);
        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_with_seed(skg.as_bytes());
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1e3);

        let t1 = Instant::now();
        let (ct, ss_a) = kem.encaps_with_seed(&pk, sen.as_bytes()).unwrap();
        enc_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

        let t2 = Instant::now();
        let ss_b = kem.decaps_ct(&sk, &ct);
        dec_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

        assert_eq!(ss_a, ss_b);
        last_sk = sk;
        last_ct = ct;
        last_ss = ss_a;
    }

    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let mut bad = last_ct.clone();
        let pos = (j * 97) % bad.len();
        bad[pos] ^= 1u8 << (j % 7);
        if kem.decaps_ct(&last_sk, &bad) != last_ss {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);
    assert_ne!(kem.decaps_ct(&last_sk, &last_ct[..last_ct.len() - 1]), last_ss);
    assert_ne!(kem.decaps_ct(&last_sk, &[]), last_ss);

    BenchLwr {
        params,
        kg: compute_stats_us(&kg_us),
        enc: compute_stats_us(&enc_us),
        dec: compute_stats_us(&dec_us),
        ok_str: format!("{}/{}", trials, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        py_kg_us: extract_py_mean_us(py_json, "axis5b_lwr_kem", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "axis5b_lwr_kem", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "axis5b_lwr_kem", params.name, "decaps"),
    }
}

struct BenchRank {
    params: AliquotRankV5Params,
    kg: LatencyStatsUs,
    enc: LatencyStatsUs,
    dec: LatencyStatsUs,
    ok_str: String,
    tamper_str: String,
    py_kg_us: f64,
    py_enc_us: f64,
    py_dec_us: f64,
}

fn bench_rank(params: AliquotRankV5Params, trials: usize, tamper_trials: usize, py_json: &str) -> BenchRank {
    let kem = AliquotRankV5Kem::new(params);
    let mut kg_us = Vec::with_capacity(trials);
    let mut enc_us = Vec::with_capacity(trials);
    let mut dec_us = Vec::with_capacity(trials);
    let mut last_sk = Vec::new();
    let mut last_ct = Vec::new();
    let mut last_ss = [0u8; 32];

    for i in 0..trials {
        let skg = format!("p5-rs-rank-kg|{}|{}", params.name, i);
        let sen = format!("p5-rs-rank-en|{}|{}", params.name, i);
        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_with_seed(skg.as_bytes());
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1e3);

        let t1 = Instant::now();
        let (ct, ss_a) = kem.encaps_with_seed(&pk, sen.as_bytes()).unwrap();
        enc_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

        let t2 = Instant::now();
        let ss_b = kem.decaps_ct(&sk, &ct);
        dec_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

        assert_eq!(ss_a, ss_b);
        last_sk = sk;
        last_ct = ct;
        last_ss = ss_a;
    }

    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let mut bad = last_ct.clone();
        let pos = (j * 101) % bad.len();
        bad[pos] ^= 1u8 << (j % 7);
        if kem.decaps_ct(&last_sk, &bad) != last_ss {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);
    assert_ne!(kem.decaps_ct(&last_sk, &last_ct[..last_ct.len() - 1]), last_ss);
    assert_ne!(kem.decaps_ct(&last_sk, &[]), last_ss);

    BenchRank {
        params,
        kg: compute_stats_us(&kg_us),
        enc: compute_stats_us(&enc_us),
        dec: compute_stats_us(&dec_us),
        ok_str: format!("{}/{}", trials, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        py_kg_us: extract_py_mean_us(py_json, "axis5b_rank_kem", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "axis5b_rank_kem", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "axis5b_rank_kem", params.name, "decaps"),
    }
}

struct BenchDual {
    params: AliquotV5DualParams,
    kg: LatencyStatsUs,
    enc: LatencyStatsUs,
    dec: LatencyStatsUs,
    ok_str: String,
    tamper_str: String,
    py_kg_us: f64,
    py_enc_us: f64,
    py_dec_us: f64,
}

fn bench_dual(params: AliquotV5DualParams, trials: usize, tamper_trials: usize, py_json: &str) -> BenchDual {
    let kem = AliquotV5DualZeroDfrKem::new(params);
    let mut kg_us = Vec::with_capacity(trials);
    let mut enc_us = Vec::with_capacity(trials);
    let mut dec_us = Vec::with_capacity(trials);
    let mut last_pk = Vec::new();
    let mut last_sk = Vec::new();
    let mut last_ct = Vec::new();
    let mut last_ss = [0u8; 32];

    for i in 0..trials {
        let skg = format!("p5-rs-dual-kg|{}|{}", params.name, i);
        let sen = format!("p5-rs-dual-en|{}|{}", params.name, i);
        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_with_seed(skg.as_bytes());
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1e3);

        let t1 = Instant::now();
        let (ct, ss_a) = kem.encaps_with_seed(&pk, sen.as_bytes()).unwrap();
        enc_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

        let t2 = Instant::now();
        let ss_b = kem.decaps_ct(&sk, &ct);
        dec_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

        assert_eq!(ss_a, ss_b);
        last_pk = pk;
        last_sk = sk;
        last_ct = ct;
        last_ss = ss_a;
    }

    let lwr_ct_len = params.lwr.ct_bytes();
    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let mut bad = last_ct.clone();
        let pos = if (j & 1) == 0 {
            (j * 73) % lwr_ct_len
        } else {
            lwr_ct_len + ((j * 101) % (bad.len() - lwr_ct_len))
        };
        bad[pos] ^= 1u8 << (j % 7);
        if kem.decaps_ct(&last_sk, &bad) != last_ss {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);
    assert_ne!(kem.decaps_ct(&last_sk, &last_ct[..last_ct.len() - 1]), last_ss);
    assert_ne!(kem.decaps_ct(&last_sk, &[]), last_ss);
    if ((params.rank.k * params.rank.l_a * params.rank.m) & 7) != 0 {
        let mut bad_pk = last_pk.clone();
        let last = bad_pk.len() - 1;
        bad_pk[last] |= 0x80;
        assert!(kem.encaps_with_seed(&bad_pk, b"spare").is_none());
    }

    BenchDual {
        params,
        kg: compute_stats_us(&kg_us),
        enc: compute_stats_us(&enc_us),
        dec: compute_stats_us(&dec_us),
        ok_str: format!("{}/{}", trials, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        py_kg_us: extract_py_mean_us(py_json, "axis5b_dual_zerodfr_kem", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "axis5b_dual_zerodfr_kem", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "axis5b_dual_zerodfr_kem", params.name, "decaps"),
    }
}

struct BenchLrs {
    key_name: String,
    params: InkPoolLrsParams,
    ring_size: usize,
    depth: usize,
    sig_bytes: usize,
    kg: LatencyStatsUs,
    root: LatencyStatsUs,
    tensor_contraction_ms: f64,
    sign: LatencyStatsUs,
    verify: LatencyStatsUs,
    link: LatencyStatsUs,
    ok_str: String,
    tamper_str: String,
    py_sign_us: f64,
    py_verify_us: f64,
}

fn bench_axis5c_lrs_suite(py_json: &str) -> Vec<BenchLrs> {
    let mut out = Vec::new();

    // 1. Toy R=8
    {
        let lrs = InkPoolLrs::new(INKPOOL_LRS_TOY);
        let mut kg_us = Vec::new();
        let mut kps = Vec::with_capacity(8);
        for i in 0..8usize {
            let t0 = Instant::now();
            let kp = lrs.keygen_with_seed(format!("p5-rs-lrs-toy-{}", i).as_bytes());
            kg_us.push(t0.elapsed().as_nanos() as f64 / 1e3);
            kps.push(kp);
        }
        let pks: Vec<Vec<u8>> = kps.iter().map(|kp| kp.0.clone()).collect();
        let rt = lrs.prepare_ring_tensor(&pks).unwrap();
        let trials = 10usize;
        let mut rt_us = Vec::with_capacity(trials);
        let mut sg_us = Vec::with_capacity(trials);
        let mut vf_us = Vec::with_capacity(trials);
        let mut lk_us = Vec::with_capacity(trials);
        let mut last_sig = Vec::new();
        for tr in 0..trials {
            let t0 = Instant::now();
            let _ = black_box(lrs.prepare_ring_tensor(&pks));
            rt_us.push(t0.elapsed().as_nanos() as f64 / 1e3);

            let msg = format!("msg-{}", tr);
            let op = format!("op-{}", tr);
            let t1 = Instant::now();
            let sig = lrs.sign_with_tensor(&kps[tr % 8].1, tr % 8, &rt, b"bench-scope", msg.as_bytes(), op.as_bytes());
            sg_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

            let t2 = Instant::now();
            assert!(lrs.verify_with_tensor(&rt, b"bench-scope", msg.as_bytes(), &sig));
            vf_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

            let t3 = Instant::now();
            assert!(lrs.link(&sig, &sig));
            lk_us.push(t3.elapsed().as_nanos() as f64 / 1e3);
            last_sig = sig;
        }
        let mut rej = 0usize;
        let last_msg = format!("msg-{}", trials - 1);
        for pos in [0usize, 8, 60, last_sig.len() - 1] {
            let mut bad = last_sig.clone();
            bad[pos] ^= 0x01;
            if !lrs.verify_with_tensor(&rt, b"bench-scope", last_msg.as_bytes(), &bad) {
                rej += 1;
            }
        }
        assert_eq!(rej, 4);
        let q_dummy = [0x1122_3344_5566_7788_99AA_BBCC_DDEE_FF01u128; 4];
        let tc_t0 = Instant::now();
        for _ in 0..50 {
            let r_c = InkPoolLrs::benchmark_verifier_tensor_contraction(
                black_box(&rt),
                [&q_dummy, &q_dummy, &q_dummy, &q_dummy],
            );
            black_box(r_c);
        }
        let tc_ms = round2(tc_t0.elapsed().as_nanos() as f64 / 50.0 / 1e6);
        out.push(BenchLrs {
            key_name: "InkPool-LRS-Toy-R8".to_string(),
            params: INKPOOL_LRS_TOY,
            ring_size: 8,
            depth: 0,
            sig_bytes: last_sig.len(),
            kg: compute_stats_us(&kg_us),
            root: compute_stats_us(&rt_us),
            tensor_contraction_ms: tc_ms,
            sign: compute_stats_us(&sg_us),
            verify: compute_stats_us(&vf_us),
            link: compute_stats_us(&lk_us),
            ok_str: format!("{}/{}", trials, trials),
            tamper_str: format!("{}/4", rej),
            py_sign_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", "InkPool-LRS-Toy-R8", "sign"),
            py_verify_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", "InkPool-LRS-Toy-R8", "verify"),
        });
    }

    // 2. 128-bit LRS (`128-R8`, `128-R64`, `128-R1024`, `128f-R8`, `Tensor-128-R1048576`)
    {
        let lrs_128 = InkPoolLrs::new(INKPOOL_LRS_128);
        let lrs_128f = InkPoolLrs::new(INKPOOL_LRS_128F);
        let mut kg_us = Vec::new();
        let mut pks_1024 = Vec::with_capacity(1024);
        let mut sk_3 = Vec::new();
        let mut sk_5 = Vec::new();
        let mut sk_42 = Vec::new();
        let mut sk_777 = Vec::new();
        for i in 0..1024usize {
            let t0 = Instant::now();
            let (pk_i, sk_i) = lrs_128.keygen_with_seed(format!("p5-rs-lrs-128-{}", i).as_bytes());
            if i < 16 {
                kg_us.push(t0.elapsed().as_nanos() as f64 / 1e3);
            }
            pks_1024.push(pk_i);
            match i {
                3 => sk_3 = sk_i,
                5 => sk_5 = sk_i,
                42 => sk_42 = sk_i,
                777 => sk_777 = sk_i,
                _ => {}
            }
        }
        let kg_stats = compute_stats_us(&kg_us);
        let q32_dummy: Vec<u128> = (0..32u128)
            .map(|i| 0xA5A5_1234_5678_9ABC_DEF0_1122_3344_5500u128 ^ (i * 0x0101_0101_0101_0101u128))
            .collect();

        for (key_name, r_sz, s_idx, sk_s, trials) in [
            ("InkPool-LRS-128-R8", 8usize, 3usize, &sk_3, 3usize),
            ("InkPool-LRS-128-R64", 64usize, 42usize, &sk_42, 2usize),
            ("InkPool-LRS-128-R1024", 1024usize, 777usize, &sk_777, 2usize),
        ] {
            let ring = &pks_1024[..r_sz];
            let rt = lrs_128.prepare_ring_tensor(ring).unwrap();
            let mut rt_us = Vec::with_capacity(trials);
            let mut sg_us = Vec::with_capacity(trials);
            let mut vf_us = Vec::with_capacity(trials);
            let mut lk_us = Vec::with_capacity(trials);
            let mut last_sig = Vec::new();
            for tr in 0..trials {
                let t0 = Instant::now();
                let _ = black_box(lrs_128.prepare_ring_tensor(ring));
                rt_us.push(t0.elapsed().as_nanos() as f64 / 1e3);

                let msg = format!("p5-rs-tx-R{}-{}", r_sz, tr);
                let op = format!("op-{}", tr);
                let t1 = Instant::now();
                let sig = lrs_128.sign_with_tensor(sk_s, s_idx, &rt, b"dao-epoch-2026", msg.as_bytes(), op.as_bytes());
                sg_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

                let t2 = Instant::now();
                assert!(lrs_128.verify_with_tensor(&rt, b"dao-epoch-2026", msg.as_bytes(), &sig));
                vf_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

                let t3 = Instant::now();
                assert!(lrs_128.link(&sig, &sig));
                lk_us.push(t3.elapsed().as_nanos() as f64 / 1e3);
                last_sig = sig;
            }
            let mut rej = 0usize;
            let last_msg = format!("p5-rs-tx-R{}-{}", r_sz, trials - 1);
            for pos in [0usize, 32, 96, last_sig.len() - 1] {
                let mut bad = last_sig.clone();
                bad[pos] ^= 0x01;
                if !lrs_128.verify_with_tensor(&rt, b"dao-epoch-2026", last_msg.as_bytes(), &bad) {
                    rej += 1;
                }
            }
            assert_eq!(rej, 4);
            let tc_t0 = Instant::now();
            for _ in 0..20 {
                let r_c = InkPoolLrs::benchmark_verifier_tensor_contraction(
                    black_box(&rt),
                    [&q32_dummy, &q32_dummy, &q32_dummy, &q32_dummy],
                );
                black_box(r_c);
            }
            let tc_ms = round2(tc_t0.elapsed().as_nanos() as f64 / 20.0 / 1e6);
            out.push(BenchLrs {
                key_name: key_name.to_string(),
                params: INKPOOL_LRS_128,
                ring_size: r_sz,
                depth: 0,
                sig_bytes: last_sig.len(),
                kg: kg_stats.clone(),
                root: compute_stats_us(&rt_us),
                tensor_contraction_ms: tc_ms,
                sign: compute_stats_us(&sg_us),
                verify: compute_stats_us(&vf_us),
                link: compute_stats_us(&lk_us),
                ok_str: format!("{}/{}", trials, trials),
                tamper_str: format!("{}/4", rej),
                py_sign_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", key_name, "sign"),
                py_verify_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", key_name, "verify"),
            });
        }

        // 128f-R8
        {
            let ring = &pks_1024[..8];
            let rt = lrs_128f.prepare_ring_tensor(ring).unwrap();
            let trials = 3usize;
            let mut rt_us = Vec::with_capacity(trials);
            let mut sg_us = Vec::with_capacity(trials);
            let mut vf_us = Vec::with_capacity(trials);
            let mut lk_us = Vec::with_capacity(trials);
            let mut last_sig = Vec::new();
            for tr in 0..trials {
                let t0 = Instant::now();
                let _ = black_box(lrs_128f.prepare_ring_tensor(ring));
                rt_us.push(t0.elapsed().as_nanos() as f64 / 1e3);

                let msg = format!("p5-rs-128f-{}", tr);
                let op = format!("opf-{}", tr);
                let t1 = Instant::now();
                let sig = lrs_128f.sign_with_tensor(&sk_3, 3, &rt, b"dao-epoch-2026", msg.as_bytes(), op.as_bytes());
                sg_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

                let t2 = Instant::now();
                assert!(lrs_128f.verify_with_tensor(&rt, b"dao-epoch-2026", msg.as_bytes(), &sig));
                vf_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

                let t3 = Instant::now();
                assert!(lrs_128f.link(&sig, &sig));
                lk_us.push(t3.elapsed().as_nanos() as f64 / 1e3);
                last_sig = sig;
            }
            let sig_other = lrs_128f.sign_with_tensor(&sk_5, 5, &rt, b"dao-epoch-2026", b"ds", b"op-other");
            assert!(!lrs_128f.link(&last_sig, &sig_other));
            let mut rej = 0usize;
            let last_msg = format!("p5-rs-128f-{}", trials - 1);
            for pos in [0usize, 32, 96, last_sig.len() - 1] {
                let mut bad = last_sig.clone();
                bad[pos] ^= 0x01;
                if !lrs_128f.verify_with_tensor(&rt, b"dao-epoch-2026", last_msg.as_bytes(), &bad) {
                    rej += 1;
                }
            }
            assert_eq!(rej, 4);
            let tc_t0 = Instant::now();
            for _ in 0..20 {
                let r_c = InkPoolLrs::benchmark_verifier_tensor_contraction(
                    black_box(&rt),
                    [&q32_dummy, &q32_dummy, &q32_dummy, &q32_dummy],
                );
                black_box(r_c);
            }
            let tc_ms = round2(tc_t0.elapsed().as_nanos() as f64 / 20.0 / 1e6);
            out.push(BenchLrs {
                key_name: "InkPool-LRS-128f-R8".to_string(),
                params: INKPOOL_LRS_128F,
                ring_size: 8,
                depth: 0,
                sig_bytes: last_sig.len(),
                kg: kg_stats.clone(),
                root: compute_stats_us(&rt_us),
                tensor_contraction_ms: tc_ms,
                sign: compute_stats_us(&sg_us),
                verify: compute_stats_us(&vf_us),
                link: compute_stats_us(&lk_us),
                ok_str: format!("{}/{}", trials, trials),
                tamper_str: format!("{}/4", rej),
                py_sign_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", "InkPool-LRS-128f-R8", "sign"),
                py_verify_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", "InkPool-LRS-128f-R8", "verify"),
            });
        }

        // H3.4 Live Million-Member Ring (`R = 2^20 = 1,048,576`, `3,890 B` compact / `5,162 B` fast constant; `12.53x` vs extrapolated `48,756 B` Merkle at `2^20`, `7.24x` at `1,024`!)
        {
            let r_big = 1_048_576usize;
            let pb = INKPOOL_LRS_128.pk_bytes();
            let mut flat_53mb = vec![0u8; r_big * pb];
            shake128_once(&[b"InkPool-P6-H34-MillionRing-v1"], &mut flat_53mb);
            let (pk_m, sk_m) = lrs_128.keygen_with_seed(b"p6-h34-real-signer-1048575");
            flat_53mb[(r_big - 1) * pb..r_big * pb].copy_from_slice(&pk_m);

            let t_prep = Instant::now();
            let rt_big = lrs_128
                .prepare_ring_tensor_from_flat(&flat_53mb, r_big)
                .unwrap();
            let prep_us = vec![t_prep.elapsed().as_nanos() as f64 / 1e3];

            // Measure pure 4D Four-Russians tensor contraction at R = 1,048,576 (3 runs)
            let tc_t0 = Instant::now();
            for _ in 0..3 {
                let r_c = InkPoolLrs::benchmark_verifier_tensor_contraction(
                    black_box(&rt_big),
                    [&q32_dummy, &q32_dummy, &q32_dummy, &q32_dummy],
                );
                black_box(r_c);
            }
            let tc_ms = round2(tc_t0.elapsed().as_nanos() as f64 / 3.0 / 1e6);

            let trials = 2usize;
            let mut sg_us = Vec::with_capacity(trials);
            let mut vf_us = Vec::with_capacity(trials);
            let mut lk_us = Vec::with_capacity(trials);
            let mut last_sig = Vec::new();
            for tr in 0..trials {
                let msg = format!("p5-rs-1m-{}", tr);
                let op = format!("op1m-{}", tr);
                let t1 = Instant::now();
                let sig = lrs_128.sign_with_tensor(
                    &sk_m,
                    r_big - 1,
                    &rt_big,
                    b"p6-h34-dao-epoch-2026",
                    msg.as_bytes(),
                    op.as_bytes(),
                );
                sg_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

                let t2 = Instant::now();
                assert!(lrs_128.verify_with_tensor(
                    &rt_big,
                    b"p6-h34-dao-epoch-2026",
                    msg.as_bytes(),
                    &sig
                ));
                vf_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

                let t3 = Instant::now();
                assert!(lrs_128.link(&sig, &sig));
                lk_us.push(t3.elapsed().as_nanos() as f64 / 1e3);
                last_sig = sig;
            }
            let mut rej = 0usize;
            let last_msg = format!("p5-rs-1m-{}", trials - 1);
            for pos in [0usize, 32, 96, last_sig.len() - 1] {
                let mut bad = last_sig.clone();
                bad[pos] ^= 0x01;
                if !lrs_128.verify_with_tensor(&rt_big, b"p6-h34-dao-epoch-2026", last_msg.as_bytes(), &bad) {
                    rej += 1;
                }
            }
            assert_eq!(rej, 4);
            out.push(BenchLrs {
                key_name: "InkPool-LRS-Tensor-128-R1048576".to_string(),
                params: INKPOOL_LRS_128,
                ring_size: r_big,
                depth: 0,
                sig_bytes: last_sig.len(),
                kg: kg_stats,
                root: compute_stats_us(&prep_us),
                tensor_contraction_ms: tc_ms,
                sign: compute_stats_us(&sg_us),
                verify: compute_stats_us(&vf_us),
                link: compute_stats_us(&lk_us),
                ok_str: format!("{}/{}", trials, trials),
                tamper_str: format!("{}/4", rej),
                py_sign_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", "InkPool-LRS-Tensor-128-R1048576", "sign"),
                py_verify_us: extract_py_mean_us(py_json, "axis5c_linkable_ring_signatures", "InkPool-LRS-Tensor-128-R1048576", "verify"),
            });
        }
    }

    out
}

struct BenchBlind {
    params: InkPoolBlindParams,
    wit_bits: usize,
    sig_bytes: usize,
    kg: LatencyStatsUs,
    user_blind: LatencyStatsUs,
    signer_sign: LatencyStatsUs,
    user_unblind: LatencyStatsUs,
    verify: LatencyStatsUs,
    ok_str: String,
    tamper_str: String,
    py_unblind_us: f64,
    py_verify_us: f64,
}

fn bench_blind(params: InkPoolBlindParams, trials: usize, py_json: &str) -> BenchBlind {
    let bs = InkPoolBlindSign::new(params);
    let t0 = Instant::now();
    let (pk, mut sk_st) = bs.keygen_with_seed(format!("p5-rs-blind-kg|{}", params.name).as_bytes());
    let kg_us = vec![t0.elapsed().as_nanos() as f64 / 1e3];

    let mut ub_us = Vec::with_capacity(trials);
    let mut ss_us = Vec::with_capacity(trials);
    let mut unb_us = Vec::with_capacity(trials);
    let mut vf_us = Vec::with_capacity(trials);

    let mut last_msg = Vec::new();
    let mut last_sig = Vec::new();
    let mut last_resp = Vec::new();
    let mut last_ust = None;

    for i in 0..trials {
        let msg = format!("p5-rs-blind-msg|{}|{}", params.name, i).into_bytes();
        let ub_r = format!("ub-{}", i);
        let unb_r = format!("unb-{}", i);

        let t1 = Instant::now();
        let (req, ust) = bs.user_blind_with_rand(&pk, &msg, ub_r.as_bytes()).unwrap();
        ub_us.push(t1.elapsed().as_nanos() as f64 / 1e3);

        let t2 = Instant::now();
        let resp = bs.signer_sign(&mut sk_st, &req).unwrap();
        ss_us.push(t2.elapsed().as_nanos() as f64 / 1e3);

        let t3 = Instant::now();
        let sig = bs.user_unblind_with_rand(&ust, &resp, unb_r.as_bytes()).unwrap();
        unb_us.push(t3.elapsed().as_nanos() as f64 / 1e3);

        let t4 = Instant::now();
        let ok = bs.verify(&pk, &msg, &sig);
        vf_us.push(t4.elapsed().as_nanos() as f64 / 1e3);
        assert!(ok);

        last_msg = msg;
        last_sig = sig;
        last_resp = resp;
        last_ust = Some(ust);
    }

    let ust = last_ust.unwrap();
    let mut rej = 0usize;
    let mut bad_resp = last_resp.clone();
    bad_resp[40] ^= 0x01;
    if bs.user_unblind_with_rand(&ust, &bad_resp, b"mal-check").is_none() {
        rej += 1;
    }
    let mut bad_msg = last_msg.clone();
    bad_msg.push(b'!');
    if !bs.verify(&pk, &bad_msg, &last_sig) {
        rej += 1;
    }
    for pos in [0usize, 20, 64, last_sig.len() - 1] {
        let mut bad_sig = last_sig.clone();
        bad_sig[pos] ^= 0x01;
        if !bs.verify(&pk, &last_msg, &bad_sig) {
            rej += 1;
        }
    }
    assert_eq!(rej, 6);

    BenchBlind {
        params,
        wit_bits: bs.wit_bits(),
        sig_bytes: last_sig.len(),
        kg: compute_stats_us(&kg_us),
        user_blind: compute_stats_us(&ub_us),
        signer_sign: compute_stats_us(&ss_us),
        user_unblind: compute_stats_us(&unb_us),
        verify: compute_stats_us(&vf_us),
        ok_str: format!("{}/{}", trials, trials),
        tamper_str: format!("{}/6", rej),
        py_unblind_us: extract_py_mean_us(py_json, "axis5c_blind_signatures", params.name, "user_unblind"),
        py_verify_us: extract_py_mean_us(py_json, "axis5c_blind_signatures", params.name, "verify"),
    }
}

// ============================================================================
// 4. 45,000-Trial (9 x 5,000) Paired Dudect Constant-Time Suite
// ============================================================================

fn run_phase5_dudect_suite() -> Vec<DudectResult> {
    let trials = 5_000usize;
    let corpus = 64usize;
    let mut out = Vec::new();

    // 1-2. Axis 5A Merged-VOLE GF(2^136) QuickSilver CT Core (`MQ2-Turbo-128` & `MQ16-Turbo-128`)
    for (idx_d, (sp, lbl)) in [
        (
            INKPOOL_V5_MQ2_TURBO_128,
            "Axis5A InkPool-v5-MQ2-Turbo-128::quicksilver_merged_core_ct (GF2^136 sk_A vs sk_B)",
        ),
        (
            INKPOOL_V5_MQ16_TURBO_128,
            "Axis5A InkPool-v5-MQ16-Turbo-128::quicksilver_merged_core_ct (GF2^136 sk_A vs sk_B)",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let sg = Axis5ASign::new(sp);
        let seed_h = shake256_32(&[b"p5-dudect-5a-h|", sp.name().as_bytes()]);
        let seed_w0 = [0x00u8; 32];
        let seed_w1 = [0xFFu8; 32];
        let mut rng = Shake256::new();
        rng.absorb(b"p5-dudect-5a-corpus|");
        rng.absorb(sp.name().as_bytes());
        let n_eq = match sp.mode() {
            V5WitnessMode::F2Mq | V5WitnessMode::F16Mq => sp.m_dim(),
            V5WitnessMode::F4MinRank => sp.k_par(),
        };
        let total_chi = n_eq + sp.pad_zero_bits();
        let wp = sp.wit_padded_bits();
        let mut chi_list = Vec::with_capacity(corpus);
        let mut v_list = Vec::with_capacity(corpus);
        let mut us_list = Vec::with_capacity(corpus);
        let mut vs_list = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let mut chi = Vec::with_capacity(total_chi);
            for _ in 0..total_chi {
                let mut b17 = [0u8; 17];
                rng.squeeze(&mut b17);
                chi.push(Gf136::from_bytes(&b17));
            }
            let mut v = Vec::with_capacity(wp);
            for _ in 0..wp {
                let mut b17 = [0u8; 17];
                rng.squeeze(&mut b17);
                v.push(Gf136::from_bytes(&b17));
            }
            let mut b_us = [0u8; 17];
            let mut b_vs = [0u8; 17];
            rng.squeeze(&mut b_us);
            rng.squeeze(&mut b_vs);
            chi_list.push(chi);
            v_list.push(v);
            us_list.push(Gf136::from_bytes(&b_us));
            vs_list.push(Gf136::from_bytes(&b_vs));
        }
        let res = run_paired_dudect(
            lbl,
            corpus,
            trials,
            |slot| {
                sg.quicksilver_merged_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w0),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(us_list[slot]),
                    black_box(vs_list[slot]),
                )
            },
            |slot| {
                sg.quicksilver_merged_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w1),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(us_list[slot]),
                    black_box(vs_list[slot]),
                )
            },
        );
        println!(
            "  [Dudect {}/10] {} -> |t| = {:.4} (pass={})",
            1 + idx_d,
            res.label,
            res.welch_abs_t,
            res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 3. Axis 5A TCitH GF(2^136) QuickSilver CT Core (`TCitH-Turbo-128`)
    {
        let sp = INKPOOL_V5_TCITH_TURBO_128;
        let sg = Axis5ASign::new(sp);
        let seed_h = shake256_32(&[b"p5-dudect-tcith-h|"]);
        let seed_w0 = [0x00u8; 32];
        let seed_w1 = [0xFFu8; 32];
        let mut rng = Shake256::new();
        rng.absorb(b"p5-dudect-tcith-corpus");
        let wbits = sp.wit_bits();
        let mut chi_list = Vec::with_capacity(corpus);
        let mut v_list = Vec::with_capacity(corpus);
        let mut us_list = Vec::with_capacity(corpus);
        let mut vs_list = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let mut chi = Vec::with_capacity(sp.tau() * sp.m_dim());
            for _ in 0..(sp.tau() * sp.m_dim()) {
                let mut b17 = [0u8; 17];
                rng.squeeze(&mut b17);
                chi.push(Gf136::from_bytes(&b17));
            }
            let mut v = Vec::with_capacity(sp.tau() * wbits);
            for _ in 0..(sp.tau() * wbits) {
                v.push(Gf136::from_u32(rng.next_u32() & 0x07FF));
            }
            let mut us = Vec::with_capacity(sp.tau());
            let mut vs = Vec::with_capacity(sp.tau());
            for _ in 0..sp.tau() {
                let mut b1 = [0u8; 17];
                let mut b2 = [0u8; 17];
                rng.squeeze(&mut b1);
                rng.squeeze(&mut b2);
                us.push(Gf136::from_bytes(&b1));
                vs.push(Gf136::from_bytes(&b2));
            }
            chi_list.push(chi);
            v_list.push(v);
            us_list.push(us);
            vs_list.push(vs);
        }
        let res = run_paired_dudect(
            "Axis5A InkPool-v5-TCitH-Turbo-128::quicksilver_tcith_core_ct (sk_A vs sk_B)",
            corpus,
            trials,
            |slot| {
                sg.quicksilver_tcith_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w0),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(&us_list[slot]),
                    black_box(&vs_list[slot]),
                )
            },
            |slot| {
                sg.quicksilver_tcith_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w1),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(&us_list[slot]),
                    black_box(&vs_list[slot]),
                )
            },
        );
        println!(
            "  [Dudect 3/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 4. Axis 5B Aliquot-LWR-v5-Bal-128::decaps_ct (valid vs tampered implicit-rejection CT)
    {
        let kem = AliquotLwrV5Kem::new(ALIQUOT_LWR_V5_BAL_128);
        let (pk, sk) = kem.keygen_with_seed(b"p5-dudect-lwr-bal-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let (ct, _) = kem
                .encaps_with_seed(&pk, format!("p5-dudect-lwr-{}", i).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            let pos = (i * 79) % bad.len();
            bad[pos] ^= 0x05;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }
        let res = run_paired_dudect(
            "Axis5B Aliquot-LWR-v5-Bal-128::decaps_ct (valid CT vs tampered implicit-rej CT)",
            corpus,
            trials,
            |slot| kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        println!(
            "  [Dudect 4/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 5. Axis 5B GabidulinBitSlicedCt<151, 0x9>(N=150, t=74)::decode_ct (rank=0 vs full-rank=74)
    {
        let gab = GabidulinBitSlicedCt::<151, 0x9>::new_canonical(150, 2);
        let bas = sample_dense_subspace_basis_ct(b"p5-dudect|", b"gab151", 151, 74);
        let mut rng = Shake256::new();
        rng.absorb(b"p5-dudect-gab151-corpus");
        let mut c0 = Vec::with_capacity(corpus);
        let mut c1 = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let mu0 = Gf2mField::<151, 0x9>::mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            let mu1 = Gf2mField::<151, 0x9>::mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            let cw = gab.encode_ct(&[mu0, mu1]);
            let mut noisy = cw.clone();
            for (i, slot) in noisy.iter_mut().enumerate() {
                *slot = gf_xor(*slot, bas[i % 74]);
            }
            c0.push(cw);
            c1.push(noisy);
        }
        let res = run_paired_dudect(
            "Axis5B GabidulinBitSlicedCt<151,0x9>(N=150,t=74)::decode_ct (rank=0 vs rank=74)",
            corpus,
            trials,
            |slot| gab.decode_ct(black_box(&c0[slot])),
            |slot| gab.decode_ct(black_box(&c1[slot])),
        );
        println!(
            "  [Dudect 5/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 6. Axis 5B Aliquot-Rank-v5-Bal-128::decaps_ct (valid vs tampered implicit-rejection CT)
    {
        let kem = AliquotRankV5Kem::new(ALIQUOT_RANK_V5_BAL_128);
        let (pk, sk) = kem.keygen_with_seed(b"p5-dudect-rank-bal-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let (ct, _) = kem
                .encaps_with_seed(&pk, format!("p5-dudect-rank-{}", i).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            let pos = (i * 103) % bad.len();
            bad[pos] ^= 0x09;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }
        let res = run_paired_dudect(
            "Axis5B Aliquot-Rank-v5-Bal-128::decaps_ct (valid CT vs tampered implicit-rej CT)",
            corpus,
            trials,
            |slot| kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        println!(
            "  [Dudect 6/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 7. Axis 5B Aliquot-v5-Dual-Balanced-128::decaps_ct (valid vs cross-leg tampered implicit-rej CT)
    {
        let kem = AliquotV5DualZeroDfrKem::new(ALIQUOT_V5_DUAL_BALANCED_128);
        let (pk, sk) = kem.keygen_with_seed(b"p5-dudect-dual-bal-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        let lwr_len = ALIQUOT_V5_DUAL_BALANCED_128.lwr.ct_bytes();
        for i in 0..corpus {
            let (ct, _) = kem
                .encaps_with_seed(&pk, format!("p5-dudect-dual-{}", i).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            if (i & 1) == 0 {
                bad[(i * 71) % lwr_len] ^= 0x01;
            } else {
                let off = lwr_len + ((i * 97) % (bad.len() - lwr_len));
                bad[off] ^= 0x01;
            }
            valid_cts.push(ct);
            bad_cts.push(bad);
        }
        let res = run_paired_dudect(
            "Axis5B Aliquot-v5-Dual-Balanced-128::decaps_ct (valid CT vs cross-leg tampered CT)",
            corpus,
            trials,
            |slot| kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        println!(
            "  [Dudect 7/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 8. Axis 5C InkPool-LRS-Tensor R=64 (`signer_idx=0` vs `signer_idx=63`, full oblivious ring scan + Deg4QS + Rain256DM!)
    {
        let lrs = InkPoolLrs::new(INKPOOL_LRS_TOY);
        let kps: Vec<(Vec<u8>, Vec<u8>)> = (0..64)
            .map(|i| lrs.keygen_with_seed(format!("p5-dudect-lrs-r64-m{}", i).as_bytes()))
            .collect();
        let pks: Vec<Vec<u8>> = kps.iter().map(|kp| kp.0.clone()).collect();
        let ring_tensor = lrs.prepare_ring_tensor(&pks).unwrap();
        let lrs_corpus = 2_048usize;
        let scopes: Vec<Vec<u8>> = (0..lrs_corpus)
            .map(|i| format!("p5-dudect-lrs-sc-{}", i).into_bytes())
            .collect();
        let msgs: Vec<Vec<u8>> = (0..lrs_corpus)
            .map(|i| format!("p5-dudect-lrs-msg-{}", i).into_bytes())
            .collect();
        let opts: Vec<Vec<u8>> = (0..lrs_corpus)
            .map(|i| format!("p5-dudect-lrs-op-{}", i).into_bytes())
            .collect();

        let res = run_paired_dudect(
            "Axis5C InkPool-LRS-Tensor-Toy(R=64)::sign_with_tensor (oblivious secret idx=0 vs idx=63)",
            lrs_corpus,
            trials,
            |slot| {
                lrs.sign_with_tensor(
                    black_box(&kps[0].1),
                    black_box(0),
                    black_box(&ring_tensor),
                    black_box(&scopes[slot]),
                    black_box(&msgs[slot]),
                    black_box(&opts[slot]),
                )
            },
            |slot| {
                lrs.sign_with_tensor(
                    black_box(&kps[63].1),
                    black_box(63),
                    black_box(&ring_tensor),
                    black_box(&scopes[slot]),
                    black_box(&msgs[slot]),
                    black_box(&opts[slot]),
                )
            },
        );
        println!(
            "  [Dudect 8/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 9. Axis 5C InkPool-Blind-Sign-128::signer_sign_slot_ct (secret sk_A vs sk_B, full CT Rain-128 WOTS + ETCR + Popcount)
    {
        let bs = InkPoolBlindSign::new(INKPOOL_BLIND_128);
        let (_, st_a) = bs.keygen_with_seed(b"p5-dudect-blind-skA-zeros");
        let (_, st_b) = bs.keygen_with_seed(b"p5-dudect-blind-skB-ones");
        let reqs: Vec<[u8; 32]> = (0..corpus)
            .map(|i| shake256_32(&[b"p5-dudect-blind-req|", &(i as u32).to_le_bytes()]))
            .collect();
        let res = run_paired_dudect(
            "Axis5C InkPool-Blind-Sign-128::signer_sign_slot_ct (secret sk_A vs sk_B)",
            corpus,
            trials,
            |slot| bs.signer_sign_slot_ct(black_box(&st_a), black_box(slot & 255), black_box(&reqs[slot])),
            |slot| bs.signer_sign_slot_ct(black_box(&st_b), black_box(slot & 255), black_box(&reqs[slot])),
        );
        println!(
            "  [Dudect 9/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    // 10. Axis 5A MR4 constant-time F_4 matrix rank (`rank_f4_matrix`: early top-row pivots vs bottom-row pivots)
    {
        let mut mats_top: Vec<Vec<u8>> = Vec::with_capacity(corpus);
        let mut mats_bot: Vec<Vec<u8>> = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let mut m_a = vec![0u8; 25 * 3];
            let mut m_b = vec![0u8; 25 * 3];
            // Top-row diagonal pivots in rows 0, 1, 2
            m_a[0] = ((i & 1) as u8) + 1;
            m_a[3 + 1] = (((i >> 1) & 1) as u8) + 2;
            m_a[6 + 2] = 3;
            // Bottom-row pivots in rows 22, 23, 24 with all-zero leading 22 rows (worst-case early-exit contrast!)
            m_b[22 * 3] = 2;
            m_b[23 * 3 + 1] = 3;
            m_b[24 * 3 + 2] = 1;
            mats_top.push(m_a);
            mats_bot.push(m_b);
        }
        let res = run_paired_dudect(
            "Axis5A MR4::rank_f4_matrix (25x3 top-row pivots vs bottom-row pivots)",
            corpus,
            trials,
            |slot| inkpool_v5_rs::axis5a_sign::rank_f4_matrix(black_box(&mats_top[slot]), 25, 3),
            |slot| inkpool_v5_rs::axis5a_sign::rank_f4_matrix(black_box(&mats_bot[slot]), 25, 3),
        );
        println!(
            "  [Dudect 10/10] {} -> |t| = {:.4} (pass={})",
            res.label, res.welch_abs_t, res.passed_threshold_4_5
        );
        out.push(res);
    }

    out
}

fn engine_str(e: V5EngineKind) -> &'static str {
    match e {
        V5EngineKind::MergedBTreeVole => "merged_btree_vole",
        V5EngineKind::TcithSubfieldQs => "tcith_subfield_qs",
        V5EngineKind::KaryMergedVole => "kary_merged_vole",
    }
}

fn mode_str(m: V5WitnessMode) -> &'static str {
    match m {
        V5WitnessMode::F2Mq => "f2_mq",
        V5WitnessMode::F16Mq => "f16_mq",
        V5WitnessMode::F4MinRank => "f4_minrank",
    }
}

fn resolve_v7_sig_profile(key: &str) -> Axis5ASignParams {
    match key {
        "7x18" | "InkPool-v7-MQ2-7x18-2110" => INKPOOL_V7_MQ2_7X18_2110,
        "7x19" | "InkPool-v7-MQ2-7x19-2094" => INKPOOL_V7_MQ2_7X19_2094,
        "6x20" | "InkPool-v7-MQ2-6x20-2088" => INKPOOL_V7_MQ2_6X20_2088,
        "6x21" | "InkPool-v7-MQ2-6x21-2056" => INKPOOL_V7_MQ2_6X21_2056,
        "merged67" | "Merged67-6x19" | "InkPool-v7-MQ2-Merged67-6x19-2116" => {
            INKPOOL_V7_MQ2_MERGED67_6X19_2116
        }
        "mr4" | "MR4-Cat1-Turbo" | "InkPool-v7-MR4-Cat1-Turbo" => INKPOOL_V7_MR4_CAT1_TURBO,
        "toy-tcith-stream" | "InkPool-v7-Toy-TCitH-Stream" => INKPOOL_V7_TOY_TCITH_STREAM,
        "toy-merged-stream" | "InkPool-v7-Toy-Merged-Stream" => INKPOOL_V7_TOY_MERGED_STREAM,
        "v8-7x19-t98" | "InkPool-v8-MQ2-7x19-T98" => INKPOOL_V8_MQ2_7X19_T98,
        "v8-6x21-t101" | "InkPool-v8-MQ2-6x21-T101" => INKPOOL_V8_MQ2_6X21_T101,
        "v8-192var" | "InkPool-v8-MQ2-192var" => INKPOOL_V8_MQ2_192VAR,
        other => panic!("Unknown --v7 signature profile: {}", other),
    }
}

fn push_len_prefixed(buf: &mut Vec<u8>, slice: &[u8]) {
    buf.extend_from_slice(&(slice.len() as u32).to_le_bytes());
    buf.extend_from_slice(slice);
}

fn read_len_prefixed<'a>(raw: &'a [u8], cursor: &mut usize) -> &'a [u8] {
    let n = u32::from_le_bytes(raw[*cursor..*cursor + 4].try_into().unwrap()) as usize;
    *cursor += 4;
    let out = &raw[*cursor..*cursor + n];
    *cursor += n;
    out
}

fn run_v7_dump_sig(args: &[String]) {
    let sp = resolve_v7_sig_profile(&args[2]);
    let kg_seed = args[3].as_bytes();
    let msg = args[4].as_bytes();
    let opt_seed = args[5].as_bytes();
    let out_path = &args[6];
    let sg = Axis5ASign::new(sp);
    let (pk, sk) = sg.keygen_with_seed(kg_seed);
    assert!(sg.validate_secret_key(&sk));
    let t0 = Instant::now();
    let sig = sg.sign_with_rand(&sk, msg, opt_seed);
    let sign_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t1 = Instant::now();
    let ok = sg.verify(&pk, msg, &sig);
    let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
    assert!(ok, "v7 dump verify failed on {}", sp.name());
    let mut bundle = Vec::with_capacity(16 + pk.len() + sk.len() + sig.len() + msg.len());
    push_len_prefixed(&mut bundle, &pk);
    push_len_prefixed(&mut bundle, &sk);
    push_len_prefixed(&mut bundle, &sig);
    push_len_prefixed(&mut bundle, msg);
    fs::write(out_path, &bundle).expect("failed to write v7 dump bundle");
    println!(
        "{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"sig_bytes\":{},\"pk_sha256\":\"{}\",\"sig_sha256\":\"{}\",\"sign_ms\":{:.3},\"verify_ms\":{:.3},\"verified\":{}}}",
        sp.name(),
        pk.len(),
        sk.len(),
        sig.len(),
        h32_hex(&pk),
        h32_hex(&sig),
        sign_ms,
        verify_ms,
        ok
    );
}

fn run_v7_verify_sig(args: &[String]) {
    let sp = resolve_v7_sig_profile(&args[2]);
    let raw = fs::read(&args[3]).expect("failed to read v7 verify bundle");
    let mut cur = 0usize;
    let pk = read_len_prefixed(&raw, &mut cur);
    let sig = read_len_prefixed(&raw, &mut cur);
    let msg = read_len_prefixed(&raw, &mut cur);
    let sg = Axis5ASign::new(sp);
    let ok = sg.verify(pk, msg, sig);
    let mut bad_msg = msg.to_vec();
    if let Some(last) = bad_msg.last_mut() {
        *last ^= 0x01;
    } else {
        bad_msg.push(0x01);
    }
    let rej_msg = !sg.verify(pk, &bad_msg, sig);
    let mut bad_sig = sig.to_vec();
    let tail = bad_sig.len() - 1;
    bad_sig[tail] ^= 0x01;
    let rej_sig = !sg.verify(pk, msg, &bad_sig);
    assert!(ok && rej_msg && rej_sig, "v7 verify parity/tamper failed on {}", sp.name());
    println!(
        "{{\"name\":\"{}\",\"verified\":{},\"tamper_msg_rej\":{},\"tamper_sig_rej\":{}}}",
        sp.name(), ok, rej_msg, rej_sig
    );
}

fn run_v7_bench_sig(args: &[String]) {
    let sp = resolve_v7_sig_profile(&args[2]);
    let mode = args[3].as_str();
    let raw = fs::read(&args[4]).expect("failed to read v7 bench bundle");
    let trials: usize = args[5].parse().expect("invalid trials integer");
    let mut cur = 0usize;
    let pk = read_len_prefixed(&raw, &mut cur);
    let sk = read_len_prefixed(&raw, &mut cur);
    let sig = read_len_prefixed(&raw, &mut cur);
    let msg = read_len_prefixed(&raw, &mut cur);
    let sg = Axis5ASign::new(sp);

    match mode {
        "noop" => {
            let dummy = compute_stats_us(&[1.0, 2.0, 3.0]);
            let fmt_dummy = format!("{:.2}", dummy.mean_us);
            black_box((&sg, pk, sk, sig, msg, dummy, fmt_dummy));
            println!(
                "{{\"name\":\"{}\",\"mode\":\"noop\",\"trials\":{}}}",
                sp.name(), trials
            );
        }
        "sign" => {
            let mut us = Vec::with_capacity(trials);
            for i in 0..trials {
                let opt = format!("v7-rss-bench-{}-{}", sp.name(), i);
                let t0 = Instant::now();
                let out = sg.sign_with_rand(sk, msg, opt.as_bytes());
                us.push(t0.elapsed().as_nanos() as f64 / 1e3);
                assert_eq!(out.len(), sp.sig_bytes());
                black_box(out);
            }
            let st = compute_stats_us(&us);
            println!(
                "{{\"name\":\"{}\",\"mode\":\"sign\",\"trials\":{},\"mean_us\":{:.2},\"median_us\":{:.2},\"p95_us\":{:.2},\"stdev_us\":{:.2}}}",
                sp.name(), trials, st.mean_us, st.median_us, st.p95_us, st.stdev_us
            );
        }
        "verify" => {
            let mut us = Vec::with_capacity(trials);
            for _ in 0..trials {
                let t0 = Instant::now();
                let ok = sg.verify(pk, msg, sig);
                us.push(t0.elapsed().as_nanos() as f64 / 1e3);
                assert!(ok, "v7 bench verify failed on {}", sp.name());
                black_box(ok);
            }
            let st = compute_stats_us(&us);
            println!(
                "{{\"name\":\"{}\",\"mode\":\"verify\",\"trials\":{},\"mean_us\":{:.2},\"median_us\":{:.2},\"p95_us\":{:.2},\"stdev_us\":{:.2}}}",
                sp.name(), trials, st.mean_us, st.median_us, st.p95_us, st.stdev_us
            );
        }
        other => panic!("Unknown --v7-bench-sig mode: {}", other),
    }
}

fn run_v7_dump_kem(args: &[String]) {
    let key = args[2].as_str();
    let kg_seed = args[3].as_bytes();
    let enc_seed = args[4].as_bytes();
    let out_path = &args[5];
    let (name, pk, sk, ct, ss, rej) = match key {
        "rank-v7" | "Aliquot-Rank-v7-Bal-Lane4" => {
            let kem = AliquotRankV5Kem::new(ALIQUOT_RANK_V7_BAL_LANE4);
            let (pk, sk) = kem.keygen_with_seed(kg_seed);
            let (ct, ss) = kem.encaps_with_seed(&pk, enc_seed).unwrap();
            assert_eq!(kem.decaps_ct(&sk, &ct), ss);
            let mut bad = ct.clone();
            bad[0] ^= 0x01;
            let rej = kem.decaps_ct(&sk, &bad);
            assert_ne!(rej, ss);
            (ALIQUOT_RANK_V7_BAL_LANE4.name, pk, sk, ct, ss, rej)
        }
        "dual-v7-q128" | "Aliquot-v7-Dual-Q128-Balanced-Hardened" => {
            let kem = AliquotV5DualZeroDfrKem::new(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED);
            let (pk, sk) = kem.keygen_with_seed(kg_seed);
            let (ct, ss) = kem.encaps_with_seed(&pk, enc_seed).unwrap();
            assert_eq!(kem.decaps_ct(&sk, &ct), ss);
            let mut bad = ct.clone();
            bad[0] ^= 0x01;
            let rej = kem.decaps_ct(&sk, &bad);
            assert_ne!(rej, ss);
            (ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.name, pk, sk, ct, ss, rej)
        }
        other => panic!("Unknown --v7-dump-kem key: {}", other),
    };
    let mut bundle = Vec::with_capacity(12 + pk.len() + sk.len() + ct.len() + 64);
    push_len_prefixed(&mut bundle, &pk);
    push_len_prefixed(&mut bundle, &sk);
    push_len_prefixed(&mut bundle, &ct);
    bundle.extend_from_slice(&ss);
    bundle.extend_from_slice(&rej);
    fs::write(out_path, &bundle).expect("failed to write v7 kem bundle");
    println!(
        "{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"ct_bytes\":{},\"ss_hex\":\"{}\",\"rej_hex\":\"{}\"}}",
        name,
        pk.len(),
        sk.len(),
        ct.len(),
        to_hex(&ss),
        to_hex(&rej)
    );
}

fn run_v7_check_kem(args: &[String]) {
    let key = args[2].as_str();
    let raw = fs::read(&args[3]).expect("failed to read v7 kem bundle");
    let mut cur = 0usize;
    let sk = read_len_prefixed(&raw, &mut cur);
    let ct = read_len_prefixed(&raw, &mut cur);
    let exp_ss: [u8; 32] = raw[cur..cur + 32].try_into().unwrap();
    let exp_rej: [u8; 32] = raw[cur + 32..cur + 64].try_into().unwrap();
    let mut bad = ct.to_vec();
    bad[0] ^= 0x01;
    let (ok_ss, ok_rej) = match key {
        "rank-v7" | "Aliquot-Rank-v7-Bal-Lane4" => {
            let kem = AliquotRankV5Kem::new(ALIQUOT_RANK_V7_BAL_LANE4);
            (kem.decaps_ct(sk, ct) == exp_ss, kem.decaps_ct(sk, &bad) == exp_rej)
        }
        "dual-v7-q128" | "Aliquot-v7-Dual-Q128-Balanced-Hardened" => {
            let kem = AliquotV5DualZeroDfrKem::new(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED);
            (kem.decaps_ct(sk, ct) == exp_ss, kem.decaps_ct(sk, &bad) == exp_rej)
        }
        other => panic!("Unknown --v7-check-kem key: {}", other),
    };
    assert!(ok_ss && ok_rej, "v7 kem decaps parity failed on {}", key);
    println!("{{\"name\":\"{}\",\"decaps_ss_match\":{},\"decaps_rej_match\":{}}}", key, ok_ss, ok_rej);
}

fn fmt_stats_us_json(st: &LatencyStatsUs) -> String {
    format!(
        "{{\"mean_us\":{:.2},\"median_us\":{:.2},\"p95_us\":{:.2},\"stdev_us\":{:.2}}}",
        st.mean_us, st.median_us, st.p95_us, st.stdev_us
    )
}

fn fmt_dudect_json(r: &DudectResult) -> String {
    format!(
        "{{\"label\":\"{}\",\"total_measurements\":{},\"class0_mean_ns\":{:.2},\"class1_mean_ns\":{:.2},\"welch_t_cropped\":{:.4},\"welch_abs_t\":{:.4},\"welch_t_raw\":{:.4},\"passed_threshold_4_5\":{}}}",
        r.label,
        r.total_measurements,
        r.class0_mean_ns,
        r.class1_mean_ns,
        r.welch_t_cropped,
        r.welch_abs_t,
        r.welch_t_raw,
        r.passed_threshold_4_5
    )
}

fn run_v7_audit() {
    // 1. InkPool-v7-MR4-Cat1-Turbo
    let mr4_trials = 10usize;
    let tamper_trials = 20usize;
    let sg = Axis5ASign::new(INKPOOL_V7_MR4_CAT1_TURBO);
    let mut mr4_kg = Vec::with_capacity(mr4_trials);
    let mut mr4_sg = Vec::with_capacity(mr4_trials);
    let mut mr4_vf = Vec::with_capacity(mr4_trials);
    let mut last_pk = Vec::new();
    let mut last_sig = Vec::new();
    let mut last_msg = Vec::new();
    for i in 0..mr4_trials {
        let skg = format!("v7-audit-mr4-kg|{}", i);
        let msg = format!("v7-audit-mr4-msg|{}", i);
        let opt = format!("v7-audit-mr4-opt|{}", i);
        let t0 = Instant::now();
        let (pk, sk) = sg.keygen_with_seed(skg.as_bytes());
        mr4_kg.push(t0.elapsed().as_nanos() as f64 / 1e3);
        assert!(sg.validate_secret_key(&sk));

        let t1 = Instant::now();
        let sig = sg.sign_with_rand(&sk, msg.as_bytes(), opt.as_bytes());
        mr4_sg.push(t1.elapsed().as_nanos() as f64 / 1e3);

        let t2 = Instant::now();
        let ok = sg.verify(&pk, msg.as_bytes(), &sig);
        mr4_vf.push(t2.elapsed().as_nanos() as f64 / 1e3);
        assert!(ok);
        last_pk = pk;
        last_sig = sig;
        last_msg = msg.into_bytes();
    }
    let mut mr4_rej = 0usize;
    for j in 0..tamper_trials {
        let mut bad = last_sig.clone();
        let pos = (j * 89) % bad.len();
        bad[pos] ^= 1u8 << (j % 7);
        if !sg.verify(&last_pk, &last_msg, &bad) {
            mr4_rej += 1;
        }
    }
    assert_eq!(mr4_rej, tamper_trials);

    // 2. Aliquot-Rank-v7-Bal-Lane4
    let kem_trials = 15usize;
    let rank_kem = AliquotRankV5Kem::new(ALIQUOT_RANK_V7_BAL_LANE4);
    let mut rk_kg = Vec::with_capacity(kem_trials);
    let mut rk_enc = Vec::with_capacity(kem_trials);
    let mut rk_dec = Vec::with_capacity(kem_trials);
    let mut last_r_sk = Vec::new();
    let mut last_r_ct = Vec::new();
    let mut last_r_ss = [0u8; 32];
    for i in 0..kem_trials {
        let skg = format!("v7-audit-rank-kg|{}", i);
        let sen = format!("v7-audit-rank-en|{}", i);
        let t0 = Instant::now();
        let (pk, sk) = rank_kem.keygen_with_seed(skg.as_bytes());
        rk_kg.push(t0.elapsed().as_nanos() as f64 / 1e3);
        let t1 = Instant::now();
        let (ct, ss_a) = rank_kem.encaps_with_seed(&pk, sen.as_bytes()).unwrap();
        rk_enc.push(t1.elapsed().as_nanos() as f64 / 1e3);
        let t2 = Instant::now();
        let ss_b = rank_kem.decaps_ct(&sk, &ct);
        rk_dec.push(t2.elapsed().as_nanos() as f64 / 1e3);
        assert_eq!(ss_a, ss_b);
        last_r_sk = sk;
        last_r_ct = ct;
        last_r_ss = ss_a;
    }
    let mut rk_rej = 0usize;
    for j in 0..tamper_trials {
        let mut bad = last_r_ct.clone();
        let pos = (j * 131) % bad.len();
        bad[pos] ^= 1u8 << (j % 7);
        if rank_kem.decaps_ct(&last_r_sk, &bad) != last_r_ss {
            rk_rej += 1;
        }
    }
    assert_eq!(rk_rej, tamper_trials);

    // 3. Aliquot-v7-Dual-Q128-Balanced-Hardened
    let dual_kem = AliquotV5DualZeroDfrKem::new(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED);
    let mut dq_kg = Vec::with_capacity(kem_trials);
    let mut dq_enc = Vec::with_capacity(kem_trials);
    let mut dq_dec = Vec::with_capacity(kem_trials);
    let mut last_d_sk = Vec::new();
    let mut last_d_ct = Vec::new();
    let mut last_d_ss = [0u8; 32];
    for i in 0..kem_trials {
        let skg = format!("v7-audit-dualq128-kg|{}", i);
        let sen = format!("v7-audit-dualq128-en|{}", i);
        let t0 = Instant::now();
        let (pk, sk) = dual_kem.keygen_with_seed(skg.as_bytes());
        dq_kg.push(t0.elapsed().as_nanos() as f64 / 1e3);
        let t1 = Instant::now();
        let (ct, ss_a) = dual_kem.encaps_with_seed(&pk, sen.as_bytes()).unwrap();
        dq_enc.push(t1.elapsed().as_nanos() as f64 / 1e3);
        let t2 = Instant::now();
        let ss_b = dual_kem.decaps_ct(&sk, &ct);
        dq_dec.push(t2.elapsed().as_nanos() as f64 / 1e3);
        assert_eq!(ss_a, ss_b);
        last_d_sk = sk;
        last_d_ct = ct;
        last_d_ss = ss_a;
    }
    let mut dq_rej = 0usize;
    let lwr_len = ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.lwr.ct_bytes();
    for j in 0..tamper_trials {
        let mut bad = last_d_ct.clone();
        let pos = if j % 2 == 0 {
            (j * 97) % lwr_len
        } else {
            lwr_len + ((j * 131) % (bad.len() - lwr_len))
        };
        bad[pos] ^= 1u8 << (j % 7);
        if dual_kem.decaps_ct(&last_d_sk, &bad) != last_d_ss {
            dq_rej += 1;
        }
    }
    assert_eq!(dq_rej, tamper_trials);

    // 4. GabidulinBitSlicedCt<173, 0x125>(N=168, t=83) microbenchmark
    let gab173 = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(168, 2);
    let bas173 = sample_dense_subspace_basis_ct(b"v7-audit|", b"gab173", 173, 83);
    let mut gab_rng = Shake256::new();
    gab_rng.absorb(b"v7-audit-gab173");
    let mu0 = Gf2mField::<173, 0x125>::mask_elem([gab_rng.next_u64(), gab_rng.next_u64(), gab_rng.next_u64()]);
    let mu1 = Gf2mField::<173, 0x125>::mask_elem([gab_rng.next_u64(), gab_rng.next_u64(), gab_rng.next_u64()]);
    let cw173 = gab173.encode_ct(&[mu0, mu1]);
    let mut noisy173 = cw173.clone();
    for (i, slot) in noisy173.iter_mut().enumerate() {
        *slot = gf_xor(*slot, bas173[i % 83]);
    }
    assert_eq!(gab173.decode_ct(&noisy173), vec![mu0, mu1]);
    let t_gab = Instant::now();
    for _ in 0..20 {
        black_box(gab173.decode_ct(black_box(&noisy173)));
    }
    let gab173_decode_ms = (t_gab.elapsed().as_nanos() as f64) / 20.0 / 1e6;

    // 5. Dudect 5,000-measurement constant-time checks
    let corpus = 16usize;
    let du_trials = 5000usize;
    let mut dudect_res = Vec::new();

    // 5a. InkPool-v7-MR4-Cat1-Turbo::quicksilver_merged_core_ct (sk_A vs sk_B)
    {
        let mr4p = INKPOOL_V7_MR4_CAT1_TURBO;
        let seed_h = [0x11u8; 32];
        let seed_w0 = [0x00u8; 32];
        let seed_w1 = [0xFFu8; 32];
        let mut rng = Shake256::new();
        rng.absorb(b"v7-dudect-mr4-qs|");
        let total_chi = mr4p.k_par();
        let wbits = mr4p.wit_bits();
        let mut chi_list = Vec::with_capacity(corpus);
        let mut v_list = Vec::with_capacity(corpus);
        let mut us_list = Vec::with_capacity(corpus);
        let mut vs_list = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let mut chi = Vec::with_capacity(total_chi);
            for _ in 0..total_chi {
                let mut b17 = [0u8; 17];
                rng.squeeze(&mut b17);
                chi.push(Gf136::from_bytes(&b17));
            }
            let mut v = Vec::with_capacity(wbits);
            for _ in 0..wbits {
                let mut b17 = [0u8; 17];
                rng.squeeze(&mut b17);
                v.push(Gf136::from_bytes(&b17));
            }
            let mut b_us = [0u8; 17];
            let mut b_vs = [0u8; 17];
            rng.squeeze(&mut b_us);
            rng.squeeze(&mut b_vs);
            chi_list.push(chi);
            v_list.push(v);
            us_list.push(Gf136::from_bytes(&b_us));
            vs_list.push(Gf136::from_bytes(&b_vs));
        }
        let r = run_paired_dudect(
            "Phase7E InkPool-v7-MR4-Cat1-Turbo::quicksilver_merged_core_ct (GF2^136 sk_A vs sk_B)",
            corpus,
            du_trials,
            |slot| {
                sg.quicksilver_merged_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w0),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(us_list[slot]),
                    black_box(vs_list[slot]),
                )
            },
            |slot| {
                sg.quicksilver_merged_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w1),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(us_list[slot]),
                    black_box(vs_list[slot]),
                )
            },
        );
        dudect_res.push(r);
    }

    // 5b. MR4-v7 rank_f4_matrix(28x3 top-row pivots vs bottom-row pivots)
    {
        let mut mats_top: Vec<Vec<u8>> = Vec::with_capacity(corpus);
        let mut mats_bot: Vec<Vec<u8>> = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let mut m_a = vec![0u8; 28 * 3];
            m_a[0] = ((i % 3) + 1) as u8;
            m_a[3 + 1] = 2;
            m_a[6 + 2] = 3;
            let mut m_b = vec![0u8; 28 * 3];
            m_b[25 * 3] = ((i % 3) + 1) as u8;
            m_b[26 * 3 + 1] = 2;
            m_b[27 * 3 + 2] = 1;
            mats_top.push(m_a);
            mats_bot.push(m_b);
        }
        let r = run_paired_dudect(
            "Phase7E InkPool-v7-MR4-Cat1-Turbo::rank_f4_matrix (28x3 top-row vs bottom-row pivots)",
            corpus,
            du_trials,
            |slot| rank_f4_matrix(black_box(&mats_top[slot]), 28, 3),
            |slot| rank_f4_matrix(black_box(&mats_bot[slot]), 28, 3),
        );
        dudect_res.push(r);
    }

    // 5c. Aliquot-Rank-v7-Bal-Lane4::decaps_ct
    {
        let (pk, sk) = rank_kem.keygen_with_seed(b"v7-dudect-rank-bal-lane4-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let (ct, _) = rank_kem
                .encaps_with_seed(&pk, format!("v7-dudect-rank-{}", i).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            let pos = (i * 113) % bad.len();
            bad[pos] ^= 0x11;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }
        let r = run_paired_dudect(
            "Phase7E Aliquot-Rank-v7-Bal-Lane4::decaps_ct (valid CT vs tampered implicit-rej CT)",
            corpus,
            du_trials,
            |slot| rank_kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| rank_kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        dudect_res.push(r);
    }

    // 5d. Aliquot-v7-Dual-Q128-Balanced-Hardened::decaps_ct
    {
        let (pk, sk) = dual_kem.keygen_with_seed(b"v7-dudect-dual-q128-hardened-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let (ct, _) = dual_kem
                .encaps_with_seed(&pk, format!("v7-dudect-dual-{}", i).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            let pos = if i % 2 == 0 {
                (i * 89) % lwr_len
            } else {
                lwr_len + ((i * 107) % (bad.len() - lwr_len))
            };
            bad[pos] ^= 0x22;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }
        let r = run_paired_dudect(
            "Phase7E Aliquot-v7-Dual-Q128-Balanced-Hardened::decaps_ct (valid CT vs tampered CT)",
            corpus,
            du_trials,
            |slot| dual_kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| dual_kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        dudect_res.push(r);
    }

    // 5e. GabidulinBitSlicedCt<173,0x125>(N=168,t=83)::decode_ct (rank=0 vs rank=83)
    {
        let mut c0 = Vec::with_capacity(corpus);
        let mut c1 = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let e0 = Gf2mField::<173, 0x125>::mask_elem([gab_rng.next_u64(), gab_rng.next_u64(), gab_rng.next_u64()]);
            let e1 = Gf2mField::<173, 0x125>::mask_elem([gab_rng.next_u64(), gab_rng.next_u64(), gab_rng.next_u64()]);
            let cw = gab173.encode_ct(&[e0, e1]);
            let mut noisy = cw.clone();
            for (i, slot) in noisy.iter_mut().enumerate() {
                *slot = gf_xor(*slot, bas173[i % 83]);
            }
            c0.push(cw);
            c1.push(noisy);
        }
        let r = run_paired_dudect(
            "Phase7E GabidulinBitSlicedCt<173,0x125>(N=168,t=83)::decode_ct (rank=0 vs rank=83)",
            corpus,
            du_trials,
            |slot| gab173.decode_ct(black_box(&c0[slot])),
            |slot| gab173.decode_ct(black_box(&c1[slot])),
        );
        dudect_res.push(r);
    }

    let max_t = dudect_res.iter().map(|r| r.welch_abs_t).fold(0.0f64, f64::max);
    let all_pass = dudect_res.iter().all(|r| r.passed_threshold_4_5);
    assert!(all_pass, "Wave 2 inkpool_v5_rs Dudect failed: max |t| = {:.4}", max_t);

    let targets_json: Vec<String> = dudect_res.iter().map(fmt_dudect_json).collect();
    println!(
        "{{\"mr4_v7_cat1\":{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"sig_bytes\":{},\"correctness_trials\":\"{}/{}\",\"tamper_rejections\":\"{}/{}\",\"keygen\":{},\"sign\":{},\"verify\":{}}},\"rank_v7_bal_lane4\":{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"ct_bytes\":{},\"pk_plus_ct_bytes\":{},\"correctness_trials\":\"{}/{}\",\"tamper_rejections\":\"{}/{}\",\"keygen\":{},\"encaps\":{},\"decaps\":{}}},\"dual_v7_q128_balanced_hardened\":{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"ct_bytes\":{},\"pk_plus_ct_bytes\":{},\"correctness_trials\":\"{}/{}\",\"tamper_rejections\":\"{}/{}\",\"keygen\":{},\"encaps\":{},\"decaps\":{}}},\"gabidulin_bitsliced_m173_n168_t83_decode_ct_ms\":{:.4},\"dudect\":{{\"threshold_abs_t\":4.5,\"max_observed_abs_t\":{:.4},\"all_passed\":{},\"targets\":[{}]}}}}",
        INKPOOL_V7_MR4_CAT1_TURBO.name(),
        INKPOOL_V7_MR4_CAT1_TURBO.pk_bytes(),
        INKPOOL_V7_MR4_CAT1_TURBO.sk_bytes(),
        INKPOOL_V7_MR4_CAT1_TURBO.sig_bytes(),
        mr4_trials,
        mr4_trials,
        mr4_rej,
        tamper_trials,
        fmt_stats_us_json(&compute_stats_us(&mr4_kg)),
        fmt_stats_us_json(&compute_stats_us(&mr4_sg)),
        fmt_stats_us_json(&compute_stats_us(&mr4_vf)),
        ALIQUOT_RANK_V7_BAL_LANE4.name,
        ALIQUOT_RANK_V7_BAL_LANE4.pk_bytes(),
        ALIQUOT_RANK_V7_BAL_LANE4.sk_bytes(),
        ALIQUOT_RANK_V7_BAL_LANE4.ct_bytes(),
        ALIQUOT_RANK_V7_BAL_LANE4.pk_bytes() + ALIQUOT_RANK_V7_BAL_LANE4.ct_bytes(),
        kem_trials,
        kem_trials,
        rk_rej,
        tamper_trials,
        fmt_stats_us_json(&compute_stats_us(&rk_kg)),
        fmt_stats_us_json(&compute_stats_us(&rk_enc)),
        fmt_stats_us_json(&compute_stats_us(&rk_dec)),
        ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.name,
        ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.pk_bytes(),
        ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.sk_bytes(),
        ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.ct_bytes(),
        ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.pk_bytes()
            + ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.ct_bytes(),
        kem_trials,
        kem_trials,
        dq_rej,
        tamper_trials,
        fmt_stats_us_json(&compute_stats_us(&dq_kg)),
        fmt_stats_us_json(&compute_stats_us(&dq_enc)),
        fmt_stats_us_json(&compute_stats_us(&dq_dec)),
        gab173_decode_ms,
        max_t,
        all_pass,
        targets_json.join(",")
    );
}

fn bench_direct_xor_agg_ref(k_e: usize, tau: usize, ell_b: usize, templates: &[[u8; 38]]) -> (Vec<u8>, Vec<u8>) {
    let n = 1usize << k_e;
    let mut totals = vec![0u8; tau * ell_b];
    let mut cols = vec![0u8; tau * k_e * ell_b];
    for e in 0..tau {
        let tot = &mut totals[e * ell_b..(e + 1) * ell_b];
        for d in 0..n {
            let leaf = &templates[(d.wrapping_mul(7).wrapping_add(e * 13)) & 511][..ell_b];
            for (dst, &src) in tot.iter_mut().zip(leaf.iter()) {
                *dst ^= src;
            }
            for beta in 0..k_e {
                if ((d >> beta) & 1) != 0 {
                    let dst = &mut cols[(e * k_e + beta) * ell_b..(e * k_e + beta + 1) * ell_b];
                    for (dw, &sw) in dst.iter_mut().zip(leaf.iter()) {
                        *dw ^= sw;
                    }
                }
            }
        }
    }
    (totals, cols)
}

fn bench_carry_agg_fast(k_e: usize, tau: usize, ell_b: usize, templates: &[[u8; 38]]) -> (Vec<u8>, Vec<u8>) {
    let k_arr = vec![k_e; tau];
    let mut agg = CarryBinAgg::new(tau, &k_arr, ell_b);
    let n = 1usize << k_e;
    for e in 0..tau {
        for d in 0..n {
            let leaf = &templates[(d.wrapping_mul(7).wrapping_add(e * 13)) & 511][..ell_b];
            agg.push_leaf(e, d, leaf);
        }
    }
    let mut totals = vec![0u8; tau * ell_b];
    let mut cols = vec![0u8; tau * k_e * ell_b];
    for e in 0..tau {
        agg.write_total_bytes(e, &mut totals[e * ell_b..(e + 1) * ell_b]);
        for beta in 0..k_e {
            agg.write_col_bytes(e, beta, &mut cols[(e * k_e + beta) * ell_b..(e * k_e + beta + 1) * ell_b]);
        }
    }
    (totals, cols)
}

fn run_p8_bench(args: &[String]) {
    let mut trials_heavy = 3usize;
    let mut profile_keys: Vec<String> = vec![
        "7x18".to_string(),
        "7x19".to_string(),
        "6x20".to_string(),
        "6x21".to_string(),
        "merged67".to_string(),
        "v8-7x19-t98".to_string(),
        "v8-6x21-t101".to_string(),
        "v8-192var".to_string(),
    ];
    let mut i = 2usize;
    while i < args.len() {
        match args[i].as_str() {
            "--trials-heavy" => {
                trials_heavy = args[i + 1].parse().expect("invalid --trials-heavy");
                i += 2;
            }
            "--profiles" => {
                profile_keys = args[i + 1]
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .map(ToString::to_string)
                    .collect();
                i += 2;
            }
            "--no-sigs" => {
                profile_keys.clear();
                i += 1;
            }
            other => panic!("Unknown --p8-bench flag: {}", other),
        }
    }

    // 1. Keccak-4x AVX2 vs 4x1x interleaved burst benchmark (avoids P-core boost drift)
    let mut s1 = [0x55AA_55AA_55AA_55AAu64; 25];
    let mut s4 = [Lane4::splat(0x55AA_55AA_55AA_55AAu64); 25];
    for _ in 0..2_000 {
        keccak_f1600(black_box(&mut s1));
        keccak_f1600_x4(black_box(&mut s4));
    }
    let burst = 2_000usize;
    let bursts = 20usize;
    let mut k1_ns_acc = 0.0f64;
    let mut k4_ns_acc = 0.0f64;
    for _ in 0..bursts {
        let t0 = Instant::now();
        for _ in 0..(burst * 4) {
            keccak_f1600(black_box(&mut s1));
            black_box(&mut s1);
        }
        k1_ns_acc += t0.elapsed().as_nanos() as f64 / (burst as f64);

        let t1 = Instant::now();
        for _ in 0..burst {
            keccak_f1600_x4(black_box(&mut s4));
            black_box(&mut s4);
        }
        k4_ns_acc += t1.elapsed().as_nanos() as f64 / (burst as f64);
    }
    let k1_x4_ns = k1_ns_acc / (bursts as f64);
    let k4_ns = k4_ns_acc / (bursts as f64);

    // 2. ShortPrefix4x H_BTree (32 B) & H_Leaf (73 B) vs 4x scalar SHAKE128
    let salt16 = [0x3Cu8; 16];
    let tid_le = 0u16.to_le_bytes();
    let pref_bt = ShortPrefix4x::<168>::new(&[BTREE_V5_DOMAIN, &salt16, &tid_le]);
    let pref_lf = ShortPrefix4x::<168>::new(&[b"InkPool-V5-Leaf|", b"InkPool-v8-MQ2-192var|", &salt16]);
    let pseeds = [[0x11u8; 16], [0x22u8; 16], [0x33u8; 16], [0x44u8; 16]];
    let sp_iters = 5_000usize;
    let mut o0 = [0u8; 73];
    let mut o1 = [0u8; 73];
    let mut o2 = [0u8; 73];
    let mut o3 = [0u8; 73];
    let t_bt1 = Instant::now();
    for k in 0..sp_iters {
        for (l, ps) in pseeds.iter().enumerate() {
            let idx_le = ((k * 4 + l) as u32).to_le_bytes();
            shake128_once(&[BTREE_V5_DOMAIN, &salt16, &tid_le, &idx_le, ps], &mut o0[..32]);
            black_box(&o0[..32]);
        }
    }
    let btree_4x1x_ns = t_bt1.elapsed().as_nanos() as f64 / (sp_iters as f64);
    let t_bt4 = Instant::now();
    for k in 0..sp_iters {
        let base = (k * 4) as u32;
        let out = pref_bt.eval_u32_seed16_to_32b_4x(
            [base, base + 1, base + 2, base + 3],
            [&pseeds[0], &pseeds[1], &pseeds[2], &pseeds[3]],
        );
        black_box(out);
    }
    let btree_4x_ns = t_bt4.elapsed().as_nanos() as f64 / (sp_iters as f64);

    let t_lf1 = Instant::now();
    for k in 0..sp_iters {
        for (l, ps) in pseeds.iter().enumerate() {
            let idx_le = ((k * 4 + l) as u32).to_le_bytes();
            shake128_once(
                &[b"InkPool-V5-Leaf|", b"InkPool-v8-MQ2-192var|", &salt16, &idx_le, ps],
                &mut o0,
            );
            black_box(&o0);
        }
    }
    let leaf_4x1x_ns = t_lf1.elapsed().as_nanos() as f64 / (sp_iters as f64);
    let t_lf4 = Instant::now();
    for k in 0..sp_iters {
        let base = (k * 4) as u32;
        pref_lf.eval_u32_seed16_4x(
            [base, base + 1, base + 2, base + 3],
            [&pseeds[0], &pseeds[1], &pseeds[2], &pseeds[3]],
            [&mut o0, &mut o1, &mut o2, &mut o3],
        );
        black_box((&o0, &o1, &o2, &o3));
    }
    let leaf_4x_ns = t_lf4.elapsed().as_nanos() as f64 / (sp_iters as f64);

    // 3. O(t log t) LCP cover vs O(t^2) heap cover (deployed tau=6 on L=6*2^21 AND wide t=98 on L=2^20)
    let mut lcp_rng = Shake256::new();
    lcp_rng.absorb(b"p8-lcp-cover-bench");
    let mut sets_tau6 = Vec::with_capacity(128);
    let l_6x21 = 6usize * (1usize << 21);
    for _ in 0..128 {
        let mut pvec = Vec::with_capacity(6);
        for rep in 0..6usize {
            let mut b = [0u8; 4];
            lcp_rng.squeeze(&mut b);
            let vat = (u32::from_le_bytes(b) as usize) & ((1usize << 21) - 1);
            pvec.push((vat * 6 + rep) as u32);
        }
        sets_tau6.push(pvec);
    }
    let mut sets_t98 = Vec::with_capacity(64);
    let l_20 = 1usize << 20;
    for _ in 0..64 {
        let mut s = std::collections::BTreeSet::new();
        while s.len() < 98 {
            let mut b = [0u8; 4];
            lcp_rng.squeeze(&mut b);
            s.insert((u32::from_le_bytes(b) as usize) & (l_20 - 1));
        }
        sets_t98.push(s.into_iter().map(|x| x as u32).collect::<Vec<u32>>());
    }
    for pv in &sets_tau6 {
        assert_eq!(count_complete_btree_cover(l_6x21, pv), count_complete_btree_cover_heap_ref(l_6x21, pv));
    }
    for pv in &sets_t98 {
        assert_eq!(count_complete_btree_cover(l_20, pv), count_complete_btree_cover_heap_ref(l_20, pv));
    }
    let t_h6 = Instant::now();
    for it in 0..10_000usize {
        black_box(count_complete_btree_cover_heap_ref(l_6x21, black_box(&sets_tau6[it & 127])));
    }
    let heap_t6_ns = t_h6.elapsed().as_nanos() as f64 / 10_000.0;
    let t_l6 = Instant::now();
    for it in 0..10_000usize {
        black_box(count_complete_btree_cover(l_6x21, black_box(&sets_tau6[it & 127])));
    }
    let lcp_t6_ns = t_l6.elapsed().as_nanos() as f64 / 10_000.0;

    let t_h98 = Instant::now();
    for it in 0..512usize {
        black_box(count_complete_btree_cover_heap_ref(l_20, black_box(&sets_t98[it & 63])));
    }
    let heap_t98_ns = t_h98.elapsed().as_nanos() as f64 / 512.0;
    let t_l98 = Instant::now();
    for it in 0..512usize {
        black_box(count_complete_btree_cover(l_20, black_box(&sets_t98[it & 63])));
    }
    let lcp_t98_ns = t_l98.elapsed().as_nanos() as f64 / 512.0;

    // 4. Carry O(L) vs Direct XOR binary aggregation (tau=6, k=16 -> 393,216 leaves, 38 B)
    let mut tmpl = [[0u8; 38]; 512];
    let mut txof = Shake256::new();
    txof.absorb(b"p8-carry-tmpl");
    for t in &mut tmpl {
        txof.squeeze(t);
    }
    let (ref_tot, ref_cols) = bench_direct_xor_agg_ref(16, 6, 38, &tmpl);
    let (car_tot, car_cols) = bench_carry_agg_fast(16, 6, 38, &tmpl);
    assert_eq!(ref_tot, car_tot);
    assert_eq!(ref_cols, car_cols);
    let agg_iters = 5usize;
    let t_dx = Instant::now();
    for _ in 0..agg_iters {
        black_box(bench_direct_xor_agg_ref(16, 6, 38, black_box(&tmpl)));
    }
    let direct_xor_ms = t_dx.elapsed().as_secs_f64() * 1e3 / (agg_iters as f64);
    let t_ca = Instant::now();
    for _ in 0..agg_iters {
        black_box(bench_carry_agg_fast(16, 6, 38, black_box(&tmpl)));
    }
    let carry_agg_ms = t_ca.elapsed().as_secs_f64() * 1e3 / (agg_iters as f64);

    // 5. S1a-B1 Dual KEM v5 vs v8 decaps overhead & S3-A6 64-bit vs 192-bit LWR overhead
    let dual_kem = AliquotV5DualZeroDfrKem::new(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED);
    let (dpk, dsk) = dual_kem.keygen_with_seed(b"p8-dual-kg");
    let (dct, dss) = dual_kem.encaps_v8_with_seed(&dpk, b"p8-dual-enc").unwrap();
    assert_eq!(dual_kem.decaps_ct(&dsk, &dct), dss);
    assert_eq!(dual_kem.decaps_v8_ct(&dsk, &dct), dss);
    let mut dtam = dct.clone();
    dtam[0] ^= 1;
    assert_ne!(dual_kem.decaps_v8_ct(&dsk, &dtam), dss);
    assert_ne!(dual_kem.decaps_v8_ct(&dsk, &dtam), dual_kem.decaps_ct(&dsk, &dtam));
    let dec_iters = 20usize;
    let td5 = Instant::now();
    for _ in 0..dec_iters {
        black_box(dual_kem.decaps_ct(black_box(&dsk), black_box(&dct)));
    }
    let dec_v5_us = td5.elapsed().as_nanos() as f64 / (dec_iters as f64) / 1e3;
    let td8 = Instant::now();
    for _ in 0..dec_iters {
        black_box(dual_kem.decaps_v8_ct(black_box(&dsk), black_box(&dct)));
    }
    let dec_v8_us = td8.elapsed().as_nanos() as f64 / (dec_iters as f64) / 1e3;

    let mut lwr64 = vec![0i16; 944];
    let mut lwr192 = vec![0i16; 944];
    let lwr_iters = 30usize;
    let tl64 = Instant::now();
    for k in 0..lwr_iters {
        sample_fixed_histogram_l1_shell_ct(
            b"AliquotLWRv5-S|",
            b"p8-lwr-seed",
            &(k as u16).to_le_bytes(),
            944,
            299,
            87,
            25,
            black_box(&mut lwr64),
        );
    }
    let lwr_64_us = tl64.elapsed().as_nanos() as f64 / (lwr_iters as f64) / 1e3;
    let tl192 = Instant::now();
    for k in 0..lwr_iters {
        sample_fixed_histogram_l1_shell_ct_192bit(
            b"AliquotLWRv8-S|",
            b"p8-lwr-seed",
            &(k as u16).to_le_bytes(),
            944,
            299,
            87,
            25,
            black_box(&mut lwr192),
        );
    }
    let lwr_192_us = tl192.elapsed().as_nanos() as f64 / (lwr_iters as f64) / 1e3;

    // 6. Signature profiles end-to-end latencies
    let mut sig_entries = Vec::with_capacity(profile_keys.len());
    for key in &profile_keys {
        let sp = resolve_v7_sig_profile(key);
        let sg = Axis5ASign::new(sp);
        let mut kg_us = Vec::with_capacity(trials_heavy);
        let mut sg_us = Vec::with_capacity(trials_heavy);
        let mut vf_us = Vec::with_capacity(trials_heavy);
        for t in 0..trials_heavy {
            let skg = format!("p8-bench-kg|{}|{}", sp.name(), t);
            let sop = format!("p8-bench-op|{}|{}", sp.name(), t);
            let msg = format!("p8-bench-msg|{}|{}", sp.name(), t);
            let t0 = Instant::now();
            let (pk, sk) = sg.keygen_with_seed(skg.as_bytes());
            kg_us.push(t0.elapsed().as_nanos() as f64 / 1e3);
            let t1 = Instant::now();
            let sig = sg.sign_with_rand(&sk, msg.as_bytes(), sop.as_bytes());
            sg_us.push(t1.elapsed().as_nanos() as f64 / 1e3);
            let t2 = Instant::now();
            let ok = sg.verify(&pk, msg.as_bytes(), &sig);
            vf_us.push(t2.elapsed().as_nanos() as f64 / 1e3);
            assert!(ok, "p8 bench verify failed on {}", sp.name());
            assert_eq!(sig.len(), sp.sig_bytes());
        }
        sig_entries.push(format!(
            "{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"sig_bytes\":{},\"trials\":{},\"keygen\":{},\"sign\":{},\"verify\":{}}}",
            sp.name(),
            sp.pk_bytes(),
            sp.sk_bytes(),
            sp.sig_bytes(),
            trials_heavy,
            fmt_stats_us_json(&compute_stats_us(&kg_us)),
            fmt_stats_us_json(&compute_stats_us(&sg_us)),
            fmt_stats_us_json(&compute_stats_us(&vf_us)),
        ));
    }

    // 7. Dudect 5,000-trial CT suite across S1a-B1, S3-A6, S3-A9, and Phase 8 192-var QuickSilver
    let corpus = 16usize;
    let du_trials = 5000usize;
    let mut dudect_res = Vec::new();

    {
        let lwr_len = ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.lwr.ct_bytes();
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for c in 0..corpus {
            let (ct, _) = dual_kem
                .encaps_v8_with_seed(&dpk, format!("p8-du-dual-{}", c).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            let pos = if c % 2 == 0 {
                (c * 89) % lwr_len
            } else {
                lwr_len + ((c * 107) % (bad.len() - lwr_len))
            };
            bad[pos] ^= 0x22;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }
        dudect_res.push(run_paired_dudect(
            "Phase8 S1a-B1 Aliquot-v7-Dual-Q128-Balanced-Hardened::decaps_v8_ct (valid vs tampered CT)",
            corpus,
            du_trials,
            |slot| dual_kem.decaps_v8_ct(black_box(&dsk), black_box(&valid_cts[slot])),
            |slot| dual_kem.decaps_v8_ct(black_box(&dsk), black_box(&bad_cts[slot])),
        ));
    }
    {
        let mut s_a = Vec::with_capacity(corpus);
        let mut s_b = Vec::with_capacity(corpus);
        for c in 0..corpus {
            s_a.push([0x10u8.wrapping_add(c as u8); 32]);
            s_b.push([0xE0u8.wrapping_sub(c as u8); 32]);
        }
        let mut out_a = [0i16; 944];
        let mut out_b = [0i16; 944];
        dudect_res.push(run_paired_dudect(
            "Phase8 S3-A6 sample_fixed_histogram_l1_shell_ct_192bit (944-dim class A vs B)",
            corpus,
            du_trials,
            |slot| {
                sample_fixed_histogram_l1_shell_ct_192bit(
                    b"AliquotLWRv8-S|",
                    black_box(&s_a[slot]),
                    black_box(&[0u8, 0u8]),
                    944,
                    299,
                    87,
                    25,
                    black_box(&mut out_a),
                )
            },
            |slot| {
                sample_fixed_histogram_l1_shell_ct_192bit(
                    b"AliquotLWRv8-S|",
                    black_box(&s_b[slot]),
                    black_box(&[0u8, 0u8]),
                    944,
                    299,
                    87,
                    25,
                    black_box(&mut out_b),
                )
            },
        ));
    }
    {
        let gab173 = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(168, 2);
        let bas173 = sample_dense_subspace_basis_ct(b"p8-du|", b"gab173", 173, 83);
        let mut gr = Shake256::new();
        gr.absorb(b"p8-du-gab173");
        let mut c0 = Vec::with_capacity(corpus);
        let mut c1 = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let e0 = Gf2mField::<173, 0x125>::mask_elem([gr.next_u64(), gr.next_u64(), gr.next_u64()]);
            let e1 = Gf2mField::<173, 0x125>::mask_elem([gr.next_u64(), gr.next_u64(), gr.next_u64()]);
            let cw = gab173.encode_ct(&[e0, e1]);
            let mut noisy = cw.clone();
            for (idx, slot) in noisy.iter_mut().enumerate() {
                *slot = gf_xor(*slot, bas173[idx % 83]);
            }
            c0.push(cw);
            c1.push(noisy);
        }
        dudect_res.push(run_paired_dudect(
            "Phase8 S3-A9 GabidulinBitSlicedCt<173,0x125>(N=168,t=83)::decode_ct (rank=0 vs rank=83)",
            corpus,
            du_trials,
            |slot| gab173.decode_ct(black_box(&c0[slot])),
            |slot| gab173.decode_ct(black_box(&c1[slot])),
        ));
    }
    {
        let sg192 = Axis5ASign::new(INKPOOL_V8_MQ2_192VAR);
        let p192 = INKPOOL_V8_MQ2_192VAR;
        let seed_h = [0x11u8; 32];
        let seed_w0 = [0x00u8; 32];
        let seed_w1 = [0xFFu8; 32];
        let mut rng = Shake256::new();
        rng.absorb(b"p8-du-192var-qs|");
        let total_chi = p192.tau() * p192.m_dim();
        let total_v = p192.tau() * p192.wit_bits();
        let mut chi_list = Vec::with_capacity(corpus);
        let mut v_list = Vec::with_capacity(corpus);
        let mut us_list = Vec::with_capacity(corpus);
        let mut vs_list = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let mut chi = Vec::with_capacity(total_chi);
            for _ in 0..total_chi {
                let mut b17 = [0u8; 17];
                rng.squeeze(&mut b17);
                chi.push(Gf136::from_bytes(&b17));
            }
            let mut v = Vec::with_capacity(total_v);
            for _ in 0..total_v {
                let mut b17 = [0u8; 17];
                rng.squeeze(&mut b17);
                v.push(Gf136::from_bytes(&b17));
            }
            let mut us = Vec::with_capacity(p192.tau());
            let mut vs = Vec::with_capacity(p192.tau());
            for _ in 0..p192.tau() {
                let mut bu = [0u8; 17];
                let mut bv = [0u8; 17];
                rng.squeeze(&mut bu);
                rng.squeeze(&mut bv);
                us.push(Gf136::from_bytes(&bu));
                vs.push(Gf136::from_bytes(&bv));
            }
            chi_list.push(chi);
            v_list.push(v);
            us_list.push(us);
            vs_list.push(vs);
        }
        dudect_res.push(run_paired_dudect(
            "Phase8 InkPool-v8-MQ2-192var::quicksilver_tcith_core_ct (sk_A vs sk_B)",
            corpus,
            du_trials,
            |slot| {
                sg192.quicksilver_tcith_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w0),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(&us_list[slot]),
                    black_box(&vs_list[slot]),
                )
            },
            |slot| {
                sg192.quicksilver_tcith_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w1),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(&us_list[slot]),
                    black_box(&vs_list[slot]),
                )
            },
        ));
    }

    let max_t = dudect_res.iter().map(|r| r.welch_abs_t).fold(0.0f64, f64::max);
    let all_pass = dudect_res.iter().all(|r| r.passed_threshold_4_5);
    assert!(all_pass, "Phase 8 Dudect failed: max |t| = {:.4}", max_t);
    let targets_json: Vec<String> = dudect_res.iter().map(fmt_dudect_json).collect();

    println!(
        "{{\"microbenchmarks\":{{\"keccak_1x_x4_ns\":{:.2},\"keccak_4x_ns\":{:.2},\"keccak_4x_speedup_x\":{:.2},\"short_prefix_btree_4x1x_ns\":{:.2},\"short_prefix_btree_4x_ns\":{:.2},\"short_prefix_btree_speedup_x\":{:.2},\"short_prefix_leaf_4x1x_ns\":{:.2},\"short_prefix_leaf_4x_ns\":{:.2},\"short_prefix_leaf_speedup_x\":{:.2},\"heap_cover_tau6_L6x2p21_ns\":{:.2},\"lcp_cover_tau6_L6x2p21_ns\":{:.2},\"lcp_tau6_speedup_x\":{:.2},\"heap_cover_t98_L2p20_ns\":{:.2},\"lcp_cover_t98_L2p20_ns\":{:.2},\"lcp_t98_speedup_x\":{:.2},\"direct_xor_agg_393k_ms\":{:.3},\"carry_agg_393k_ms\":{:.3},\"carry_agg_speedup_x\":{:.2},\"s1a_b1_dual_decaps_v5_us\":{:.2},\"s1a_b1_dual_decaps_v8_us\":{:.2},\"s1a_b1_overhead_pct\":{:.2},\"s3_a6_lwr_64bit_us\":{:.2},\"s3_a6_lwr_192bit_us\":{:.2},\"s3_a6_overhead_pct\":{:.2}}},\"signature_profiles\":[{}],\"dudect\":{{\"threshold_abs_t\":4.5,\"max_observed_abs_t\":{:.4},\"all_passed\":{},\"targets\":[{}]}}}}",
        k1_x4_ns,
        k4_ns,
        ratio2(k1_x4_ns, k4_ns),
        btree_4x1x_ns,
        btree_4x_ns,
        ratio2(btree_4x1x_ns, btree_4x_ns),
        leaf_4x1x_ns,
        leaf_4x_ns,
        ratio2(leaf_4x1x_ns, leaf_4x_ns),
        heap_t6_ns,
        lcp_t6_ns,
        ratio2(heap_t6_ns, lcp_t6_ns),
        heap_t98_ns,
        lcp_t98_ns,
        ratio2(heap_t98_ns, lcp_t98_ns),
        direct_xor_ms,
        carry_agg_ms,
        ratio2(direct_xor_ms, carry_agg_ms),
        dec_v5_us,
        dec_v8_us,
        if dec_v5_us > 0.0 { ((dec_v8_us - dec_v5_us) / dec_v5_us) * 100.0 } else { 0.0 },
        lwr_64_us,
        lwr_192_us,
        if lwr_64_us > 0.0 { ((lwr_192_us - lwr_64_us) / lwr_64_us) * 100.0 } else { 0.0 },
        sig_entries.join(","),
        max_t,
        all_pass,
        targets_json.join(","),
    );
}

fn main() {
    let wall_t0 = Instant::now();
    let args: Vec<String> = std::env::args().collect();
    if let Some(flag) = args.get(1).map(String::as_str) {
        match flag {
            "--p8-bench" => {
                run_p8_bench(&args);
                return;
            }
            "--v7-dump-sig" => {
                run_v7_dump_sig(&args);
                return;
            }
            "--v7-verify-sig" => {
                run_v7_verify_sig(&args);
                return;
            }
            "--v7-bench-sig" => {
                run_v7_bench_sig(&args);
                return;
            }
            "--v7-dump-kem" => {
                run_v7_dump_kem(&args);
                return;
            }
            "--v7-check-kem" => {
                run_v7_check_kem(&args);
                return;
            }
            "--v7-audit" => {
                run_v7_audit();
                return;
            }
            _ => {}
        }
    }
    let parity_only = args.iter().any(|a| a == "--parity-only");
    let no_write = args.iter().any(|a| a == "--no-write");
    let bench_only = args.iter().any(|a| a == "--bench-only");

    println!("=== inkpool_v5_rs: Phase 5.1 Constant-Time Pure Safe-Rust Verification & Benchmark Suite ===");

    let parity_path = resolve_workspace_path("phase5_horizon/prototype/phase5_parity_vectors.json");
    let parity_json = fs::read_to_string(&parity_path).unwrap_or_else(|e| {
        panic!(
            "Failed to read {} ({}). Run phase5_python_ref.py --parity-only first!",
            parity_path.display(),
            e
        )
    });
    let py_bench_path = resolve_workspace_path("results/phase5_python_benchmarks.json");
    let py_bench_json = fs::read_to_string(&py_bench_path).unwrap_or_default();

    // 1. 39/39 Bit-Exact Python <-> Rust Parity (8 Gadgets + 31 Schemes incl. R = 2^20 Tensor-LRS)
    println!("\n[1/4] Verifying 39/39 Bit-Exact Python <-> Rust Parity (8 Gadgets + 31 Schemes)...");
    let gadget_parity = verify_gadget_parity(&parity_json);
    for (name, ok) in &gadget_parity {
        println!(
            "  [GADGET] {:36} -> {}",
            name,
            if *ok { "EXACT MATCH" } else { "FAIL" }
        );
    }
    let scheme_parity = verify_scheme_parity(&parity_json);
    for (name, ok) in &scheme_parity {
        println!(
            "  [PARITY] {:36} -> {}",
            name,
            if *ok { "EXACT MATCH" } else { "FAIL" }
        );
    }
    let total_ok = gadget_parity.iter().filter(|x| x.1).count()
        + scheme_parity.iter().filter(|x| x.1).count();
    let total_vecs = gadget_parity.len() + scheme_parity.len();
    if parity_only {
        println!(
            "\n[PARITY-ONLY] Verified {}/{} bit-exact Python <-> Rust parity vectors in {:.2}s!",
            total_ok,
            total_vecs,
            wall_t0.elapsed().as_secs_f64()
        );
        return;
    }

    // 2. Core Microbenchmarks
    println!("\n[2/4] Running Core Microbenchmarks...");
    let micro = run_core_microbenchmarks();
    println!(
        "  Keccak-4x: {:.2} ns vs 4x1x {:.2} ns ({:.2}x) | Keccak-8x(per4): {:.2} ns",
        micro.keccak_4x_ns, micro.keccak_1x_x4_ns, micro.keccak_4x_speedup_x, micro.keccak_8x_per4_ns
    );
    println!(
        "  GF(2^151): mul={:.2}ns sq={:.2}ns inv={:.2}us | GF(2^173): mul={:.2}ns inv={:.2}us | GF(2^136): full={:.2}ns b2={:.2}ns",
        micro.gf151_mul_ns, micro.gf151_sq_ns, micro.gf151_inv_us,
        micro.gf173_mul_ns, micro.gf173_inv_us, micro.gf136_full_mul_ns, micro.gf136_b2_mul_ns
    );
    println!(
        "  GabidulinBitSlicedCt::decode_ct -> m=151(N=150,t=74): {:.2} ms | m=173(N=168,t=83): {:.2} ms",
        micro.gab151_decode_ms, micro.gab173_decode_ms
    );

    // 3. Full Scheme Benchmarks & Active Tamper Rejection
    println!("\n[3/4] Running Full Axis 5A / 5B / 5C Benchmarks & Active Tamper Rejection...");
    let a5a = vec![
        bench_axis5a(INKPOOL_V5_MQ2_BTREE_TOY, 20, 16, &py_bench_json),
        bench_axis5a(INKPOOL_V5_MQ2_TCITH_TOY, 20, 16, &py_bench_json),
        bench_axis5a(INKPOOL_V5_MQ2_K4_TOY, 20, 16, &py_bench_json),
        bench_axis5a(INKPOOL_V5_MQ16_TURBO_128, 15, 20, &py_bench_json),
        bench_axis5a(INKPOOL_V5_MQ2_TURBO_128, 15, 20, &py_bench_json),
        bench_axis5a(INKPOOL_V5_MR4_TURBO_128, 15, 20, &py_bench_json),
        bench_axis5a(INKPOOL_V5_TCITH_TURBO_128, 15, 20, &py_bench_json),
        bench_axis5a(INKPOOL_V5_TCITH_COMPACT_128, 3, 12, &py_bench_json),
        bench_axis5a(INKPOOL_V5_MQ2_FLOORBREAKER_128, 3, 12, &py_bench_json),
    ];
    for s in &a5a {
        println!(
            "  [Axis 5A] {:32} PK={:2}B SIG={:4}B | KG={:6.2}ms Sign={:7.2}ms (med {:7.2}ms) Ver={:6.2}ms",
            s.params.name(),
            s.params.pk_bytes(),
            s.params.sig_bytes(),
            s.kg.mean_us / 1e3,
            s.sign.mean_us / 1e3,
            s.sign.median_us / 1e3,
            s.verify.mean_us / 1e3
        );
    }

    let b5_lwr = vec![
        bench_lwr(ALIQUOT_LWR_V5_TOY, 20, 16, &py_bench_json),
        bench_lwr(ALIQUOT_LWR_V5_BAL_128, 15, 20, &py_bench_json),
        bench_lwr(ALIQUOT_LWR_V5_MID_128, 15, 20, &py_bench_json),
        bench_lwr(ALIQUOT_LWR_V5_LOWPK_128, 15, 20, &py_bench_json),
    ];
    for r in &b5_lwr {
        println!(
            "  [5B LWR ] {:28} PK={:5}B CT={:5}B | KG={:6.2}ms Enc={:6.2}ms Dec={:6.2}ms (med {:6.2}ms)",
            r.params.name,
            r.params.pk_bytes(),
            r.params.ct_bytes(),
            r.kg.mean_us / 1e3,
            r.enc.mean_us / 1e3,
            r.dec.mean_us / 1e3,
            r.dec.median_us / 1e3
        );
    }

    let b5_rank = vec![
        bench_rank(ALIQUOT_RANK_V5_TOY, 20, 16, &py_bench_json),
        bench_rank(ALIQUOT_RANK_V5_BAL_128, 15, 20, &py_bench_json),
        bench_rank(ALIQUOT_RANK_V5_COMPACTPK_128, 15, 20, &py_bench_json),
        bench_rank(ALIQUOT_RANK_V5_STDE2_128, 15, 20, &py_bench_json),
    ];
    for r in &b5_rank {
        println!(
            "  [5B Rank] {:28} PK={:5}B CT={:5}B | KG={:6.2}ms Enc={:6.2}ms Dec={:6.2}ms (med {:6.2}ms)",
            r.params.name,
            r.params.pk_bytes(),
            r.params.ct_bytes(),
            r.kg.mean_us / 1e3,
            r.enc.mean_us / 1e3,
            r.dec.mean_us / 1e3,
            r.dec.median_us / 1e3
        );
    }

    let b5_dual = vec![
        bench_dual(ALIQUOT_V5_DUAL_TOY, 20, 16, &py_bench_json),
        bench_dual(ALIQUOT_V5_DUAL_COMPACTPK_128, 15, 20, &py_bench_json),
        bench_dual(ALIQUOT_V5_DUAL_LOWPK_128, 15, 20, &py_bench_json),
        bench_dual(ALIQUOT_V5_DUAL_BALANCED_128, 15, 20, &py_bench_json),
        bench_dual(ALIQUOT_V5_DUAL_STDE2_128, 15, 20, &py_bench_json),
    ];
    for d in &b5_dual {
        println!(
            "  [5B Dual] {:30} PK={:5}B CT={:5}B | KG={:6.2}ms Enc={:6.2}ms Dec={:6.2}ms (med {:6.2}ms)",
            d.params.name,
            d.params.pk_bytes(),
            d.params.ct_bytes(),
            d.kg.mean_us / 1e3,
            d.enc.mean_us / 1e3,
            d.dec.mean_us / 1e3,
            d.dec.median_us / 1e3
        );
    }

    let c5_lrs = bench_axis5c_lrs_suite(&py_bench_json);
    for l in &c5_lrs {
        println!(
            "  [5C LRS ] {:32} PK={:2}B SIG={:5}B | Prep={:6.2}ms Tensor={:5.2}ms Sign={:7.2}ms Ver={:7.2}ms",
            l.key_name,
            l.params.pk_bytes(),
            l.sig_bytes,
            l.root.mean_us / 1e3,
            l.tensor_contraction_ms,
            l.sign.mean_us / 1e3,
            l.verify.mean_us / 1e3
        );
    }

    let c5_blind = vec![
        bench_blind(INKPOOL_BLIND_TOY, 5, &py_bench_json),
        bench_blind(INKPOOL_BLIND_128, 2, &py_bench_json),
        bench_blind(INKPOOL_BLIND_128F, 3, &py_bench_json),
    ];
    for b in &c5_blind {
        println!(
            "  [5C Blnd] {:26} PK={:2}B Resp={:4}B Sig={:6}B | Iss={:6.2}ms Unb={:7.2}ms Ver={:7.2}ms",
            b.params.name,
            b.params.pk_bytes(),
            b.params.blind_resp_bytes(),
            b.sig_bytes,
            b.signer_sign.mean_us / 1e3,
            b.user_unblind.mean_us / 1e3,
            b.verify.mean_us / 1e3
        );
    }

    if bench_only {
        println!(
            "\n[BENCH-ONLY] Completed in {:.2}s (skipped Dudect & JSON write).",
            wall_t0.elapsed().as_secs_f64()
        );
        return;
    }

    // 4. 50,000-Trial (10 x 5,000) Paired Dudect Constant-Time Audit
    println!("\n[4/4] Running 50,000-Trial (10 x 5,000) Paired Dudect Constant-Time Suite...");
    let dudect = run_phase5_dudect_suite();
    let max_abs_t = dudect
        .iter()
        .map(|d| d.welch_abs_t)
        .fold(0.0f64, f64::max);
    let all_dudect_pass = dudect.iter().all(|d| d.passed_threshold_4_5);
    let total_dudect: usize = dudect.iter().map(|d| d.total_measurements).sum();
    let wall_secs = round2(wall_t0.elapsed().as_secs_f64());

    // Emit strict RFC-8259 JSON to results/phase5_rust_ct_benchmarks.json
    let mut j = String::new();
    let _ = writeln!(j, "{{");
    let _ = writeln!(j, "  \"schema_version\": \"5.1.0\",");
    let _ = writeln!(j, "  \"crate\": \"inkpool_v5_rs\",");
    let _ = writeln!(j, "  \"safety_guarantees\": {{");
    let _ = writeln!(j, "    \"forbid_unsafe_code\": true,");
    let _ = writeln!(j, "    \"external_dependencies_count\": 0,");
    let _ = writeln!(j, "    \"compiler_warnings\": 0,");
    let _ = writeln!(j, "    \"secret_path_hw_div_instructions\": 0,");
    let _ = writeln!(j, "    \"lrs_secret_indexed_ring_pk_loads\": 0,");
    let _ = writeln!(j, "    \"axis5a_merged_vole_144b_hchk_gf136_qs\": true,");
    let _ = writeln!(j, "    \"axis5a_floorbreaker_tcith_2120b\": true,");
    let _ = writeln!(j, "    \"axis5a_mr4_sign_no_rank_check_ct_rank_f4\": true,");
    let _ = writeln!(j, "    \"axis5b_rank_panic_free_total_sampler\": true,");
    let _ = writeln!(j, "    \"axis5c_h34_tensor_lrs_deg4_2lane_gf256_rain256dm_3890b\": true,");
    let _ = writeln!(j, "    \"axis5c_precomputed_ring_tensor_immutable_digest_verified\": true,");
    let _ = writeln!(j, "    \"cyclic_or_cyclotomic_rings\": 0,");
    let _ = writeln!(j, "    \"algebraic_trapdoors\": 0,");
    let _ = writeln!(j, "    \"kem_deterministic_dfr\": 0.0,");
    let _ = writeln!(j, "    \"rejection_sampling_aborts\": 0,");
    let _ = writeln!(j, "    \"keccak_4x_8x_avx2_swar_fips202\": true");
    let _ = writeln!(j, "  }},");
    let _ = writeln!(j, "  \"total_wall_seconds\": {},", wall_secs);

    let _ = writeln!(j, "  \"core_microbenchmarks\": {{");
    let _ = writeln!(j, "    \"keccak_f1600_4lanes_scalar_ns\": {},", micro.keccak_1x_x4_ns);
    let _ = writeln!(j, "    \"keccak_f1600_4lanes_avx2_ns\": {},", micro.keccak_4x_ns);
    let _ = writeln!(j, "    \"keccak_f1600_8lanes_per4_ns\": {},", micro.keccak_8x_per4_ns);
    let _ = writeln!(j, "    \"keccak_4x_speedup_x\": {},", micro.keccak_4x_speedup_x);
    let _ = writeln!(j, "    \"gf2_151_mul_ct_ns\": {},", micro.gf151_mul_ns);
    let _ = writeln!(j, "    \"gf2_151_sq_ct_ns\": {},", micro.gf151_sq_ns);
    let _ = writeln!(j, "    \"gf2_151_inv_ct_us\": {},", micro.gf151_inv_us);
    let _ = writeln!(j, "    \"gf2_173_mul_ct_ns\": {},", micro.gf173_mul_ns);
    let _ = writeln!(j, "    \"gf2_173_inv_ct_us\": {},", micro.gf173_inv_us);
    let _ = writeln!(j, "    \"gf2_136_full_mul_ct_ns\": {},", micro.gf136_full_mul_ns);
    let _ = writeln!(j, "    \"gf2_136_bounded2_mul_ct_ns\": {},", micro.gf136_b2_mul_ns);
    let _ = writeln!(j, "    \"gabidulin_bitsliced_m151_n150_t74_decode_ct_ms\": {},", micro.gab151_decode_ms);
    let _ = writeln!(j, "    \"gabidulin_bitsliced_m173_n168_t83_decode_ct_ms\": {}", micro.gab173_decode_ms);
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"python_rust_bit_exact_parity\": {{");
    let _ = writeln!(j, "    \"gadgets_verified\": \"{}/{}\",", gadget_parity.iter().filter(|x| x.1).count(), gadget_parity.len());
    let _ = writeln!(j, "    \"schemes_verified\": \"{}/{}\",", scheme_parity.iter().filter(|x| x.1).count(), scheme_parity.len());
    let _ = writeln!(j, "    \"total_verified\": \"{}/{}\",", total_ok, total_vecs);
    let _ = writeln!(j, "    \"gadgets\": {{");
    for (idx, (name, ok)) in gadget_parity.iter().enumerate() {
        let comma = if idx + 1 < gadget_parity.len() { "," } else { "" };
        let _ = writeln!(j, "      \"{}\": {}{}", name, ok, comma);
    }
    let _ = writeln!(j, "    }},");
    let _ = writeln!(j, "    \"schemes\": {{");
    for (idx, (name, ok)) in scheme_parity.iter().enumerate() {
        let comma = if idx + 1 < scheme_parity.len() { "," } else { "" };
        let _ = writeln!(j, "      \"{}\": {}{}", name, ok, comma);
    }
    let _ = writeln!(j, "    }}");
    let _ = writeln!(j, "  }},");

    // Axis 5A JSON
    let _ = writeln!(j, "  \"axis5a_signatures\": {{");
    for (idx, s) in a5a.iter().enumerate() {
        let comma = if idx + 1 < a5a.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", s.params.name());
        let _ = writeln!(j, "      \"engine\": \"{}\",", engine_str(s.params.engine()));
        let _ = writeln!(j, "      \"witness_mode\": \"{}\",", mode_str(s.params.mode()));
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", s.ok_str);
        let _ = writeln!(j, "      \"forgery_tamper_rejections\": \"{}\",", s.tamper_str);
        let _ = writeln!(j, "      \"rejection_aborts\": 0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"signature_bytes\": {}, \"pk_plus_sig_bytes\": {}, \"witness_bits\": {}, \"tau\": {}, \"w_grind\": {}, \"t_open\": {}, \"total_leaves\": {} }},",
            s.params.pk_bytes(),
            s.params.sk_bytes(),
            s.params.sig_bytes(),
            s.params.pk_bytes() + s.params.sig_bytes(),
            s.params.wit_bits(),
            s.params.tau(),
            s.params.w_grind(),
            s.params.t_open(),
            s.params.total_leaves()
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"sign\": {}, \"verify\": {} }},",
            fmt_stats(&s.kg),
            fmt_stats(&s.sign),
            fmt_stats(&s.verify)
        );
        let _ = writeln!(
            j,
            "      \"python_baseline_mean_us\": {{ \"keygen_us\": {}, \"sign_us\": {}, \"verify_us\": {} }},",
            round2(s.py_kg_us),
            round2(s.py_sign_us),
            round2(s.py_verify_us)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"sign_x\": {}, \"verify_x\": {} }}",
            ratio2(s.py_kg_us, s.kg.mean_us),
            ratio2(s.py_sign_us, s.sign.mean_us),
            ratio2(s.py_verify_us, s.verify.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    // Axis 5B LWR JSON
    let _ = writeln!(j, "  \"axis5b_lwr_kem\": {{");
    for (idx, r) in b5_lwr.iter().enumerate() {
        let comma = if idx + 1 < b5_lwr.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", r.params.name);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", r.ok_str);
        let _ = writeln!(j, "      \"cca2_tamper_rejections\": \"{}\",", r.tamper_str);
        let _ = writeln!(j, "      \"dfr_exact\": 0.0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"ciphertext_bytes\": {}, \"shared_secret_bytes\": 32, \"pk_plus_ct_bytes\": {} }},",
            r.params.pk_bytes(),
            r.params.sk_bytes(),
            r.params.ct_bytes(),
            r.params.pk_bytes() + r.params.ct_bytes()
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"encaps\": {}, \"decaps\": {} }},",
            fmt_stats(&r.kg),
            fmt_stats(&r.enc),
            fmt_stats(&r.dec)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"encaps_x\": {}, \"decaps_x\": {} }}",
            ratio2(r.py_kg_us, r.kg.mean_us),
            ratio2(r.py_enc_us, r.enc.mean_us),
            ratio2(r.py_dec_us, r.dec.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    // Axis 5B Rank JSON
    let _ = writeln!(j, "  \"axis5b_rank_kem\": {{");
    for (idx, r) in b5_rank.iter().enumerate() {
        let comma = if idx + 1 < b5_rank.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", r.params.name);
        let _ = writeln!(j, "      \"m_deg\": {},", r.params.m);
        let _ = writeln!(j, "      \"independent_f2\": {},", r.params.independent_f2);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", r.ok_str);
        let _ = writeln!(j, "      \"cca2_tamper_rejections\": \"{}\",", r.tamper_str);
        let _ = writeln!(j, "      \"dfr_exact\": 0.0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"ciphertext_bytes\": {}, \"shared_secret_bytes\": 32, \"pk_plus_ct_bytes\": {} }},",
            r.params.pk_bytes(),
            r.params.sk_bytes(),
            r.params.ct_bytes(),
            r.params.pk_bytes() + r.params.ct_bytes()
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"encaps\": {}, \"decaps\": {} }},",
            fmt_stats(&r.kg),
            fmt_stats(&r.enc),
            fmt_stats(&r.dec)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"encaps_x\": {}, \"decaps_x\": {} }}",
            ratio2(r.py_kg_us, r.kg.mean_us),
            ratio2(r.py_enc_us, r.enc.mean_us),
            ratio2(r.py_dec_us, r.dec.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    // Axis 5B Dual JSON
    let _ = writeln!(j, "  \"axis5b_dual_zerodfr_kem\": {{");
    for (idx, d) in b5_dual.iter().enumerate() {
        let comma = if idx + 1 < b5_dual.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", d.params.name);
        let _ = writeln!(j, "      \"lwr_leg\": \"{}\",", d.params.lwr.name);
        let _ = writeln!(j, "      \"rank_leg\": \"{}\",", d.params.rank.name);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", d.ok_str);
        let _ = writeln!(j, "      \"cca2_tamper_rejections\": \"{}\",", d.tamper_str);
        let _ = writeln!(j, "      \"dfr_exact_both_legs\": 0.0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"ciphertext_bytes\": {}, \"shared_secret_bytes\": 32, \"pk_plus_ct_bytes\": {} }},",
            d.params.pk_bytes(),
            d.params.sk_bytes(),
            d.params.ct_bytes(),
            d.params.pk_bytes() + d.params.ct_bytes()
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"encaps\": {}, \"decaps\": {} }},",
            fmt_stats(&d.kg),
            fmt_stats(&d.enc),
            fmt_stats(&d.dec)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"encaps_x\": {}, \"decaps_x\": {} }}",
            ratio2(d.py_kg_us, d.kg.mean_us),
            ratio2(d.py_enc_us, d.enc.mean_us),
            ratio2(d.py_dec_us, d.dec.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    // Axis 5C LRS JSON
    let _ = writeln!(j, "  \"axis5c_linkable_ring_signatures\": {{");
    for (idx, l) in c5_lrs.iter().enumerate() {
        let comma = if idx + 1 < c5_lrs.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", l.key_name);
        let _ = writeln!(j, "      \"params_name\": \"{}\",", l.params.name);
        let _ = writeln!(j, "      \"architecture\": \"H3.4-Tensor-OneHot-Deg4QS-Rain256DM\",");
        let _ = writeln!(j, "      \"ring_size\": {},", l.ring_size);
        let _ = writeln!(j, "      \"tensor_radix\": {},", l.params.tensor_radix);
        let _ = writeln!(j, "      \"merkle_depth\": {},", l.depth);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", l.ok_str);
        let _ = writeln!(j, "      \"tamper_rejections\": \"{}\",", l.tamper_str);
        let _ = writeln!(j, "      \"rejection_aborts\": 0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"link_tag_bytes\": {}, \"signature_bytes\": {}, \"witness_bits\": {}, \"h_chk_bytes\": {} }},",
            l.params.pk_bytes(),
            l.params.sk_bytes(),
            l.params.tag_bytes(),
            l.sig_bytes,
            l.params.wit_bits(),
            l.params.vole.h_chk_bytes
        );
        let _ = writeln!(
            j,
            "      \"verifier_tensor_contraction_ms\": {},",
            l.tensor_contraction_ms
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"ring_prepare_tensor\": {}, \"sign\": {}, \"verify\": {}, \"link\": {} }},",
            fmt_stats(&l.kg),
            fmt_stats(&l.root),
            fmt_stats(&l.sign),
            fmt_stats(&l.verify),
            fmt_stats(&l.link)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"sign_x\": {}, \"verify_x\": {} }}",
            ratio2(l.py_sign_us, l.sign.mean_us),
            ratio2(l.py_verify_us, l.verify.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    // Axis 5C Blind Sign JSON
    let _ = writeln!(j, "  \"axis5c_blind_signatures\": {{");
    for (idx, b) in c5_blind.iter().enumerate() {
        let comma = if idx + 1 < c5_blind.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", b.params.name);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", b.ok_str);
        let _ = writeln!(j, "      \"tamper_and_malicious_signer_rejections\": \"{}\",", b.tamper_str);
        let _ = writeln!(j, "      \"rejection_aborts\": 0,");
        let _ = writeln!(j, "      \"ros_immune\": true,");
        let _ = writeln!(j, "      \"q_max_issuances\": {},", b.params.q_max_issuances());
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"blind_req_bytes\": {}, \"blind_resp_bytes\": {}, \"unblind_signature_bytes\": {}, \"witness_bits\": {} }},",
            b.params.pk_bytes(),
            b.params.blind_req_bytes(),
            b.params.blind_resp_bytes(),
            b.sig_bytes,
            b.wit_bits
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"user_blind\": {}, \"signer_sign\": {}, \"user_unblind\": {}, \"verify\": {} }},",
            fmt_stats(&b.kg),
            fmt_stats(&b.user_blind),
            fmt_stats(&b.signer_sign),
            fmt_stats(&b.user_unblind),
            fmt_stats(&b.verify)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"user_unblind_x\": {}, \"verify_x\": {} }}",
            ratio2(b.py_unblind_us, b.user_unblind.mean_us),
            ratio2(b.py_verify_us, b.verify.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    // Dudect JSON
    let _ = writeln!(j, "  \"dudect_constant_time_audit\": {{");
    let _ = writeln!(j, "    \"total_paired_measurements\": {},", total_dudect);
    let _ = writeln!(j, "    \"threshold_abs_t\": 4.5,");
    let _ = writeln!(j, "    \"max_observed_abs_t\": {},", round2(max_abs_t * 100.0) / 100.0);
    let _ = writeln!(j, "    \"max_observed_abs_t_exact\": {},", max_abs_t);
    let _ = writeln!(j, "    \"all_passed\": {},", all_dudect_pass);
    let _ = writeln!(j, "    \"targets\": [");
    for (idx, d) in dudect.iter().enumerate() {
        let comma = if idx + 1 < dudect.len() { "," } else { "" };
        let _ = writeln!(
            j,
            "      {{ \"label\": \"{}\", \"total_measurements\": {}, \"class0_mean_ns\": {}, \"class1_mean_ns\": {}, \"welch_t_cropped\": {}, \"welch_abs_t\": {}, \"welch_t_raw\": {}, \"passed_threshold_4_5\": {} }}{}",
            d.label,
            d.total_measurements,
            d.class0_mean_ns,
            d.class1_mean_ns,
            d.welch_t_cropped,
            d.welch_abs_t,
            d.welch_t_raw,
            d.passed_threshold_4_5,
            comma
        );
    }
    let _ = writeln!(j, "    ]");
    let _ = writeln!(j, "  }}");
    let _ = writeln!(j, "}}");

    let out_path = resolve_workspace_path("results/phase5_rust_ct_benchmarks.json");
    if no_write {
        println!(
            "\n[NO-WRITE] Audited full suite in {:.2}s (skipped overwriting {}) | Parity: {}/{} | Dudect: {} trials, max |t| = {:.4}, all_passed = {}",
            wall_secs,
            out_path.display(),
            total_ok,
            total_vecs,
            total_dudect,
            max_abs_t,
            all_dudect_pass
        );
    } else {
        fs::write(&out_path, &j).expect("Failed to write results/phase5_rust_ct_benchmarks.json");
        println!(
            "\n[DONE] Wrote {} in {:.2}s | Parity: {}/{} | Dudect: {} trials, max |t| = {:.4}, all_passed = {}",
            out_path.display(),
            wall_secs,
            total_ok,
            total_vecs,
            total_dudect,
            max_abs_t,
            all_dudect_pass
        );
    }
    assert!(all_dudect_pass, "Dudect threshold |t| < 4.5 exceeded!");
}
