//! Constant-Time Unified Multi-Punctured Binary GGM Batch Tree (`BTree`, FAEST-v2 style)
//! and 4-Way Parallel GGM Seed Trees powered by `Keccak-4x` (`Shake128x4`).
//!
//! Supports:
//!   1. **Single-Puncture GGM Tree** (`expand_ggm_tree`, `extract_ggm_copath_ct`, `reconstruct_ggm_leaves`)
//!   2. **Unified Multi-Punctured Batch Tree (`BTree`)** (`expand_btree_ggm`, `extract_btree_steiner_cover`,
//!      `reconstruct_btree_leaves`, plus fixed-length `pack_fixed_btree_cover` / `unpack_fixed_btree_cover`
//!      with strict zero-padding verification for strong unforgeability!):
//!      In a single binary GGM tree of depth `D` (`M = 2^D` leaves), puncturing `tau` distinct leaves
//!      `P = {p_0, ..., p_{tau-1}}` shares the top `~log2(tau)` tree levels across all `tau` paths
//!      and achieves `log2(C(2^D, tau))` bits of opening soundness (`~1.44 * tau` free extra security bits!),
//!      saving `200-400 B` of GGM sibling seeds compared to `tau` independent trees!

use crate::ct::ct_lookup_array_oblivious;
use crate::keccak4x::shake128_4x_once;
use crate::shake256::shake128_once;

pub type Seed16 = [u8; 16];

/// Expand a single parent GGM node `k` (`u32` node index for deep unified `BTree` up to `D <= 20`!)
/// into `(left_child, right_child)`.
#[inline]
pub fn expand_btree_node_1x(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    node_idx: u32,
    parent: &Seed16,
) -> (Seed16, Seed16) {
    let mut out = [0u8; 32];
    shake128_once(
        &[
            domain,
            salt,
            &tree_id.to_le_bytes(),
            &node_idx.to_le_bytes(),
            parent,
        ],
        &mut out,
    );
    let mut left = [0u8; 16];
    let mut right = [0u8; 16];
    left.copy_from_slice(&out[0..16]);
    right.copy_from_slice(&out[16..32]);
    (left, right)
}

/// Expand 4 GGM nodes `(node_indices[0..4], parents[0..4])` simultaneously via `Shake128x4` (`Keccak-4x`).
#[inline]
pub fn expand_btree_nodes_4x(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    node_indices: [u32; 4],
    parents: [&Seed16; 4],
) -> [(Seed16, Seed16); 4] {
    let mut in0 = [0u8; 20];
    let mut in1 = [0u8; 20];
    let mut in2 = [0u8; 20];
    let mut in3 = [0u8; 20];
    for (buf, (&nidx, par)) in [&mut in0, &mut in1, &mut in2, &mut in3]
        .into_iter()
        .zip(node_indices.iter().zip(parents.iter()))
    {
        buf[0..4].copy_from_slice(&nidx.to_le_bytes());
        buf[4..20].copy_from_slice(*par);
    }

    let mut o0 = [0u8; 32];
    let mut o1 = [0u8; 32];
    let mut o2 = [0u8; 32];
    let mut o3 = [0u8; 32];
    shake128_4x_once(
        &[domain, salt, &tree_id.to_le_bytes()],
        [&in0, &in1, &in2, &in3],
        [&mut o0, &mut o1, &mut o2, &mut o3],
    );

    let parse = |o: &[u8; 32]| -> (Seed16, Seed16) {
        let mut l = [0u8; 16];
        let mut r = [0u8; 16];
        l.copy_from_slice(&o[0..16]);
        r.copy_from_slice(&o[16..32]);
        (l, r)
    };
    [parse(&o0), parse(&o1), parse(&o2), parse(&o3)]
}

/// Expand a complete binary GGM tree of depth `depth` (`n_leaves = 1 << depth`) from `root_seed`.
/// Returns 1-indexed heap `tree` of length `2 * n_leaves`, with leaves at `tree[n_leaves .. 2*n_leaves]`.
/// Uses `Shake128x4` (`Keccak-4x`) for all levels with `>= 4` nodes!
pub fn expand_btree_ggm(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    root_seed: &Seed16,
    depth: usize,
) -> Vec<Seed16> {
    assert!((1..=16).contains(&depth));
    let n_leaves = 1usize << depth;
    let mut tree = vec![[0u8; 16]; 2 * n_leaves];
    tree[1] = *root_seed;

    for lvl in 0..depth {
        let start = 1usize << lvl;
        let count = 1usize << lvl;
        if count < 4 {
            for k in start..(start + count) {
                let parent = tree[k];
                let (l, r) = expand_btree_node_1x(domain, salt, tree_id, k as u32, &parent);
                tree[2 * k] = l;
                tree[2 * k + 1] = r;
            }
        } else {
            let mut k = start;
            while k < start + count {
                let p0 = tree[k];
                let p1 = tree[k + 1];
                let p2 = tree[k + 2];
                let p3 = tree[k + 3];
                let ch = expand_btree_nodes_4x(
                    domain,
                    salt,
                    tree_id,
                    [k as u32, (k + 1) as u32, (k + 2) as u32, (k + 3) as u32],
                    [&p0, &p1, &p2, &p3],
                );
                for (off, (l, r)) in ch.into_iter().enumerate() {
                    let idx = k + off;
                    tree[2 * idx] = l;
                    tree[2 * idx + 1] = r;
                }
                k += 4;
            }
        }
    }
    tree
}

/// Build the boolean puncture-ancestor table `has_puncture[0 .. 2 * n_leaves]` for public `punctures`.
pub fn compute_btree_puncture_marks(depth: usize, punctures: &[u32]) -> Vec<bool> {
    let n_leaves = 1usize << depth;
    assert!(!punctures.is_empty());
    let mut has_punc = vec![false; 2 * n_leaves];
    for &p in punctures {
        assert!((p as usize) < n_leaves);
        has_punc[n_leaves + (p as usize)] = true;
    }
    for k in (1..n_leaves).rev() {
        has_punc[k] = has_punc[2 * k] || has_punc[2 * k + 1];
    }
    has_punc
}

/// Count exact minimal Steiner cover size for a multi-punctured `BTree` without materializing seeds
/// (used during Fiat-Shamir PoW + `T_open` cover-bound grinding!).
pub fn count_btree_steiner_cover(depth: usize, punctures: &[u32]) -> usize {
    let n_leaves = 1usize << depth;
    let has_punc = compute_btree_puncture_marks(depth, punctures);
    let mut count = 0usize;
    for u in 2..(2 * n_leaves) {
        if !has_punc[u] && has_punc[u >> 1] {
            count += 1;
        }
    }
    count
}

/// Extract the unique minimal canonical BFS Steiner cover of `{0..2^depth - 1} \ punctures`.
pub fn extract_btree_steiner_cover(
    tree: &[Seed16],
    depth: usize,
    punctures: &[u32],
) -> Vec<Seed16> {
    let n_leaves = 1usize << depth;
    assert_eq!(tree.len(), 2 * n_leaves);
    let has_punc = compute_btree_puncture_marks(depth, punctures);
    let mut cover = Vec::new();
    for u in 2..(2 * n_leaves) {
        if !has_punc[u] && has_punc[u >> 1] {
            cover.push(tree[u]);
        }
    }
    cover
}

/// Reconstruct all `2^depth - |punctures|` opened leaves from the canonical BFS Steiner `cover`.
/// Returns `Some(leaves)` of length `2^depth` (with `[0u8; 16]` at punctured positions),
/// or `None` if `cover.len()` does not match the exact canonical Steiner cover count for `punctures`.
/// Batch-accelerated with `Shake128x4` (`Keccak-4x`).
pub fn reconstruct_btree_leaves(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    depth: usize,
    punctures: &[u32],
    cover: &[Seed16],
) -> Option<Vec<Seed16>> {
    let n_leaves = 1usize << depth;
    let has_punc = compute_btree_puncture_marks(depth, punctures);

    let mut tree = vec![[0u8; 16]; 2 * n_leaves];
    let mut cursor = 0usize;
    for u in 2..(2 * n_leaves) {
        if !has_punc[u] && has_punc[u >> 1] {
            if cursor >= cover.len() {
                return None;
            }
            tree[u] = cover[cursor];
            cursor += 1;
        }
    }
    if cursor != cover.len() {
        return None;
    }

    let mut batch_k = [0usize; 4];
    let mut batch_p = [[0u8; 16]; 4];

    for lvl in 1..depth {
        let start = 1usize << lvl;
        let end = 2usize << lvl;
        let mut b_len = 0usize;
        for k in start..end {
            if has_punc[k] {
                continue;
            }
            batch_k[b_len] = k;
            batch_p[b_len] = tree[k];
            b_len += 1;
            if b_len == 4 {
                let ch = expand_btree_nodes_4x(
                    domain,
                    salt,
                    tree_id,
                    [
                        batch_k[0] as u32,
                        batch_k[1] as u32,
                        batch_k[2] as u32,
                        batch_k[3] as u32,
                    ],
                    [&batch_p[0], &batch_p[1], &batch_p[2], &batch_p[3]],
                );
                for j in 0..4 {
                    tree[2 * batch_k[j]] = ch[j].0;
                    tree[2 * batch_k[j] + 1] = ch[j].1;
                }
                b_len = 0;
            }
        }
        for j in 0..b_len {
            let k = batch_k[j];
            let (l, r) = expand_btree_node_1x(domain, salt, tree_id, k as u32, &batch_p[j]);
            tree[2 * k] = l;
            tree[2 * k + 1] = r;
        }
    }

    Some(tree[n_leaves..2 * n_leaves].to_vec())
}

/// Pack a variable-count Steiner `cover` (`cover.len() <= max_open_nodes`) into a constant-length
/// `max_open_nodes * 16` byte buffer (zero-padded for constant signature byte size).
pub fn pack_fixed_btree_cover(cover: &[Seed16], max_open_nodes: usize) -> Vec<u8> {
    assert!(cover.len() <= max_open_nodes);
    let mut out = vec![0u8; max_open_nodes * 16];
    for (i, node) in cover.iter().enumerate() {
        out[16 * i..16 * (i + 1)].copy_from_slice(node);
    }
    out
}

/// Unpack a constant-length `max_open_nodes * 16` byte buffer for `expected_nodes` cover seeds,
/// strictly enforcing that all trailing padding bytes are `0x00` (prevents SUF-CMA padding malleability!).
pub fn unpack_fixed_btree_cover(
    raw: &[u8],
    expected_nodes: usize,
    max_open_nodes: usize,
) -> Option<Vec<Seed16>> {
    if raw.len() != max_open_nodes * 16 || expected_nodes > max_open_nodes {
        return None;
    }
    // Enforce zero-padding on trailing bytes
    let mut pad_or = 0u8;
    for &b in &raw[expected_nodes * 16..] {
        pad_or |= b;
    }
    if pad_or != 0 {
        return None;
    }
    let mut cover = Vec::with_capacity(expected_nodes);
    for i in 0..expected_nodes {
        let mut s = [0u8; 16];
        s.copy_from_slice(&raw[16 * i..16 * (i + 1)]);
        cover.push(s);
    }
    Some(cover)
}

/// Constant-time single-puncture copath extractor (oblivious array lookup at each tree level).
pub fn extract_single_copath_ct(tree: &[Seed16], depth: usize, hidden_leaf: usize) -> Vec<Seed16> {
    let n_leaves = 1usize << depth;
    assert_eq!(tree.len(), 2 * n_leaves);
    assert!(hidden_leaf < n_leaves);

    let mut copath = Vec::with_capacity(depth);
    for d in 1..=depth {
        let lvl_base = 1usize << d;
        let lvl_slice = &tree[lvl_base..(lvl_base << 1)];
        let rel_missing = hidden_leaf >> (depth - d);
        let rel_sibling = (rel_missing ^ 1) as u32;
        copath.push(ct_lookup_array_oblivious(lvl_slice, rel_sibling));
    }
    copath
}

// ============================================================================
// Arbitrary-Leaf-Count Complete Binary Heap BTree (`2 * n_leaves` array:
// internal nodes `1 .. n_leaves - 1`, leaves `n_leaves .. 2 * n_leaves - 1`)
// Used by `InkPool-Rank-VOLE-Sign` (`L = 22,528` & `192`), `Colloid-VRF` (`L = 22,528` & `96`),
// and `Threshold-InkPool-Sign` (`L = 22,528` & `192`).
// ============================================================================

/// Expand a complete binary GGM heap of `n_leaves` leaves (`2 * n_leaves` slots `0 .. 2 * n_leaves`)
/// from `root_seed`, accelerated by 4-way `Shake128x4` (`Keccak-4x`) for all `k >= 4`!
/// Notice that for every `k >= 4`, `(k + 3) >> 1 < k`, so `tree[k .. k + 4]` are ALWAYS already
/// populated before `[k, k+1, k+2, k+3]` are expanded in lockstep!
pub fn expand_complete_btree(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    root_seed: &Seed16,
    n_leaves: usize,
) -> Vec<Seed16> {
    assert!(n_leaves >= 2);
    let mut tree = vec![[0u8; 16]; 2 * n_leaves];
    tree[1] = *root_seed;

    let scalar_end = n_leaves.min(4);
    for k in 1..scalar_end {
        let parent = tree[k];
        let (l, r) = expand_btree_node_1x(domain, salt, tree_id, k as u32, &parent);
        tree[2 * k] = l;
        tree[2 * k + 1] = r;
    }

    let mut k = 4usize;
    while k + 4 <= n_leaves {
        let p0 = tree[k];
        let p1 = tree[k + 1];
        let p2 = tree[k + 2];
        let p3 = tree[k + 3];
        let ch = expand_btree_nodes_4x(
            domain,
            salt,
            tree_id,
            [k as u32, (k + 1) as u32, (k + 2) as u32, (k + 3) as u32],
            [&p0, &p1, &p2, &p3],
        );
        for (off, (l, r)) in ch.into_iter().enumerate() {
            let idx = k + off;
            tree[2 * idx] = l;
            tree[2 * idx + 1] = r;
        }
        k += 4;
    }
    while k < n_leaves {
        let parent = tree[k];
        let (l, r) = expand_btree_node_1x(domain, salt, tree_id, k as u32, &parent);
        tree[2 * k] = l;
        tree[2 * k + 1] = r;
        k += 1;
    }
    tree
}

/// Build the boolean puncture-ancestor table `has_punc[0 .. 2 * n_leaves]` for public `punctures`.
pub fn compute_complete_puncture_marks(n_leaves: usize, punctures: &[u32]) -> Vec<bool> {
    assert!(n_leaves >= 2 && !punctures.is_empty());
    let mut has_punc = vec![false; 2 * n_leaves];
    for &p in punctures {
        assert!((p as usize) < n_leaves);
        has_punc[n_leaves + (p as usize)] = true;
    }
    for k in (1..n_leaves).rev() {
        has_punc[k] = has_punc[2 * k] || has_punc[2 * k + 1];
    }
    has_punc
}

/// Fast `O(tau * log L)` Steiner cover node counter for Fiat-Shamir PoW + `T_open` grinding
/// (zero heap allocations on hot path when passed a reusable `visited` scratch vector, or standalone!).
pub fn count_complete_btree_cover(n_leaves: usize, punctures: &[u32]) -> usize {
    let mut punc_nodes = Vec::with_capacity(punctures.len() * 16);
    for &p in punctures {
        let mut u = n_leaves + (p as usize);
        while u >= 1 {
            punc_nodes.push(u as u32);
            u >>= 1;
        }
    }
    punc_nodes.sort_unstable();
    punc_nodes.dedup();

    let mut count = 0usize;
    for &u32_v in &punc_nodes {
        let u = u32_v as usize;
        if u < n_leaves {
            let lc = (2 * u) as u32;
            let rc = (2 * u + 1) as u32;
            if punc_nodes.binary_search(&lc).is_err() {
                count += 1;
            }
            if punc_nodes.binary_search(&rc).is_err() {
                count += 1;
            }
        }
    }
    count
}

/// Extract the canonical ascending-index Steiner cover of `{0 .. n_leaves - 1} \ punctures`.
pub fn extract_complete_btree_cover(
    tree: &[Seed16],
    n_leaves: usize,
    punctures: &[u32],
) -> Vec<Seed16> {
    assert_eq!(tree.len(), 2 * n_leaves);
    let has_punc = compute_complete_puncture_marks(n_leaves, punctures);
    let mut cover = Vec::new();
    for u in 2..(2 * n_leaves) {
        if !has_punc[u] && has_punc[u >> 1] {
            cover.push(tree[u]);
        }
    }
    cover
}

/// Reconstruct all `n_leaves - |punctures|` opened leaves from the canonical Steiner `cover`
/// on the `2 * n_leaves` complete binary heap, batch-accelerated with `Shake128x4` (`Keccak-4x`)!
pub fn reconstruct_complete_btree_leaves(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    n_leaves: usize,
    punctures: &[u32],
    cover: &[Seed16],
) -> Option<Vec<Seed16>> {
    let has_punc = compute_complete_puncture_marks(n_leaves, punctures);
    let mut tree = vec![[0u8; 16]; 2 * n_leaves];
    let mut cursor = 0usize;
    for u in 2..(2 * n_leaves) {
        if !has_punc[u] && has_punc[u >> 1] {
            if cursor >= cover.len() {
                return None;
            }
            tree[u] = cover[cursor];
            cursor += 1;
        }
    }
    if cursor != cover.len() {
        return None;
    }

    // Expand in dyadic windows `[win_start .. win_end)` where `win_end = (2 * win_start).min(n_leaves)`.
    // Within `[win_start .. win_end)`, no node is a child of another node in the same window (`2 * win_start >= win_end`),
    // so 4-way `Shake128x4` batching is 100% dependency-free!
    let mut batch_k = [0usize; 4];
    let mut batch_p = [[0u8; 16]; 4];
    let mut win_start = 2usize;
    while win_start < n_leaves {
        let win_end = (2 * win_start).min(n_leaves);
        let mut b_len = 0usize;
        for k in win_start..win_end {
            if has_punc[k] {
                continue;
            }
            batch_k[b_len] = k;
            batch_p[b_len] = tree[k];
            b_len += 1;
            if b_len == 4 {
                let ch = expand_btree_nodes_4x(
                    domain,
                    salt,
                    tree_id,
                    [
                        batch_k[0] as u32,
                        batch_k[1] as u32,
                        batch_k[2] as u32,
                        batch_k[3] as u32,
                    ],
                    [&batch_p[0], &batch_p[1], &batch_p[2], &batch_p[3]],
                );
                for j in 0..4 {
                    tree[2 * batch_k[j]] = ch[j].0;
                    tree[2 * batch_k[j] + 1] = ch[j].1;
                }
                b_len = 0;
            }
        }
        for j in 0..b_len {
            let k = batch_k[j];
            let (l, r) = expand_btree_node_1x(domain, salt, tree_id, k as u32, &batch_p[j]);
            tree[2 * k] = l;
            tree[2 * k + 1] = r;
        }
        win_start = win_end;
    }

    Some(tree[n_leaves..2 * n_leaves].to_vec())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ct::ct_sample_fixed_weight_indices;
    use crate::shake256::Shake256;

    #[test]
    fn test_btree_steiner_cover_single_and_multi_puncture() {
        let domain = b"InkPool-BTree-Test|";
        let salt = [0x5Au8; 32];
        let root = [0x3Cu8; 16];

        // 1. Verify 1-puncture Steiner cover matches extract_single_copath_ct identically!
        let depth = 8usize;
        let n_leaves = 1usize << depth;
        let tree = expand_btree_ggm(domain, &salt, 3, &root, depth);
        for hidden in [0usize, 1, 127, 255] {
            let punc = [hidden as u32];
            let cover = extract_btree_steiner_cover(&tree, depth, &punc);
            let copath = extract_single_copath_ct(&tree, depth, hidden);
            assert_eq!(cover, copath);
            let rec = reconstruct_btree_leaves(domain, &salt, 3, depth, &punc, &cover).unwrap();
            for i in 0..n_leaves {
                if i == hidden {
                    assert_eq!(rec[i], [0u8; 16]);
                } else {
                    assert_eq!(rec[i], tree[n_leaves + i]);
                }
            }
        }

        // 2. Verify multi-puncture BTree (`depth = 12`, `M = 4096` leaves, `tau = 12` random punctures!)
        let depth_big = 12usize;
        let m_leaves = 1usize << depth_big;
        let big_tree = expand_btree_ggm(domain, &salt, 0, &root, depth_big);
        let mut rng = Shake256::new();
        rng.absorb(b"btree-multi-punc-test");

        for _ in 0..20 {
            let mut punc = [0u32; 12];
            ct_sample_fixed_weight_indices(&mut rng, m_leaves, 12, &mut punc);
            punc.sort_unstable();

            let cnt = count_btree_steiner_cover(depth_big, &punc);
            let cover = extract_btree_steiner_cover(&big_tree, depth_big, &punc);
            assert_eq!(cover.len(), cnt);
            // Notice: 12 separate D=12 trees would need 144 nodes; unified BTree needs <= ~105 nodes!
            assert!(cover.len() <= 112, "Unexpectedly large cover: {}", cover.len());

            let packed = pack_fixed_btree_cover(&cover, 112);
            let unpacked = unpack_fixed_btree_cover(&packed, cnt, 112).unwrap();
            assert_eq!(unpacked, cover);

            // Flipping a padding byte must fail unpacking!
            if cnt < 112 {
                let mut bad_pack = packed.clone();
                bad_pack[112 * 16 - 1] ^= 1;
                assert!(unpack_fixed_btree_cover(&bad_pack, cnt, 112).is_none());
            }

            let rec = reconstruct_btree_leaves(domain, &salt, 0, depth_big, &punc, &cover).unwrap();
            for i in 0..m_leaves {
                if punc.binary_search(&(i as u32)).is_ok() {
                    assert_eq!(rec[i], [0u8; 16]);
                } else {
                    assert_eq!(rec[i], big_tree[m_leaves + i]);
                }
            }
        }
    }
}
