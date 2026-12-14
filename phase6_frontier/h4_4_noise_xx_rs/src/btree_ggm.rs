//! Constant-Time `#![no_std]` + `alloc` Complete Binary Heap GGM Batch Tree (`BTree`, V5 domain),
//! accelerated by true AVX2 lane-parallel `Keccak-4x` / `ShortPrefix4x`.

use alloc::vec;
use alloc::vec::Vec;

use crate::keccak_simd::ShortPrefix4x;
use crate::shake256::shake128_once;

pub type Seed16 = [u8; 16];

pub const BTREE_V5_DOMAIN: &[u8] = b"InkPool-V5-BTree|";

#[inline]
fn expand_btree_node_1x(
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

#[inline(always)]
fn expand_btree_nodes_4x_pref(
    pref: &ShortPrefix4x<168>,
    node_indices: [u32; 4],
    parents: [&Seed16; 4],
) -> [(Seed16, Seed16); 4] {
    let mut in0 = [0u8; 20];
    let mut in1 = [0u8; 20];
    let mut in2 = [0u8; 20];
    let mut in3 = [0u8; 20];
    in0[0..4].copy_from_slice(&node_indices[0].to_le_bytes());
    in0[4..20].copy_from_slice(parents[0]);
    in1[0..4].copy_from_slice(&node_indices[1].to_le_bytes());
    in1[4..20].copy_from_slice(parents[1]);
    in2[0..4].copy_from_slice(&node_indices[2].to_le_bytes());
    in2[4..20].copy_from_slice(parents[2]);
    in3[0..4].copy_from_slice(&node_indices[3].to_le_bytes());
    in3[4..20].copy_from_slice(parents[3]);

    let mut o0 = [0u8; 32];
    let mut o1 = [0u8; 32];
    let mut o2 = [0u8; 32];
    let mut o3 = [0u8; 32];
    pref.eval_4x([&in0, &in1, &in2, &in3], [&mut o0, &mut o1, &mut o2, &mut o3]);

    let parse = |o: &[u8; 32]| -> (Seed16, Seed16) {
        let mut l = [0u8; 16];
        let mut r = [0u8; 16];
        l.copy_from_slice(&o[0..16]);
        r.copy_from_slice(&o[16..32]);
        (l, r)
    };
    [parse(&o0), parse(&o1), parse(&o2), parse(&o3)]
}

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

    let tid_le = tree_id.to_le_bytes();
    let pref = ShortPrefix4x::<168>::new(&[domain, salt, &tid_le]);
    let mut k = 4usize;
    while k + 4 <= n_leaves {
        let p0 = tree[k];
        let p1 = tree[k + 1];
        let p2 = tree[k + 2];
        let p3 = tree[k + 3];
        let ch = expand_btree_nodes_4x_pref(
            &pref,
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

fn count_cover_from_ancestors(n_leaves: usize, slice: &mut [u32]) -> usize {
    slice.sort_unstable();
    let mut ulen = 0usize;
    for i in 0..slice.len() {
        if ulen == 0 || slice[i] != slice[ulen - 1] {
            slice[ulen] = slice[i];
            ulen += 1;
        }
    }
    let uniq = &slice[..ulen];
    let mut count = 0usize;
    for &u32_v in uniq {
        let u = u32_v as usize;
        if u < n_leaves {
            let lc = (2 * u) as u32;
            let rc = (2 * u + 1) as u32;
            if uniq.binary_search(&lc).is_err() {
                count += 1;
            }
            if uniq.binary_search(&rc).is_err() {
                count += 1;
            }
        }
    }
    count
}

/// Fast Steiner cover counter with zero-heap stack fast path (`<= 512` ancestor nodes)
/// and panic-free `Vec` fallback for arbitrarily large trees or puncture sets.
pub fn count_complete_btree_cover(n_leaves: usize, punctures: &[u32]) -> usize {
    assert!(n_leaves >= 2 && !punctures.is_empty());
    let max_depth = (usize::BITS - (2 * n_leaves - 1).leading_zeros()) as usize;
    let worst_nodes = punctures.len().saturating_mul(max_depth);
    if worst_nodes <= 512 {
        let mut buf = [0u32; 512];
        let mut len = 0usize;
        for &p in punctures {
            assert!((p as usize) < n_leaves);
            let mut u = n_leaves + (p as usize);
            while u >= 1 {
                buf[len] = u as u32;
                len += 1;
                u >>= 1;
            }
        }
        count_cover_from_ancestors(n_leaves, &mut buf[..len])
    } else {
        let mut buf = Vec::with_capacity(worst_nodes);
        for &p in punctures {
            assert!((p as usize) < n_leaves);
            let mut u = n_leaves + (p as usize);
            while u >= 1 {
                buf.push(u as u32);
                u >>= 1;
            }
        }
        count_cover_from_ancestors(n_leaves, &mut buf)
    }
}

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

    let tid_le = tree_id.to_le_bytes();
    let pref = ShortPrefix4x::<168>::new(&[domain, salt, &tid_le]);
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
                let ch = expand_btree_nodes_4x_pref(
                    &pref,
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

pub fn pack_fixed_btree_cover(cover: &[Seed16], max_open_nodes: usize) -> Vec<u8> {
    assert!(cover.len() <= max_open_nodes);
    let mut out = vec![0u8; max_open_nodes * 16];
    for (i, node) in cover.iter().enumerate() {
        out[16 * i..16 * (i + 1)].copy_from_slice(node);
    }
    out
}

pub fn unpack_fixed_btree_cover(
    raw: &[u8],
    expected_nodes: usize,
    max_open_nodes: usize,
) -> Option<Vec<Seed16>> {
    if raw.len() != max_open_nodes * 16 || expected_nodes > max_open_nodes {
        return None;
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_count_complete_btree_cover_handles_over_512_ancestor_nodes() {
        // 64 punctures in a 4096-leaf tree (depth 13 -> 832 ancestor entries > 512 stack path)
        let punctures: Vec<u32> = (0..64).map(|i| i * 63).collect();
        let cnt = count_complete_btree_cover(4096, &punctures);
        let marks = compute_complete_puncture_marks(4096, &punctures);
        let expected = (2..(2 * 4096)).filter(|&u| !marks[u] && marks[u >> 1]).count();
        assert_eq!(cnt, expected);
    }
}
