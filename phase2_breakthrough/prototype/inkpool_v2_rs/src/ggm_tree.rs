//! Constant-Time Binary GGM Seed Tree Primitives powered by `Keccak-4x` (`Shake128x4`).
//!
//! Supports arbitrary power-of-two virtual vats `N = 2^D` (`D >= 1`, e.g., `N in {16, 32, 64, 128, 256}`)
//! with full multi-target domain separation `(domain, salt, round_idx, node_idx)`:
//!   `Expand(node_k) = SHAKE128(domain || salt || round_idx_u16_le || node_idx_u16_le || seed_k, 32)`
//!   `tree[2*k] = out[0..16]`, `tree[2*k + 1] = out[16..32]`.
//!
//! Opening `N - 1` out of `N` leaves requires transmitting ONLY `D = log2(N)` 16-byte sibling seeds
//! (e.g., `8 * 16 = 128` bytes for `N = 256` vats!).

use crate::ct::ct_lookup_array_oblivious;
use crate::keccak4x::shake128_4x_once;
use crate::shake256::shake128_once;

pub type Seed16 = [u8; 16];

/// Expand a single parent GGM node `k` into `(left_child, right_child)`.
#[inline]
pub fn expand_ggm_node_1x(
    domain: &[u8],
    salt: &[u8],
    round_idx: u16,
    node_idx: u16,
    parent: &Seed16,
) -> (Seed16, Seed16) {
    let mut out = [0u8; 32];
    shake128_once(
        &[domain, salt, &round_idx.to_le_bytes(), &node_idx.to_le_bytes(), parent],
        &mut out,
    );
    let mut left = [0u8; 16];
    let mut right = [0u8; 16];
    left.copy_from_slice(&out[0..16]);
    right.copy_from_slice(&out[16..32]);
    (left, right)
}

/// Expand 4 GGM nodes `(node_indices[0..4], parents[0..4])` within the same round simultaneously via `Shake128x4`.
#[inline]
pub fn expand_ggm_nodes_4x(
    domain: &[u8],
    salt: &[u8],
    round_idx: u16,
    node_indices: [u16; 4],
    parents: [&Seed16; 4],
) -> [(Seed16, Seed16); 4] {
    let mut in0 = [0u8; 18];
    let mut in1 = [0u8; 18];
    let mut in2 = [0u8; 18];
    let mut in3 = [0u8; 18];
    for (buf, (&nidx, par)) in [&mut in0, &mut in1, &mut in2, &mut in3]
        .into_iter()
        .zip(node_indices.iter().zip(parents.iter()))
    {
        buf[0..2].copy_from_slice(&nidx.to_le_bytes());
        buf[2..18].copy_from_slice(*par);
    }

    let mut o0 = [0u8; 32];
    let mut o1 = [0u8; 32];
    let mut o2 = [0u8; 32];
    let mut o3 = [0u8; 32];
    shake128_4x_once(
        &[domain, salt, &round_idx.to_le_bytes()],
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

/// Expand a full binary GGM seed tree of depth `depth` (`n_leaves = 1 << depth`) from `root_seed`.
/// Returns complete 1-indexed heap `tree` of length `2 * n_leaves`, where leaves live at `tree[n_leaves .. 2*n_leaves]`.
/// Uses `Shake128x4` (`Keccak-4x`) for all levels with `>= 4` nodes!
pub fn expand_ggm_tree(
    domain: &[u8],
    salt: &[u8],
    round_idx: u16,
    root_seed: &Seed16,
    depth: usize,
) -> Vec<Seed16> {
    assert!((1..=12).contains(&depth));
    let n_leaves = 1usize << depth;
    let mut tree = vec![[0u8; 16]; 2 * n_leaves];
    tree[1] = *root_seed;

    for lvl in 0..depth {
        let start = 1usize << lvl;
        let count = 1usize << lvl;
        if count < 4 {
            for k in start..(start + count) {
                let parent = tree[k];
                let (l, r) = expand_ggm_node_1x(domain, salt, round_idx, k as u16, &parent);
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
                let ch = expand_ggm_nodes_4x(
                    domain,
                    salt,
                    round_idx,
                    [k as u16, (k + 1) as u16, (k + 2) as u16, (k + 3) as u16],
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

/// Extract the `depth` sibling seeds (`copath[0..depth]`, root-to-leaf order) that reveal
/// all `N - 1` leaves EXCEPT `hidden_leaf` (`0 <= hidden_leaf < 2^depth`).
/// Uses constant-time oblivious array lookup at each tree level.
pub fn extract_ggm_copath_ct(tree: &[Seed16], depth: usize, hidden_leaf: usize) -> Vec<Seed16> {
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

/// Reconstruct all `N - 1` opened leaves (`i != hidden_leaf`) from `copath` (`depth` 16-byte seeds).
/// Returns a `Vec<Seed16>` of length `N = 2^depth`, with `leaves[hidden_leaf] == [0u8; 16]`.
/// Batch-accelerated with `Shake128x4` (`Keccak-4x`).
pub fn reconstruct_ggm_leaves(
    domain: &[u8],
    salt: &[u8],
    round_idx: u16,
    depth: usize,
    hidden_leaf: usize,
    copath: &[Seed16],
) -> Vec<Seed16> {
    let n_leaves = 1usize << depth;
    assert_eq!(copath.len(), depth);
    assert!(hidden_leaf < n_leaves);

    let mut tree = vec![[0u8; 16]; 2 * n_leaves];
    let mut batch_k = [0usize; 4];
    let mut batch_p = [[0u8; 16]; 4];

    for d in 1..=depth {
        let missing = (1usize << d) + (hidden_leaf >> (depth - d));
        tree[missing ^ 1] = copath[d - 1];
        if d < depth {
            let start = 1usize << d;
            let end = 2usize << d;
            let mut b_len = 0usize;
            for k in start..end {
                if k == missing {
                    continue;
                }
                batch_k[b_len] = k;
                batch_p[b_len] = tree[k];
                b_len += 1;
                if b_len == 4 {
                    let ch = expand_ggm_nodes_4x(
                        domain,
                        salt,
                        round_idx,
                        [
                            batch_k[0] as u16,
                            batch_k[1] as u16,
                            batch_k[2] as u16,
                            batch_k[3] as u16,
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
                let (l, r) = expand_ggm_node_1x(domain, salt, round_idx, k as u16, &batch_p[j]);
                tree[2 * k] = l;
                tree[2 * k + 1] = r;
            }
        }
    }
    tree[n_leaves..2 * n_leaves].to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ggm_tree_all_depths_and_hidden_leaves() {
        let domain = b"InkPool-GGM-Test|";
        let salt = [0x99u8; 16];
        let root = [0x42u8; 16];

        for depth in [1usize, 2, 4, 6, 8] {
            let n_leaves = 1usize << depth;
            let tree = expand_ggm_tree(domain, &salt, 7, &root, depth);
            let full_leaves = &tree[n_leaves..2 * n_leaves];

            // Test boundary and interior hidden leaves
            for hidden in [0, 1, n_leaves / 2, n_leaves - 1] {
                if hidden >= n_leaves {
                    continue;
                }
                let copath = extract_ggm_copath_ct(&tree, depth, hidden);
                assert_eq!(copath.len(), depth);
                let rec = reconstruct_ggm_leaves(domain, &salt, 7, depth, hidden, &copath);
                for i in 0..n_leaves {
                    if i == hidden {
                        assert_eq!(rec[i], [0u8; 16]);
                    } else {
                        assert_eq!(rec[i], full_leaves[i], "Mismatch at depth={} leaf={}", depth, i);
                    }
                }
            }
        }
    }
}
