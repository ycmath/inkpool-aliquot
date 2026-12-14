//! Constant-Time Complete Binary Heap GGM Batch Tree (`BTree`, V4 & V5 domains)
//! and Wide-Arity `k`-ary Single-Sponge GGM Seed Tree (`arity = 4, 8`),
//! accelerated by true AVX2 lane-parallel `Keccak-4x` / `ShortPrefix4x`.

use crate::keccak_simd::ShortPrefix4x;
use crate::shake256::shake128_once;

pub type Seed16 = [u8; 16];

pub const BTREE_V4_DOMAIN: &[u8] = b"InkPool-V4-BTree|";
pub const BTREE_V5_DOMAIN: &[u8] = b"InkPool-V5-BTree|";
pub const KTREE_V5_DOMAIN: &[u8] = b"InkPool-V5-KTree|";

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
    pref.eval_u32_seed16_to_32b_4x(node_indices, parents)
}

/// Expand a complete binary GGM heap of `n_leaves` leaves (`2 * n_leaves` slots `0 .. 2 * n_leaves`)
/// from `root_seed`, accelerated by AVX2 `ShortPrefix4x<168>` for all `k >= 4`!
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

/// Maximum leaf count supported by Phase 7/8 streaming binary GGM profiles (`2 <= L <= 2^24`).
pub const BTREE_STREAM_MAX_LEAVES: usize = 1usize << 24;

#[inline]
fn validate_punctures_unique_and_bounds(n_leaves: usize, punctures: &[u32]) {
    assert!(!punctures.is_empty(), "punctures must be non-empty");
    let t = punctures.len();
    if t <= 32 {
        let mut sorted = [0u32; 32];
        for (idx, &p) in punctures.iter().enumerate() {
            assert!((p as usize) < n_leaves, "puncture index {} >= n_leaves {}", p, n_leaves);
            sorted[idx] = p;
        }
        sorted[..t].sort_unstable();
        for i in 1..t {
            assert!(sorted[i] != sorted[i - 1], "duplicate puncture index {}", sorted[i]);
        }
    } else {
        let mut sorted = punctures.to_vec();
        for &p in &sorted {
            assert!((p as usize) < n_leaves, "puncture index {} >= n_leaves {}", p, n_leaves);
        }
        sorted.sort_unstable();
        for i in 1..t {
            assert!(sorted[i] != sorted[i - 1], "duplicate puncture index {}", sorted[i]);
        }
    }
}

pub fn compute_complete_puncture_marks(n_leaves: usize, punctures: &[u32]) -> Vec<bool> {
    assert!((2..=(1usize << 30)).contains(&n_leaves) && !punctures.is_empty());
    let mut has_punc = vec![false; 2 * n_leaves];
    for &p in punctures {
        assert!((p as usize) < n_leaves, "puncture index {} >= n_leaves {}", p, n_leaves);
        let leaf_idx = n_leaves + (p as usize);
        assert!(!has_punc[leaf_idx], "duplicate puncture index {}", p);
        has_punc[leaf_idx] = true;
    }
    for k in (1..n_leaves).rev() {
        has_punc[k] = has_punc[2 * k] || has_punc[2 * k + 1];
    }
    has_punc
}

#[inline(always)]
fn cswap_u32(a: &mut [u32], i: usize, j: usize) {
    let x = a[i];
    let y = a[j];
    a[i] = x.min(y);
    a[j] = x.max(y);
}

#[inline(always)]
fn sort_u32_keys(keys: &mut [u32]) {
    match keys.len() {
        0 | 1 => {}
        2 => cswap_u32(keys, 0, 1),
        3 => {
            cswap_u32(keys, 0, 2);
            cswap_u32(keys, 0, 1);
            cswap_u32(keys, 1, 2);
        }
        4 => {
            cswap_u32(keys, 0, 2);
            cswap_u32(keys, 1, 3);
            cswap_u32(keys, 0, 1);
            cswap_u32(keys, 2, 3);
            cswap_u32(keys, 1, 2);
        }
        5 => {
            cswap_u32(keys, 0, 3);
            cswap_u32(keys, 1, 4);
            cswap_u32(keys, 0, 2);
            cswap_u32(keys, 1, 3);
            cswap_u32(keys, 0, 1);
            cswap_u32(keys, 2, 4);
            cswap_u32(keys, 1, 2);
            cswap_u32(keys, 3, 4);
            cswap_u32(keys, 2, 3);
        }
        6 => {
            cswap_u32(keys, 0, 5);
            cswap_u32(keys, 1, 3);
            cswap_u32(keys, 2, 4);
            cswap_u32(keys, 1, 2);
            cswap_u32(keys, 3, 4);
            cswap_u32(keys, 0, 3);
            cswap_u32(keys, 2, 5);
            cswap_u32(keys, 0, 1);
            cswap_u32(keys, 2, 3);
            cswap_u32(keys, 4, 5);
            cswap_u32(keys, 1, 2);
            cswap_u32(keys, 3, 4);
        }
        7 => {
            cswap_u32(keys, 0, 6);
            cswap_u32(keys, 2, 3);
            cswap_u32(keys, 4, 5);
            cswap_u32(keys, 0, 2);
            cswap_u32(keys, 1, 4);
            cswap_u32(keys, 3, 6);
            cswap_u32(keys, 0, 1);
            cswap_u32(keys, 2, 5);
            cswap_u32(keys, 3, 4);
            cswap_u32(keys, 1, 2);
            cswap_u32(keys, 4, 6);
            cswap_u32(keys, 2, 3);
            cswap_u32(keys, 4, 5);
            cswap_u32(keys, 1, 2);
            cswap_u32(keys, 3, 4);
            cswap_u32(keys, 5, 6);
        }
        8 => {
            cswap_u32(keys, 0, 2);
            cswap_u32(keys, 1, 3);
            cswap_u32(keys, 4, 6);
            cswap_u32(keys, 5, 7);
            cswap_u32(keys, 0, 4);
            cswap_u32(keys, 1, 5);
            cswap_u32(keys, 2, 6);
            cswap_u32(keys, 3, 7);
            cswap_u32(keys, 0, 1);
            cswap_u32(keys, 2, 3);
            cswap_u32(keys, 4, 5);
            cswap_u32(keys, 6, 7);
            cswap_u32(keys, 2, 4);
            cswap_u32(keys, 3, 5);
            cswap_u32(keys, 1, 4);
            cswap_u32(keys, 3, 6);
            cswap_u32(keys, 1, 2);
            cswap_u32(keys, 3, 4);
            cswap_u32(keys, 5, 6);
        }
        _ => keys.sort_unstable(),
    }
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

/// Reference ancestor-sort Steiner cover counter (kept for differential testing against the `O(t log t)` LCP counter).
pub fn count_complete_btree_cover_heap_ref(n_leaves: usize, punctures: &[u32]) -> usize {
    assert!((2..=(1usize << 30)).contains(&n_leaves));
    validate_punctures_unique_and_bounds(n_leaves, punctures);
    let max_depth = (usize::BITS - (2 * n_leaves - 1).leading_zeros()) as usize;
    let worst_nodes = punctures.len().saturating_mul(max_depth);
    if worst_nodes <= 512 {
        let mut buf = [0u32; 512];
        let mut len = 0usize;
        for &p in punctures {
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
            let mut u = n_leaves + (p as usize);
            while u >= 1 {
                buf.push(u as u32);
                u >>= 1;
            }
        }
        count_cover_from_ancestors(n_leaves, &mut buf)
    }
}

/// Fast `O(t log t)` LCP Steiner cover counter (`OP 5` Direction 2):
/// `cov(S) = sum d_i - sum_{i=2}^t l_i - 2*(t - 1)`, with fixed sorting networks for `t <= 8`
/// and strict uniqueness / bounds guards (`2 <= n_leaves <= 2^30`, distinct `punctures < n_leaves`).
#[inline]
pub fn count_complete_btree_cover(n_leaves: usize, punctures: &[u32]) -> usize {
    assert!((2..=(1usize << 30)).contains(&n_leaves), "n_leaves out of range");
    assert!(!punctures.is_empty(), "punctures must be non-empty");
    let t = punctures.len();
    let h = (usize::BITS - (n_leaves - 1).leading_zeros()) as usize;
    if t == 1 {
        let pu = punctures[0] as usize;
        assert!(pu < n_leaves, "puncture index {} >= n_leaves {}", pu, n_leaves);
        let u = n_leaves + pu;
        return (usize::BITS - 1 - u.leading_zeros()) as usize;
    }

    let mut stack_keys = [0u32; 32];
    let mut heap_keys = Vec::new();
    let keys: &mut [u32] = if t <= 32 {
        &mut stack_keys[..t]
    } else {
        heap_keys.resize(t, 0);
        &mut heap_keys
    };

    let mut sum_d = 0usize;
    for (idx, &p) in punctures.iter().enumerate() {
        let pu = p as usize;
        assert!(pu < n_leaves, "puncture index {} >= n_leaves {}", pu, n_leaves);
        let u = n_leaves + pu;
        let d = (usize::BITS - 1 - u.leading_zeros()) as usize;
        sum_d += d;
        keys[idx] = (u as u32) << (h - d);
    }

    sort_u32_keys(keys);

    let mut sum_l = 0usize;
    for i in 1..t {
        let diff = keys[i] ^ keys[i - 1];
        assert!(diff != 0, "duplicate puncture index");
        let bitlen = (32 - diff.leading_zeros()) as usize;
        sum_l += h - bitlen;
    }
    sum_d - sum_l - 2 * (t - 1)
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

/// Collects sorted unique punctured ancestor node IDs (`1 .. 2*n_leaves`) and
/// sorted cover node IDs (`!has_punc[u] && has_punc[u >> 1]`) using only
/// `O(tau * log L)` heap memory (`< 3 KiB` even at `L = 12.58M`).
pub fn collect_complete_btree_puncture_meta(
    n_leaves: usize,
    punctures: &[u32],
) -> (Vec<u32>, Vec<u32>) {
    assert!(
        (2..=BTREE_STREAM_MAX_LEAVES).contains(&n_leaves),
        "n_leaves {} out of streaming range 2..=2^24",
        n_leaves
    );
    validate_punctures_unique_and_bounds(n_leaves, punctures);
    let max_depth = (usize::BITS - (2 * n_leaves - 1).leading_zeros()) as usize;
    let cap = punctures.len().checked_mul(max_depth).expect("puncture metadata overflow");
    let mut punc_anc = Vec::with_capacity(cap);
    for &p in punctures {
        let mut u = n_leaves + (p as usize);
        while u >= 1 {
            punc_anc.push(u as u32);
            u >>= 1;
        }
    }
    punc_anc.sort_unstable();
    punc_anc.dedup();

    let mut cover_nodes = Vec::with_capacity(punc_anc.len());
    for &u32_v in &punc_anc {
        let u = u32_v as usize;
        if u < n_leaves {
            let lc = (2 * u) as u32;
            let rc = (2 * u + 1) as u32;
            if punc_anc.binary_search(&lc).is_err() {
                cover_nodes.push(lc);
            }
            if punc_anc.binary_search(&rc).is_err() {
                cover_nodes.push(rc);
            }
        }
    }
    cover_nodes.sort_unstable();
    (punc_anc, cover_nodes)
}

struct BTreePathCache {
    pair_parent: [u32; 32],
    pair_seeds: [[Seed16; 2]; 32],
}

impl BTreePathCache {
    fn new() -> Self {
        Self {
            pair_parent: [0u32; 32],
            pair_seeds: [[[0u8; 16]; 2]; 32],
        }
    }

    fn get_signer_node_seed(
        &mut self,
        domain: &[u8],
        salt: &[u8],
        tree_id: u16,
        root_seed: &Seed16,
        target: u32,
    ) -> Seed16 {
        debug_assert!(target >= 1);
        if target == 1 {
            return *root_seed;
        }
        let td = (31 - target.leading_zeros()) as usize;
        let mut cur_seed = *root_seed;
        let mut start_lvl = 0usize;
        for d in (1..=td).rev() {
            let anc = target >> (td - d);
            if self.pair_parent[d] == (anc >> 1) {
                cur_seed = self.pair_seeds[d][(anc & 1) as usize];
                start_lvl = d;
                break;
            }
        }
        for lvl in start_lvl..td {
            let parent = target >> (td - lvl);
            let (l, r) = expand_btree_node_1x(domain, salt, tree_id, parent, &cur_seed);
            self.pair_parent[lvl + 1] = parent;
            self.pair_seeds[lvl + 1] = [l, r];
            let next_child = target >> (td - lvl - 1);
            cur_seed = if (next_child & 1) == 0 { l } else { r };
        }
        cur_seed
    }

    fn get_verifier_unpunctured_seed(
        &mut self,
        domain: &[u8],
        salt: &[u8],
        tree_id: u16,
        target: u32,
        cover_nodes: &[u32],
        cover: &[Seed16],
    ) -> Option<Seed16> {
        debug_assert!(target >= 2);
        let td = (31 - target.leading_zeros()) as usize;
        let mut cur_seed = [0u8; 16];
        let mut start_lvl = 0usize;
        let mut found = false;
        for d in (1..=td).rev() {
            let anc = target >> (td - d);
            if self.pair_parent[d] == (anc >> 1) {
                cur_seed = self.pair_seeds[d][(anc & 1) as usize];
                start_lvl = d;
                found = true;
                break;
            }
            if let Ok(cidx) = cover_nodes.binary_search(&anc) {
                cur_seed = cover[cidx];
                start_lvl = d;
                found = true;
                break;
            }
        }
        if !found {
            return None;
        }
        for lvl in start_lvl..td {
            let parent = target >> (td - lvl);
            let (l, r) = expand_btree_node_1x(domain, salt, tree_id, parent, &cur_seed);
            self.pair_parent[lvl + 1] = parent;
            self.pair_seeds[lvl + 1] = [l, r];
            let next_child = target >> (td - lvl - 1);
            cur_seed = if (next_child & 1) == 0 { l } else { r };
        }
        Some(cur_seed)
    }
}

struct SubtreeExpandSpec<'a> {
    domain: &'a [u8],
    salt: &'a [u8],
    tree_id: u16,
    pref: &'a ShortPrefix4x<168>,
    sub_root: u32,
    h: usize,
    u_cur: usize,
    chunk_end: usize,
}

fn expand_complete_btree_subtree_unpunctured(
    spec: &SubtreeExpandSpec<'_>,
    sub_tree: &mut [Seed16; 512],
) {
    let h = spec.h;
    debug_assert!((1..=8).contains(&h));
    let mut batch_local = [0usize; 4];
    let mut batch_global = [0u32; 4];
    let mut batch_p = [[0u8; 16]; 4];
    for lvl in 0..h {
        let shift = h - lvl;
        let base_local = 1usize << lvl;
        let g_base = (spec.sub_root as usize) << lvl;
        let count = 1usize << lvl;
        let mut b_len = 0usize;
        for off in 0..count {
            let kg = g_base + off;
            if ((kg + 1) << shift) <= spec.u_cur || (kg << shift) >= spec.chunk_end {
                continue;
            }
            let l_idx = base_local + off;
            batch_local[b_len] = l_idx;
            batch_global[b_len] = kg as u32;
            batch_p[b_len] = sub_tree[l_idx];
            b_len += 1;
            if b_len == 4 {
                let ch = expand_btree_nodes_4x_pref(
                    spec.pref,
                    batch_global,
                    [&batch_p[0], &batch_p[1], &batch_p[2], &batch_p[3]],
                );
                for (j, (l, r)) in ch.into_iter().enumerate() {
                    let li = batch_local[j];
                    sub_tree[2 * li] = l;
                    sub_tree[2 * li + 1] = r;
                }
                b_len = 0;
            }
        }
        for j in 0..b_len {
            let li = batch_local[j];
            let (l, r) =
                expand_btree_node_1x(spec.domain, spec.salt, spec.tree_id, batch_global[j], &batch_p[j]);
            sub_tree[2 * li] = l;
            sub_tree[2 * li + 1] = r;
        }
    }
}

/// Streams all `n_leaves` complete-binary GGM leaf seeds sequentially (`pos = 0..n_leaves`)
/// in `<= 256`-leaf chunks (`<= 8 KiB` subtree scratch + `1 KiB` path stack, zero `O(L)` RAM).
pub fn stream_complete_btree_leaves<F>(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    root_seed: &Seed16,
    n_leaves: usize,
    mut on_chunk: F,
) where
    F: FnMut(usize, &[Seed16]),
{
    assert!(
        (2..=BTREE_STREAM_MAX_LEAVES).contains(&n_leaves),
        "n_leaves {} out of streaming range 2..=2^24",
        n_leaves
    );
    let d_floor = (usize::BITS - 1 - n_leaves.leading_zeros()) as usize;
    let p2_lo = 1usize << d_floor;
    let p2_hi = 1usize << (d_floor + 1);
    let ranges: [(usize, usize, usize); 2] = if n_leaves == p2_lo {
        [(n_leaves, 2 * n_leaves, d_floor), (0, 0, 0)]
    } else {
        [
            (n_leaves, p2_hi, d_floor),
            (p2_hi, 2 * n_leaves, d_floor + 1),
        ]
    };

    let tid_le = tree_id.to_le_bytes();
    let pref = ShortPrefix4x::<168>::new(&[domain, salt, &tid_le]);
    let mut cache = BTreePathCache::new();
    let mut sub_tree = [[0u8; 16]; 512];

    for (r_start, r_end, depth) in ranges {
        if r_start >= r_end {
            continue;
        }
        let h = depth.min(8);
        let mut u_cur = r_start;
        while u_cur < r_end {
            let sub_root = (u_cur >> h) as u32;
            let sub_start = (sub_root as usize) << h;
            let chunk_end = r_end.min(sub_start + (1usize << h));
            sub_tree[1] = cache.get_signer_node_seed(domain, salt, tree_id, root_seed, sub_root);
            expand_complete_btree_subtree_unpunctured(
                &SubtreeExpandSpec {
                    domain,
                    salt,
                    tree_id,
                    pref: &pref,
                    sub_root,
                    h,
                    u_cur,
                    chunk_end,
                },
                &mut sub_tree,
            );
            let leaf_base = 1usize << h;
            let slice_start = leaf_base + (u_cur - sub_start);
            let slice_end = leaf_base + (chunk_end - sub_start);
            on_chunk(u_cur - n_leaves, &sub_tree[slice_start..slice_end]);
            u_cur = chunk_end;
        }
    }
}

/// Derives ONLY the `tau` punctured root-to-leaf ancestor paths (`<= tau * 25` nodes) after
/// PoW grinding, returning `(cover, punc_leaf_seeds)` in exact canonical wire / puncture order
/// with zero `O(L)` `tree` or `coms_all` storage.
pub fn extract_complete_btree_cover_and_punc_seeds(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    root_seed: &Seed16,
    n_leaves: usize,
    punctures: &[u32],
) -> (Vec<Seed16>, Vec<Seed16>) {
    let (punc_anc, cover_nodes) = collect_complete_btree_puncture_meta(n_leaves, punctures);
    let mut anc_seeds = vec![[0u8; 16]; punc_anc.len()];
    debug_assert_eq!(punc_anc[0], 1);
    anc_seeds[0] = *root_seed;
    let mut cover = vec![[0u8; 16]; cover_nodes.len()];

    for (i, &u32_v) in punc_anc.iter().enumerate() {
        let u = u32_v as usize;
        if u < n_leaves {
            let (l, r) = expand_btree_node_1x(domain, salt, tree_id, u as u32, &anc_seeds[i]);
            for (child, child_seed) in [((2 * u) as u32, l), ((2 * u + 1) as u32, r)] {
                if let Ok(j) = punc_anc.binary_search(&child) {
                    anc_seeds[j] = child_seed;
                } else {
                    let c_idx = cover_nodes
                        .binary_search(&child)
                        .expect("cover node must exist in canonical Steiner cut");
                    cover[c_idx] = child_seed;
                }
            }
        }
    }

    let mut punc_leaf_seeds = Vec::with_capacity(punctures.len());
    for &p in punctures {
        let l_idx = punc_anc
            .binary_search(&((n_leaves + p as usize) as u32))
            .expect("punctured leaf must exist in punc_anc");
        punc_leaf_seeds.push(anc_seeds[l_idx]);
    }
    (cover, punc_leaf_seeds)
}

/// Streams verifier leaf chunks (`pos = 0..n_leaves`, `<= 256` leaves per chunk) from the
/// compact Steiner `cover` using only `O(tau * log L)` heap metadata + stack scratch (`< 15 KiB`),
/// passing `(chunk_pos_start, seeds_slice, is_punc_slice)` to `on_chunk`.
pub fn stream_complete_btree_verifier_leaves<F>(
    domain: &[u8],
    salt: &[u8],
    tree_id: u16,
    n_leaves: usize,
    punctures: &[u32],
    cover: &[Seed16],
    mut on_chunk: F,
) -> Option<()>
where
    F: FnMut(usize, &[Seed16], &[bool]),
{
    let (punc_anc, cover_nodes) = collect_complete_btree_puncture_meta(n_leaves, punctures);
    if cover_nodes.len() != cover.len() {
        return None;
    }

    let d_floor = (usize::BITS - 1 - n_leaves.leading_zeros()) as usize;
    let p2_lo = 1usize << d_floor;
    let p2_hi = 1usize << (d_floor + 1);
    let ranges: [(usize, usize, usize); 2] = if n_leaves == p2_lo {
        [(n_leaves, 2 * n_leaves, d_floor), (0, 0, 0)]
    } else {
        [
            (n_leaves, p2_hi, d_floor),
            (p2_hi, 2 * n_leaves, d_floor + 1),
        ]
    };

    let tid_le = tree_id.to_le_bytes();
    let pref = ShortPrefix4x::<168>::new(&[domain, salt, &tid_le]);
    let mut cache = BTreePathCache::new();
    let mut sub_tree = [[0u8; 16]; 512];
    let mut sub_known = [false; 512];
    let all_false = [false; 256];
    let mut chunk_punc = [false; 256];

    let mut batch_local = [0usize; 4];
    let mut batch_global = [0u32; 4];
    let mut batch_p = [[0u8; 16]; 4];

    for (r_start, r_end, depth) in ranges {
        if r_start >= r_end {
            continue;
        }
        let h = depth.min(8);
        let mut u_cur = r_start;
        while u_cur < r_end {
            let sub_root = (u_cur >> h) as u32;
            let sub_start = (sub_root as usize) << h;
            let chunk_end = r_end.min(sub_start + (1usize << h));
            let chunk_len = chunk_end - u_cur;
            let leaf_base = 1usize << h;
            let slice_start = leaf_base + (u_cur - sub_start);
            let slice_end = leaf_base + (chunk_end - sub_start);

            if punc_anc.binary_search(&sub_root).is_err() {
                sub_tree[1] = cache.get_verifier_unpunctured_seed(
                    domain,
                    salt,
                    tree_id,
                    sub_root,
                    &cover_nodes,
                    cover,
                )?;
                expand_complete_btree_subtree_unpunctured(
                    &SubtreeExpandSpec {
                        domain,
                        salt,
                        tree_id,
                        pref: &pref,
                        sub_root,
                        h,
                        u_cur,
                        chunk_end,
                    },
                    &mut sub_tree,
                );
                on_chunk(
                    u_cur - n_leaves,
                    &sub_tree[slice_start..slice_end],
                    &all_false[..chunk_len],
                );
            } else {
                sub_known[..2 << h].fill(false);
                for lvl in 0..=h {
                    let shift = h - lvl;
                    let base_local = 1usize << lvl;
                    let g_base = (sub_root as usize) << lvl;
                    let count = 1usize << lvl;
                    if lvl >= 1 {
                        for off in 0..count {
                            let kg = g_base + off;
                            if ((kg + 1) << shift) <= u_cur || (kg << shift) >= chunk_end {
                                continue;
                            }
                            let l_idx = base_local + off;
                            if !sub_known[l_idx] {
                                if let Ok(cidx) = cover_nodes.binary_search(&(kg as u32)) {
                                    sub_tree[l_idx] = cover[cidx];
                                    sub_known[l_idx] = true;
                                }
                            }
                        }
                    }
                    if lvl < h {
                        let mut b_len = 0usize;
                        for off in 0..count {
                            let kg = g_base + off;
                            if ((kg + 1) << shift) <= u_cur || (kg << shift) >= chunk_end {
                                continue;
                            }
                            let l_idx = base_local + off;
                            if !sub_known[l_idx] {
                                continue;
                            }
                            batch_local[b_len] = l_idx;
                            batch_global[b_len] = kg as u32;
                            batch_p[b_len] = sub_tree[l_idx];
                            b_len += 1;
                            if b_len == 4 {
                                let ch = expand_btree_nodes_4x_pref(
                                    &pref,
                                    batch_global,
                                    [&batch_p[0], &batch_p[1], &batch_p[2], &batch_p[3]],
                                );
                                for (j, (l, r)) in ch.into_iter().enumerate() {
                                    let li = batch_local[j];
                                    sub_tree[2 * li] = l;
                                    sub_tree[2 * li + 1] = r;
                                    sub_known[2 * li] = true;
                                    sub_known[2 * li + 1] = true;
                                }
                                b_len = 0;
                            }
                        }
                        for j in 0..b_len {
                            let li = batch_local[j];
                            let (l, r) = expand_btree_node_1x(
                                domain,
                                salt,
                                tree_id,
                                batch_global[j],
                                &batch_p[j],
                            );
                            sub_tree[2 * li] = l;
                            sub_tree[2 * li + 1] = r;
                            sub_known[2 * li] = true;
                            sub_known[2 * li + 1] = true;
                        }
                    }
                }
                for (i, dst) in chunk_punc[..chunk_len].iter_mut().enumerate() {
                    let is_p = !sub_known[slice_start + i];
                    *dst = is_p;
                    if is_p {
                        // S2-A5: zero punctured scratch slots so callers never observe stale prior seeds.
                        sub_tree[slice_start + i] = [0u8; 16];
                    }
                }
                on_chunk(
                    u_cur - n_leaves,
                    &sub_tree[slice_start..slice_end],
                    &chunk_punc[..chunk_len],
                );
            }
            u_cur = chunk_end;
        }
    }
    Some(())
}

// ============================================================================
// Wide-Arity Mixed-Radix `k`-ary Single-Sponge GGM Seed Tree (Engine C)
// ============================================================================

pub fn kary_radices(arity: usize, d_rep: usize, tau: usize) -> Vec<usize> {
    let mut rads = vec![arity; d_rep];
    let mut rem = tau as u32;
    for p in [2usize, 3, 5, 7, 11, 13] {
        loop {
            let (q, r) = crate::ct::u32_div_mod_small_nodiv(rem, p);
            if r != 0 {
                break;
            }
            rads.push(p);
            rem = q;
        }
    }
    if rem > 1 {
        rads.push(rem as usize);
    }
    rads
}

fn pos_to_mixed_digits(pos: usize, radices: &[usize]) -> Vec<usize> {
    let mut cur = pos as u32;
    let mut digs = vec![0usize; radices.len()];
    for i in (0..radices.len()).rev() {
        let (q, rem) = crate::ct::u32_div_mod_small_nodiv(cur, radices[i]);
        digs[i] = rem;
        cur = q;
    }
    digs
}

pub fn expand_kary_ggm_v5(salt16: &[u8; 16], root_seed: &Seed16, radices: &[usize]) -> Vec<Vec<Seed16>> {
    let mut levels: Vec<Vec<Seed16>> = Vec::with_capacity(radices.len() + 1);
    levels.push(vec![*root_seed]);
    for (lvl, &b_r) in radices.iter().enumerate() {
        let cur = &levels[lvl];
        let out_len = 16 * b_r;
        let mut nxt = vec![[0u8; 16]; cur.len() * b_r];
        let lvl_le = (lvl as u16).to_le_bytes();
        let pref = ShortPrefix4x::<168>::new(&[KTREE_V5_DOMAIN, salt16, &lvl_le]);
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];

        let mut idx = 0usize;
        while idx + 4 <= cur.len() {
            let mut in0 = [0u8; 20];
            let mut in1 = [0u8; 20];
            let mut in2 = [0u8; 20];
            let mut in3 = [0u8; 20];
            for (j, buf) in [&mut in0, &mut in1, &mut in2, &mut in3].into_iter().enumerate() {
                buf[0..4].copy_from_slice(&((idx + j) as u32).to_le_bytes());
                buf[4..20].copy_from_slice(&cur[idx + j]);
            }
            pref.eval_4x([&in0, &in1, &in2, &in3], [&mut o0, &mut o1, &mut o2, &mut o3]);
            for (j, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                for ch in 0..b_r {
                    nxt[(idx + j) * b_r + ch].copy_from_slice(&ob[16 * ch..16 * (ch + 1)]);
                }
            }
            idx += 4;
        }
        while idx < cur.len() {
            let idx_le = (idx as u32).to_le_bytes();
            shake128_once(&[KTREE_V5_DOMAIN, salt16, &lvl_le, &idx_le, &cur[idx]], &mut o0);
            for ch in 0..b_r {
                nxt[idx * b_r + ch].copy_from_slice(&o0[16 * ch..16 * (ch + 1)]);
            }
            idx += 1;
        }
        levels.push(nxt);
    }
    levels
}

pub fn count_kary_steiner_cover(punctures: &[u32], radices: &[usize]) -> usize {
    let mut node_counts = Vec::with_capacity(radices.len() + 1);
    let mut n_cur = 1usize;
    node_counts.push(1);
    for &r in radices {
        n_cur *= r;
        node_counts.push(n_cur);
    }
    let mut punc_flags: Vec<Vec<bool>> = node_counts.iter().map(|&c| vec![false; c]).collect();
    for &p in punctures {
        let digs = pos_to_mixed_digits(p as usize, radices);
        let mut idx = 0usize;
        punc_flags[0][0] = true;
        for (lvl, &d) in digs.iter().enumerate() {
            idx = idx * radices[lvl] + d;
            punc_flags[lvl + 1][idx] = true;
        }
    }
    let mut cov = 0usize;
    for lvl in 0..radices.len() {
        let b_r = radices[lvl];
        for parent_idx in 0..node_counts[lvl] {
            if punc_flags[lvl][parent_idx] {
                for ch in 0..b_r {
                    if !punc_flags[lvl + 1][parent_idx * b_r + ch] {
                        cov += 1;
                    }
                }
            }
        }
    }
    cov
}

pub fn extract_kary_cover_v5(levels: &[Vec<Seed16>], punctures: &[u32], radices: &[usize]) -> Vec<Seed16> {
    let mut punc_flags: Vec<Vec<bool>> = levels.iter().map(|lv| vec![false; lv.len()]).collect();
    for &p in punctures {
        let digs = pos_to_mixed_digits(p as usize, radices);
        let mut idx = 0usize;
        punc_flags[0][0] = true;
        for (lvl, &d) in digs.iter().enumerate() {
            idx = idx * radices[lvl] + d;
            punc_flags[lvl + 1][idx] = true;
        }
    }
    let mut cover = Vec::new();
    for lvl in 0..radices.len() {
        let b_r = radices[lvl];
        for parent_idx in 0..levels[lvl].len() {
            if punc_flags[lvl][parent_idx] {
                for ch in 0..b_r {
                    let node_idx = parent_idx * b_r + ch;
                    if !punc_flags[lvl + 1][node_idx] {
                        cover.push(levels[lvl + 1][node_idx]);
                    }
                }
            }
        }
    }
    cover
}

pub fn reconstruct_kary_leaves_v5(
    salt16: &[u8; 16],
    punctures: &[u32],
    radices: &[usize],
    cover: &[Seed16],
) -> Option<Vec<Seed16>> {
    let mut levels: Vec<Vec<Seed16>> = Vec::with_capacity(radices.len() + 1);
    let mut n_cur = 1usize;
    levels.push(vec![[0u8; 16]]);
    for &r in radices {
        n_cur *= r;
        levels.push(vec![[0u8; 16]; n_cur]);
    }
    let mut punc_flags: Vec<Vec<bool>> = levels.iter().map(|lv| vec![false; lv.len()]).collect();
    for &p in punctures {
        let digs = pos_to_mixed_digits(p as usize, radices);
        let mut idx = 0usize;
        punc_flags[0][0] = true;
        for (lvl, &d) in digs.iter().enumerate() {
            idx = idx * radices[lvl] + d;
            punc_flags[lvl + 1][idx] = true;
        }
    }

    let mut cursor = 0usize;
    for lvl in 0..radices.len() {
        let b_r = radices[lvl];
        for parent_idx in 0..levels[lvl].len() {
            if punc_flags[lvl][parent_idx] {
                for ch in 0..b_r {
                    let node_idx = parent_idx * b_r + ch;
                    if !punc_flags[lvl + 1][node_idx] {
                        if cursor >= cover.len() {
                            return None;
                        }
                        levels[lvl + 1][node_idx] = cover[cursor];
                        cursor += 1;
                    }
                }
            }
        }
    }
    if cursor != cover.len() {
        return None;
    }

    for lvl in 1..radices.len() {
        let b_r = radices[lvl];
        let out_len = 16 * b_r;
        let lvl_le = (lvl as u16).to_le_bytes();
        let mut buf = vec![0u8; out_len];
        for node_idx in 0..levels[lvl].len() {
            if !punc_flags[lvl][node_idx] {
                let idx_le = (node_idx as u32).to_le_bytes();
                let p_seed = levels[lvl][node_idx];
                shake128_once(&[KTREE_V5_DOMAIN, salt16, &lvl_le, &idx_le, &p_seed], &mut buf);
                for ch in 0..b_r {
                    levels[lvl + 1][node_idx * b_r + ch]
                        .copy_from_slice(&buf[16 * ch..16 * (ch + 1)]);
                }
            }
        }
    }
    levels.pop()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_count_complete_btree_cover_handles_over_512_ancestor_nodes() {
        // 40 punctures on n_leaves = 2^15 = 32768 -> 40 * 16 = 640 > 512 ancestor nodes!
        let n_leaves = 1usize << 15;
        let punctures: Vec<u32> = (0..40).map(|i| (i * 797) as u32).collect();
        let fast_count = count_complete_btree_cover(n_leaves, &punctures);
        let marks = compute_complete_puncture_marks(n_leaves, &punctures);
        let exact_count = (2..(2 * n_leaves))
            .filter(|&u| !marks[u] && marks[u >> 1])
            .count();
        assert_eq!(fast_count, exact_count);
    }

    #[test]
    fn test_streaming_complete_btree_matches_full_heap_across_ragged_sizes() {
        let salt = [0x42u8; 16];
        let root_seed = [0xA5u8; 16];
        for &(n_leaves, p0, p1, p2) in &[
            (2usize, 0u32, 1u32, 0u32),
            (6, 0, 2, 5),
            (7, 1, 3, 6),
            (160, 0, 77, 159),
            (192, 15, 95, 191),
            (256, 3, 128, 255),
            (257, 0, 255, 256),
            (300, 1, 255, 299),
            (513, 17, 256, 512),
            (1000, 0, 511, 999),
            (1024, 9, 512, 1023),
            (1536, 42, 768, 1535),
        ] {
            let punctures: Vec<u32> = if n_leaves == 2 {
                vec![p0]
            } else {
                vec![p0, p1, p2]
            };
            let full_tree = expand_complete_btree(BTREE_V5_DOMAIN, &salt, 0, &root_seed, n_leaves);
            let full_leaves = &full_tree[n_leaves..2 * n_leaves];

            let mut streamed_leaves = Vec::with_capacity(n_leaves);
            stream_complete_btree_leaves(
                BTREE_V5_DOMAIN,
                &salt,
                0,
                &root_seed,
                n_leaves,
                |pos_start, chunk| {
                    assert_eq!(pos_start, streamed_leaves.len());
                    streamed_leaves.extend_from_slice(chunk);
                },
            );
            assert_eq!(
                streamed_leaves.as_slice(),
                full_leaves,
                "signer stream mismatch on n_leaves={n_leaves}"
            );

            let full_cover = extract_complete_btree_cover(&full_tree, n_leaves, &punctures);
            let (stream_cover, punc_seeds) = extract_complete_btree_cover_and_punc_seeds(
                BTREE_V5_DOMAIN,
                &salt,
                0,
                &root_seed,
                n_leaves,
                &punctures,
            );
            assert_eq!(stream_cover, full_cover, "cover mismatch on n_leaves={n_leaves}");
            assert_eq!(punc_seeds.len(), punctures.len());
            for (&p, &ps) in punctures.iter().zip(punc_seeds.iter()) {
                assert_eq!(ps, full_leaves[p as usize]);
            }

            let full_rec = reconstruct_complete_btree_leaves(
                BTREE_V5_DOMAIN,
                &salt,
                0,
                n_leaves,
                &punctures,
                &stream_cover,
            )
            .expect("full reconstruct must succeed");

            let mut ver_leaves = Vec::with_capacity(n_leaves);
            let mut ver_punc = Vec::with_capacity(n_leaves);
            stream_complete_btree_verifier_leaves(
                BTREE_V5_DOMAIN,
                &salt,
                0,
                n_leaves,
                &punctures,
                &stream_cover,
                |pos_start, chunk, punc| {
                    assert_eq!(pos_start, ver_leaves.len());
                    ver_leaves.extend_from_slice(chunk);
                    ver_punc.extend_from_slice(punc);
                },
            )
            .expect("verifier stream must succeed");
            assert_eq!(ver_leaves.len(), n_leaves);

            for pos in 0..n_leaves {
                let is_p = punctures.contains(&(pos as u32));
                assert_eq!(ver_punc[pos], is_p, "punc flag mismatch pos={pos} n={n_leaves}");
                if !is_p {
                    assert_eq!(ver_leaves[pos], full_leaves[pos]);
                    assert_eq!(ver_leaves[pos], full_rec[pos]);
                }
            }

            if !stream_cover.is_empty() {
                assert!(
                    stream_complete_btree_verifier_leaves(
                        BTREE_V5_DOMAIN,
                        &salt,
                        0,
                        n_leaves,
                        &punctures,
                        &stream_cover[..stream_cover.len() - 1],
                        |_, _, _| {},
                    )
                    .is_none()
                );
            }
        }
    }

    #[test]
    fn test_lcp_cover_counter_matches_heap_ref_on_1500_ragged_and_prod_trees() {
        use crate::shake256::Shake256;

        // 1. Verify fixed sorting networks for t = 2..=8 across all permutations
        let mut perm_buf = [0u32; 8];
        fn check_perms(n: usize, pos: usize, buf: &mut [u32; 8]) {
            if pos == n {
                let mut a = *buf;
                sort_u32_keys(&mut a[..n]);
                let mut exp = *buf;
                exp[..n].sort_unstable();
                assert_eq!(a[..n], exp[..n], "sorting network mismatch for n={}", n);
                return;
            }
            for v in 0..n as u32 {
                if !buf[..pos].contains(&v) {
                    buf[pos] = v;
                    check_perms(n, pos + 1, buf);
                }
            }
        }
        for n in 2..=8 {
            check_perms(n, 0, &mut perm_buf);
        }

        // 2. Verify 100% bit-exact LCP cover count vs heap reference across >= 1,400 randomized ragged trees
        let mut rng = Shake256::new();
        rng.absorb(b"p8-lcp-cover-differential-test");
        let ragged_sizes = [
            2usize, 3, 5, 6, 7, 9, 13, 16, 17, 31, 33, 63, 65, 100, 127, 129, 255, 257, 300,
            511, 513, 769, 1000, 1023, 1025, 1536, 4097, 12_288,
        ];
        let mut total_cases = 0usize;
        for &n_leaves in &ragged_sizes {
            let trials_per_size = 55usize;
            for _ in 0..trials_per_size {
                let max_t = n_leaves.min(12);
                let t = 1 + ((rng.next_u32() as usize) % max_t);
                let mut puncs = Vec::with_capacity(t);
                while puncs.len() < t {
                    let cand = rng.next_u32() % (n_leaves as u32);
                    if !puncs.contains(&cand) {
                        puncs.push(cand);
                    }
                }
                let got_lcp = count_complete_btree_cover(n_leaves, &puncs);
                let exp_ref = count_complete_btree_cover_heap_ref(n_leaves, &puncs);
                assert_eq!(got_lcp, exp_ref, "LCP mismatch n_leaves={} puncs={:?}", n_leaves, puncs);
                total_cases += 1;
            }
        }
        assert!(total_cases >= 1400);

        // 3. Production tree sizes L = 2^{20}, 2^{24}, and Phase 7/8 ragged heaps (7*2^19, 6*2^21)
        for &(n_leaves, t) in &[
            (1usize << 20, 7usize),
            (1usize << 24, 6usize),
            (7usize << 19, 7usize),
            (6usize << 21, 6usize),
        ] {
            for _ in 0..64 {
                let mut puncs = Vec::with_capacity(t);
                while puncs.len() < t {
                    let cand = (rng.next_u64() as usize % n_leaves) as u32;
                    if !puncs.contains(&cand) {
                        puncs.push(cand);
                    }
                }
                assert_eq!(
                    count_complete_btree_cover(n_leaves, &puncs),
                    count_complete_btree_cover_heap_ref(n_leaves, &puncs),
                    "prod LCP mismatch at n_leaves={}",
                    n_leaves
                );
            }
        }
    }

    #[test]
    fn test_s2_a5_verifier_clears_punctured_scratch_slots() {
        let salt = [0x5Au8; 16];
        let root_seed = [0xC3u8; 16];
        // n_leaves = 1024 spans 4 chunks of 256 leaves; puncture leaves in chunk 1 & chunk 3
        // after chunk 0 & chunk 2 leave non-zero seeds in sub_tree scratch!
        let n_leaves = 1024usize;
        let punctures = [260u32, 777u32];
        let (cover, _) = extract_complete_btree_cover_and_punc_seeds(
            BTREE_V5_DOMAIN,
            &salt,
            0,
            &root_seed,
            n_leaves,
            &punctures,
        );
        let mut punc_seen = 0usize;
        stream_complete_btree_verifier_leaves(
            BTREE_V5_DOMAIN,
            &salt,
            0,
            n_leaves,
            &punctures,
            &cover,
            |_pos_start, seeds, punc_flags| {
                for (&seed, &is_p) in seeds.iter().zip(punc_flags.iter()) {
                    if is_p {
                        assert_eq!(seed, [0u8; 16], "S2-A5 punctured scratch slot was not zeroed!");
                        punc_seen += 1;
                    }
                }
            },
        )
        .expect("verifier stream must succeed");
        assert_eq!(punc_seen, punctures.len());
    }

    #[test]
    #[should_panic(expected = "duplicate puncture")]
    fn test_s2_a5_rejects_duplicate_punctures_cover() {
        let _ = count_complete_btree_cover(16, &[3, 7, 3]);
    }

    #[test]
    #[should_panic(expected = "duplicate puncture")]
    fn test_s2_a5_rejects_duplicate_punctures_meta() {
        let _ = collect_complete_btree_puncture_meta(16, &[5, 5]);
    }

    #[test]
    #[should_panic(expected = "out of streaming range")]
    fn test_s2_a5_rejects_oversize_streaming_tree() {
        let _ = collect_complete_btree_puncture_meta((1usize << 24) + 1, &[0]);
    }
}
