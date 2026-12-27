"""Complete incidence vs retained completion under at most 16 positive erasures."""
from collections import Counter
from itertools import combinations

from erasure import H, QUADS, bounded_search, complete


def main():
    nodes, final, copies = bounded_search(16)
    print('levels 1..16 visited', [nodes[i] for i in range(1, 17)])
    print('normalized maps by loss', sorted(final.items()))
    assert final == {0: 8, 12: 256, 16: 608}
    assert Counter(len(H - c) for c in copies) == {12: 32, 16: 76}
    copies.add(frozenset(H))
    lost = {c: H - c for c in copies}
    # A nontrivial candidate list contains H and a second copy.
    # If two other copies fit as well, their losses must union to <=16.
    # Each such pair in fact forces a single 16-record erasure pattern.
    patterns = set()
    for a, b in combinations(copies, 2):
        if H in (a, b):
            continue
        m = frozenset(lost[a] | lost[b])
        if len(m) <= 16:
            assert len(m) == 16
            patterns.add(m)
    assert len(patterns) == 20
    witnesses = []
    types = Counter()
    D = {c: complete(c) for c in copies}
    for m in sorted(patterns, key=lambda m: sorted(m)):
        systems = [c for c in copies if lost[c] <= m]
        assert len(systems) == 4
        keep = H - m
        assert all(len({D[c][t] for c in systems}) == 1 for t in keep)
        questions = set().union(*systems) - keep
        splits = Counter(sum(t in c for c in systems) for t in questions)
        if splits == {1: 64}:
            witnesses.append(sorted(m))
            types['singleton'] += 1
        elif splits == {1: 32, 2: 16}:
            types['balanced'] += 1
        else:
            raise AssertionError(splits)
    assert types == {'singleton': 4, 'balanced': 16}
    # The four hardest lists delete every face of one opposite-bit class.
    classes = set()
    for a in (0, 1):
        for b in (0, 1):
            quads = [q for q in QUADS if ((q[0] ^ q[2]) & 3) == 2*a + b]
            assert len(quads) == 4
            classes.add(frozenset(t for q in quads for t in combinations(q, 3)))
    assert classes == {frozenset(m) for m in witnesses}
    print('four candidates with unanimous completions', sorted(types.items()))
    print('one erasure set admitting only 1:3 queries', witnesses[0])
    # For two systems, just one query always suffices. Tight even at 48
    # retained records: keep the 4 disagreements from the 52-record example.
    for c in copies:
        if len(lost[c]) == 12:
            disagreement = {t for t in H & c if D[frozenset(H)][t] != D[c][t]}
            assert len(disagreement) == 4
            assert len((H & c) - disagreement) == 48
            break
    else:
        raise AssertionError('missing nearest copy')
    print('PASS')


if __name__ == '__main__':
    main()
