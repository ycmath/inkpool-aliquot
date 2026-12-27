"""Joint denominator and depth bounds. Exact integer arithmetic."""
from depth import ceil_ratio


def levels(k, b, n):
    old = [0]*k + [1]*(n-k+1)
    yield old
    for _ in range(n):
        new = [0]*(n+1)
        budget = [0]*(n*b+1)
        # Unbounded knapsack; as m grows, only items t<=m are available.
        for m in range(k, n+1):
            for z in range(m, n*b+1):
                budget[z] = max(budget[z], budget[z-m]+old[m])
            new[m] = ceil_ratio(budget[b*m], b)
            assert old[m] <= new[m] <= m-k+1
        if old == new:
            return
        old = new
        yield old
    raise AssertionError("not stable")


def main():
    n = 48
    tests, cyclic = 0, 0
    for k in range(2, 13):
        for b in sorted({1,k-1,k,k+1,2*k-1,3*k-2}):
            p = k
            last = None
            for d, values in enumerate(levels(k,b,n)):
                for m in range(k+1, n+1):
                    exact = values[m] == m-k+1
                    if b < k:
                        assert not exact
                    if (b-1) % (k-1) == 0:
                        assert exact == (m <= p)
                    tests += 1
                if k == 2 and b == 2 and d <= 3:
                    print("half grid step", d, "m=5", values[5])
                last = values
                if b >= k and (b-1) % (k-1) == 0:
                    c = (b-1)//(k-1)
                    m = p*(b+c)//b
                    # Split bm into b+c sizes, realize by consecutive cyclic slots.
                    if m <= n and p == k:
                        assert m == k+1 and k*(b+1) <= m*b
                    elif m <= n:
                        sizes = [b*m//(b+c) + int(j < b*m % (b+c)) for j in range(b+c)]
                        assert k <= min(sizes) <= max(sizes) <= p
                        load = [0]*m
                        pos = 0
                        for t in sizes:
                            cols = {(pos+i) % m for i in range(t)}
                            assert len(cols) == t
                            for i in cols:
                                load[i] += 1
                            pos += t
                        assert load == [b]*m
                        assert sum(t-k+1 for t in sizes) == b*(m-k)+1
                        cyclic += 1
                    p = m
            assert (last[n] == n-k+1) == (b >= k)
    print("stage comparisons", tests, "cyclic constructions", cyclic)
    # More available integer units need not mean nested coefficients.
    print("m=5 k=2 by common denominator")
    for b in range(1, 7):
        vals = [row[5] for row in levels(2,b,5)]
        print(b, vals)
    print("PASS")


if __name__ == "__main__":
    main()
