#!/usr/bin/env python3
"""Complete simple-graph sweep to order 7. Python 3.10+, no dependencies."""
from collections import Counter, defaultdict
from itertools import permutations, product
from pathlib import Path
import json, csv


def canonical(rows):
    """Lexicographically least row tuple among orders sorted by degree."""
    groups = defaultdict(list)
    for i, row in enumerate(rows):
        groups[row.bit_count()].append(i)
    best = None
    for parts in product(*(permutations(groups[d]) for d in sorted(groups))):
        order = sum(parts, ())
        key = tuple(sum(((rows[i] >> j) & 1) << t for t, j in enumerate(order))
                    for i in order)
        if best is None or key < best:
            best = key
    return best


def extend(graphs, n):
    """Add vertex n to each n-vertex representative with every neighborhood."""
    for g in sorted(graphs):
        for z in range(1 << n):
            yield canonical(tuple(x | (((z >> i) & 1) << n) for i, x in enumerate(g)) + (z,))


def rank(rows):
    basis = {}
    for a in rows:
        while a:
            b = a.bit_length()
            if b not in basis:
                basis[b] = a
                break
            a ^= basis[b]
    return len(basis)


def packed(g):
    """Compute all principal determinants by packed matching parity."""
    prev = 1
    for i,x in enumerate(g):
        acc = prev
        for j in range(i):
            if x >> j & 1:
                mask = (2**(2**i)-1) // (2**(2**j)+1)
                acc ^= (prev & mask) << ((1<<i)+(1<<j))
        prev = acc
    return prev


def evaluation(g):
    n = len(g)
    assert all(not ((g[i] >> i) & 1) for i in range(n))
    assert all((g[i] >> j) & 1 == (g[j] >> i) & 1 for i in range(n) for j in range(n))
    coeff = Counter()
    pm = [0] * (1 << n)
    pm[0] = 1
    for S in range(1 << n):
        r = rank(g[i] & S for i in range(n) if S >> i & 1)
        assert r % 2 == 0
        v = S.bit_count() - r
        coeff[v] += 1
        # Independent determinant recurrence by pairing the lowest vertex.
        if S:
            a = S & -S
            adj = g[a.bit_length()-1] & S
            while adj:
                b = adj & -adj
                pm[S] ^= pm[S ^ a ^ b]
                adj ^= b
        assert int(v == 0) == pm[S]
    q = coeff[0]
    assert q == sum(pm)
    assert packed(g) == sum(bit<<i for i,bit in enumerate(pm))
    assert sum(coeff.values()) == 2**n
    r = rank(x ^ (1 << i) for i, x in enumerate(g))
    assert sum(c * ((-2) ** v) for v, c in coeff.items()) == (-1)**r * 2**(n-r)
    if n == 0: return 1, 0, [1]
    assert 3*q <= 2**n - (-1)**r * 2**(n-r)
    assert (3*q == 2**n - (-1)**r * 2**(n-r)) == (max(coeff) <= 2)
    if 3*q > 2**n:
        assert r % 2 == 1 and 3*q == 2**n + 2**(n-r)
    return q, r, [coeff[v] for v in range(max(coeff)+1)]


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O to keep assertions active.")
    base = Path(__file__).resolve().parent
    graphs = {()}
    report = {}
    with (base/'graphs.csv').open('w', newline='') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(['n','adjacency_rows_decimal','q_at_1','rank_I_plus_A','degree','q_at_1_plus_t_coefficients'])
        for n, expected in enumerate((1,1,2,4,11,34,156,1044)):
            if n:
                graphs = set(extend(graphs, n-1))
            assert len(graphs) == expected
            hist = Counter()
            for g in sorted(graphs):
                q, r, c = evaluation(g)
                w.writerow([n,' '.join(map(str,g)),q,r,len(c)-1,' '.join(map(str,c))])
                hist[q] += 1
            if n:
                high = [q for q in sorted(hist) if 3*q > 2**n]
                assert high == sorted((2**n+2**(n-r))//3 for r in range(1,n+1,2))
            missing = [q for q in range(1, 2**n//3+1) if not hist[q]]
            if n >= 2:
                assert hist[2**n//3] > 0
            print(f'n={n} graphs={len(graphs)} missing_below={missing} values={sorted(hist)}')
            report[n] = dict(graphs=len(graphs), missing_below=missing, multiplicities=dict(sorted(hist.items())))
    # Extra order-8 cross-check. Every graph appears, potentially many times.
    # Sizes of classes here do NOT count isomorphism types.
    values8 = set()
    for g in sorted(graphs):
        for z in range(128):
            h = tuple(x | (((z >> i) & 1) << 7) for i,x in enumerate(g)) + (z,)
            values8.add(packed(h).bit_count())
    assert sorted(set(range(1,86)) - values8) == [83]
    print('n=8 one-point extensions',128*len(graphs),'missing_below=', sorted(set(range(1,86)) - values8))
    report[8] = dict(extensions=128*len(graphs),distinct_values=sorted(values8))
    (base/'spectrum.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__ == '__main__':
    main()
