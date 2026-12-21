"""Count the nonzero monomials in OEIS A402716 by exact integer operations.

Python 3.10+, NetworkX.  The two counts use edge expansion and the
independence indicator on the Boolean cube, respectively.
"""
from collections import defaultdict
from itertools import combinations
import networkx as nx


def expand(edges):
    p = {0: 1}
    for i, j in edges:
        e = (1 << i) | (1 << j)
        q = p.copy()
        for mask, a in p.items():
            q[mask | e] = q.get(mask | e, 0) - a
        p = {k: v for k, v in q.items() if v}
    return p


def mobius(g):
    n = len(g)
    nb = [sum(1 << j for j in g[i]) for i in range(n)]
    a = [1] + [0] * ((1 << n) - 1)
    for mask in range(1, len(a)):
        bit = mask & -mask
        a[mask] = a[mask ^ bit] if mask & nb[bit.bit_length()-1] == 0 else 0
    for i in range(n):
        b = 1 << i
        for start in range(b, len(a), b*2):
            for m in range(start, start+b):
                a[m] -= a[m-b]
    return {i: c for i, c in enumerate(a) if c}


def formula(n):
    candidates = []
    for k in range(1, n+1):
        q, r = divmod(n-k, k)
        leaves = [q+1]*r + [q]*(k-r)
        count = 2**k-k-1 + 2**(k-1)*sum(2**l-1 for l in leaves)
        candidates.append((count, k, leaves))
    return min(candidates)


def clique_and_leaves(k, leaves):
    g = nx.complete_graph(k)
    for i, m in enumerate(leaves):
        for _ in range(m):
            g.add_edge(i, len(g))
    return g


if __name__ == "__main__":
    atlas = defaultdict(list)
    for g in nx.graph_atlas_g():
        if g and nx.is_connected(g):
            coeffs = expand(g.edges)
            assert coeffs == mobius(g)
            atlas[len(g)].append(len(coeffs)-1)
    print("connected graph atlas (order, number, minimum)")
    for n, data in atlas.items():
        print(n, len(data), min(data))
        assert min(data) == formula(n)[0]
    print("order, predicted minimum, actual witness count, leaves")
    for n in range(1, 17):
        count, k, leaves = formula(n)
        g = clique_and_leaves(k, leaves)
        coeffs = expand(g.edges)
        assert coeffs == mobius(g)
        print(n, count, len(coeffs)-1, leaves)
        assert count == len(coeffs)-1
