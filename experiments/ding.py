"""Exact finite experiments for the word from arXiv:2612.29266, §4.

Run with Python 3, NumPy, SymPy.  The factor scan uses reachable adjacent
pairs, not an assumption that a long prefix contains every needed factor.
"""
import numpy as np
from sympy import Matrix


def direct(length):
    u = [0, 1, 0, 0]
    for n in range(1, (length + 3) // 4):
        u.extend([u[n], u[n], 1 - u[2*n], u[2*n + u[n]]])
    return u[:length]


def substitution():
    # Index 0 is exceptional.  Each other state holds (u[n],u[2n],u[2n+1]).
    states = [None, (1, 0, 0)]
    rules = [(0, 1)]
    for idx, state in enumerate(states):
        if idx == 0:
            continue
        a, b, c = state
        children = (b, a, a), (c, 1-b, c if a else b)
        for t in children:
            if t not in states:
                states.append(t)
        rules.append(tuple(states.index(t) for t in children))
    return [0] + [s[0] for s in states[1:]], rules


def all_pairs(rules):
    pairs = set(rules)
    while True:
        more = {(rules[a][1], rules[b][0]) for a, b in pairs} - pairs
        if not more:
            return sorted(pairs)
        pairs |= more


def exact_rho(bound):
    bits, rules = substitution()
    pairs = all_pairs(rules)
    blocks = [[b] for b in bits]
    while len(blocks[0]) < bound:
        blocks = [blocks[a] + blocks[b] for a, b in rules]
    assert blocks[0] == direct(len(blocks[0]))
    words = np.array([blocks[a]+blocks[b] for a, b in pairs], dtype=np.int32)
    sums = np.pad(words.cumsum(axis=1, dtype=np.int32), ((0, 0), (1, 0)))
    rho = [1]
    for n in range(1, bound+1):
        counts = sums[:, n:] - sums[:, :-n]
        rho.append(int(counts.max() - counts.min() + 1))
    return rho


def main():
    bits, rules = substitution()
    print("Binary substitution:", rules)
    print("Reachable adjacent pairs:", len(all_pairs(rules)))
    mat = Matrix([[pair.count(i) for i in range(len(bits))] for pair in rules])
    print("Characteristic polynomial:", mat.charpoly().as_expr().factor())
    z = Matrix([12*b - 7 for b in bits])
    x, y = mat**2 * z, mat**4 * z
    print("z, x, y:", list(z), list(x), list(y))
    print("M^2 y - 2x - 2y:", list(mat**2*y - 2*x - 2*y))
    rho = exact_rho(2048)
    print("rho(2^e), e=0..11:", [rho[2**e] for e in range(12)])
    rows = []
    for e in range(6):
        rows += [[rho[2**e*n+r] for n in range(32)] for r in range(2**e)]
        print("depth", e, "rows", len(rows), "rational rank at width 32",
              Matrix(rows).to_DM().rank())


if __name__ == "__main__":
    main()
