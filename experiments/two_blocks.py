"""Finite steps for the 105*p family in MO 516491. Python 3 and NetworkX.
All interval endpoints and all modular computations are exact.
"""
from bisect import bisect_right
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
import networkx as nx


def primes(n):
    return [a for a in range(2,n+1) if all(a%b for b in range(2,isqrt(a)+1))]


def small_units():
    # Residue -u = x*y/c mod r implies r divides x*y+c*u.
    tested = []
    for r in primes(130):
        if gcd(r,105) != 1 or r == 2:
            continue
        a = [v for v in range(1,r) if gcd(v,105)==1]
        hit = {x*y*pow(c,-1,r)%r for x in a for y in a for c in [1,2,3]}
        assert set(range(1,r)) <= hit
        tested.append(r)
    return tested


def cyclic(g):
    # Keep only edges internal to a strongly connected component.
    h = nx.DiGraph()
    for part in nx.strongly_connected_components(g):
        for v in part:
            for w,attrs in g[v].items():
                if w in part:
                    h.add_edge(v,w,**attrs)
    return h


def check_cycles(g):
    # A periodic orbit lies on one of these cycles. Decode its X digits.
    c = cyclic(g)
    for v in c:
        assert c.out_degree(v) == c.in_degree(v) == 1
    sizes = Counter()
    for part in nx.strongly_connected_components(c):
        start = next(iter(part))
        v, a = start, 0
        for _ in range(len(part)):
            w = next(iter(c[v]))
            a = 2*a + c[v][w]['b']
            v = w
        assert v == start
        den = Fraction(a,2**len(part)-1).denominator
        assert den % 105 != 0
        sizes[den] += 1
    return sizes


def first_step(bits):
    # r = floor(11*X), e the next binary digit of Y, b that of X.
    g = nx.DiGraph()
    for r in range(4,11):
        for e in (0,1):
            b,h = divmod(2*r+e,11)
            if h >= 4:
                g.add_edge((r,),(h,),b=b,e=e)
    counts = []
    for q,m in zip([13,17,19,23],bits):
        t = nx.DiGraph()
        for v,w,data in g.edges(data=True):
            bit = data['e' if m else 'b']
            for z in range(4,q):
                zz = (2*z+bit)%q
                if zz >= 4:
                    t.add_edge(v+(z,),w+(zz,),**data)
        g = cyclic(t)
        counts.append(len(g))
    return counts, check_cycles(g)


def interval_step(bound,goal,N):
    # Products of small stabilizers. No prime >= 421 occurs in them.
    allowed = [r for r in primes(bound) if 105%r]
    multipliers = {1}
    for a in range(2,N+1):
        if any(a%p == 0 and a//p in multipliers for p in allowed):
            multipliers.add(a)
    # Remove [j/a, (j + 4/goal)/a) for each multiplier and j.
    blocks = sorted((Fraction(j,a),Fraction(j*goal+4,a*goal))
                    for a in multipliers for j in range(a))
    right, intervals = Fraction(0), []
    for l,h in blocks:
        if l > right:
            intervals.append((right,l))
        right = max(right,h)
    if right < 1:
        intervals.append((right,Fraction(1)))
    # The next point is 2*X-b. Half-open interval intersection uses strict <.
    ends = [h for _,h in intervals]
    g = nx.DiGraph()
    for i,(l,h) in enumerate(intervals):
        for b in (0,1):
            x,y = 2*l-b, 2*h-b
            for j in range(bisect_right(ends,x),len(intervals)):
                if intervals[j][0] >= y:
                    break
                assert not g.has_edge(i,j)
                g.add_edge(i,j,b=b)
    return len(multipliers),len(intervals),len(cyclic(g)),check_cycles(g)


def finite_case(u):
    # An exact forward derivation by a subset of the two allowed closure rules.
    seen = {1}
    todo = deque([1])
    while todo:
        a = todo.popleft()
        for b in range(a,4*u,u):
            for d in range(2,isqrt(b)+1):
                if b%d==0:
                    for z in (d%u,(b//d)%u):
                        if z not in seen:
                            seen.add(z)
                            todo.append(z)
        for b in range(2,min(u,4*u//a+1)):
            if b in seen:
                z = a*b%u
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
    assert seen == {a for a in range(1,u) if gcd(a,u)==1}


if __name__=="__main__":
    print("Primes obtained by small products:",small_units())
    for bits in product([0,1],repeat=4):
        counts,den = first_step(bits)
        print("".join(map(str,bits)),counts,sorted(den))
    for args in [(11,13,100),(13,19,500),(19,53,500),(53,130,1000)]:
        n,k,t,den = interval_step(*args)
        print(args,n,k,t,sorted(den))
    ps=[p for p in primes(420) if p>7]
    for p in ps:
        finite_case(105*p)
    print("All",len(ps),"primes from 11 through 420 passed.")
