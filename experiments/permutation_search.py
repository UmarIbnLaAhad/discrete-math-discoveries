"""Restricted search for orderings inside blocks of size d, with n=k*d.

This only tests the specified subclasses of orderings. A negative outcome
for such a subclass does not rule out an unrestricted array.
"""
import itertools as it
import sys
import numpy as np

from pysat.solvers import Cadical195


def assignments(k, d):
    def rec(free, a):
        if len(free) == d:
            yield a + [tuple(free)]
        else:
            for group in it.combinations(free, d):
                yield from rec([j for j in free if j not in group], a+[group])
    return np.array(list(rec(list(range(k*d)), [])),dtype=np.int16)


def restricted(k,d,dirs):
    choices = []
    for direction in dirs:
        w = list(range(d))[::direction]
        choices.append(np.array([w[j:]+w[:j] for j in range(d)]))
    perms = np.array(list(it.product(*choices)))
    groups = assignments(k,d)
    m = len(groups)
    n = k*d
    q = len(perms)
    output = np.empty((m,q,n),np.int16)
    for u, p in enumerate(perms):
        output[np.arange(m)[:,None,None], u, groups] = p+np.arange(k)[:,None]*d
    words = output[:,0,:]//d
    s = Cadical195()
    for a in range(m):
        s.add_clause([a*q+i+1 for i in range(q)])
    for a in range(m):
        for b in np.flatnonzero((np.abs(words[:a]-words[a])<=1).all(axis=1)):
            bad = (np.abs(output[a,:,None,:]-output[b,None,:,:])<d).all(axis=2)
            for i,j in zip(*np.where(bad)):
                s.add_clause([-int(a*q+i+1),-int(b*q+j+1)])
        if a % 15:
            continue
        s.conf_budget(15000)
        ans = s.solve_limited()
        if ans is None:
            print(k,d,dirs,'undecided after',a+1,'words',flush=True)
            return
        if not ans:
            print(k,d,dirs,'infeasible in first',a+1,'words',flush=True)
            return
    s.conf_budget(50000)
    ans = s.solve_limited()
    if ans is None:
        print(k,d,dirs,'undecided',flush=True)
        return
    if ans:
        model = np.array(s.get_model())[:m*q].reshape(m,q)
        solution = output[np.arange(m),np.argmax(model>0,axis=1)]
        print(k,d,dirs,'feasible',len(solution),'minimum distance',
              min(np.abs(solution[:i]-row).max(axis=1).min() for i,row in enumerate(solution) if i),flush=True)
    else:
        print(k,d,dirs,'infeasible', m, flush=True)


if __name__ == "__main__":
    for k,d in ([(int(sys.argv[1]),int(sys.argv[2]))] if len(sys.argv)>2 else [(2,3),(2,4),(2,5),(3,3)]):
        for rest in it.product([1,-1],repeat=k-1):
            restricted(k,d,(1,)+rest)
