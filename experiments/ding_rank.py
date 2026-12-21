"""Exact kernel ranks of Ding's abelian complexity.

Needs Python 3, NumPy, SymPy (via ding.py), and python-flint.
See Ding核秩.md for the proof of the finite reductions.
"""
from collections import deque
from itertools import product
from math import gcd, isqrt
import numpy as np
from flint import nmod_mat
from ding import substitution, all_pairs

BITS, RULE = substitution()
BLOCK = np.array([RULE[a] + RULE[b] for a,b in RULE])
PRIME = 65521


def envelopes():
    # A_e(i,j) is the maximum prefix discrepancy between two e-blocks.
    val = np.array(BITS,dtype=np.int64)
    weights = [val]
    a = np.maximum(0, val[:,None]-val[None,:])
    upper = [a]
    for _ in range(5):
        p = np.column_stack((np.zeros(9,dtype=np.int64),val[BLOCK].cumsum(axis=1)))
        a = np.maximum.reduce([p[:,j,None]-p[None,:,j] +
                               a[np.ix_(BLOCK[:,j],BLOCK[:,j])] for j in range(4)])
        val = p[:,4]
        weights.append(val)
        upper.append(a)
    assert np.all(weights[3] == 2*weights[2] + 2*weights[1] + 14)
    assert np.all(upper[5] <= 2*upper[4]+2*upper[3])
    return np.array(weights[:3]).T, np.array(upper[1:5])


WEIGHTS, UPPER = envelopes()


def dominates(u,v,sign):
    # Can u replace v at all future lengths and offsets?
    a,b,x,y = u
    c,d,r,s = v
    x -= r
    y -= s
    if x < 0 or y < 0:
        return False
    if sign < 0:
        a,b,c,d = c,d,a,b
    for i,z in enumerate((x,y,2*x+2*y,4*x+6*y)):
        if z < UPPER[i,a,c]+UPPER[i,d,b]:
            return False
    return True


def prune(candidates,sign):
    kept=[]
    for v in sorted(set(candidates),key=lambda a:(-a[3],-a[2],a[0],a[1])):
        if any(dominates(u,v,sign) for u in kept):
            continue
        kept=[u for u in kept if not dominates(v,u,sign)]
        kept.append(v)
    return sorted(kept)


def step_table(sign):
    # At most three initial or terminal letters of the boundary blocks.
    prefix=np.concatenate((np.zeros((9,1,3),np.int64),WEIGHTS[BLOCK].cumsum(1)),axis=1)
    rules={}
    for a,b,r in product(range(9),range(9),range(5)):
        rules[a,b,r]=[]
        for i in range(4):
            c,j=divmod(i+r,4)
            dz,dx,dy=map(int,sign*(prefix[b,j]-prefix[a,i]))
            rules[a,b,r].append((c,int(BLOCK[a,i]),int(BLOCK[b,j]),dz,dx,dy+sign*14*c))
    return rules


def transitions(state,rules,sign):
    outputs=[]
    for r in range(5):
        values=[]
        for flag,a,b,x,y in state:
            for c,u,v,dz,dx,dy in rules[a,b,r]:
                if flag == c:
                    values.append((u,v,y+dx,2*(x+y)+dy,x+dz))
        best=tuple(max(v[j] for v in values) for j in (4,2,3))
        outputs.append((prune((v[:4] for v in values),sign),best))
    for r in range(4):
        z,x,y=outputs[r][1]
        child=tuple((c,a,b,i-x,j-y) for c in (0,1) for a,b,i,j in outputs[r+c][0])
        yield child,(z,x,y)


def transducer(sign):
    root=tuple(sorted([(0,a,a,0,0) for a in range(9)] +
        [(1,a,b,sign*int(WEIGHTS[a,1]),sign*int(WEIGHTS[a,2])) for a,b in all_pairs(RULE)]))
    states=[root]
    index={root:0}
    rows=[]
    rules=step_table(sign)
    for state in states:
        row=[]
        for child,values in transitions(state,rules,sign):
            if child not in index:
                index[child]=len(states)
                states.append(child)
            row.append((index[child],*values))
        rows.append(row)
    # Quotient by equality of rewards and of successor classes at every digit.
    M=np.array(rows,dtype=np.int64)
    classes=np.zeros(len(M),int)
    while True:
        keys=np.column_stack((classes,M[:,:,1:].reshape(len(M),-1),classes[M[:,:,0]]))
        _,reps,q=np.unique(keys,axis=0,return_index=True,return_inverse=True)
        if q.max()==classes.max():
            break
        classes=q
    small=M[reps].copy()
    small[:,:,0]=q[small[:,:,0]]
    print("sign",sign,"profiles",len(states),"classes",len(small))
    return small,int(q[0])


def linear():
    P,i=transducer(1)
    N,j=transducer(-1)
    N[:,:,0]+=len(P)
    M=np.concatenate((P,N))
    n=len(M)
    # State column is (one-hot plus, one-hot minus, rangeZ, rangeX, rangeY).
    # The r-th matrix is encoded by its sparse columns.
    A=[]
    for r in range(4):
        m=[]
        for t in range(n):
            dst,z,x,y=map(int,M[t,r])
            m.append([(dst,1)]+[(a,b) for a,b in ((n,z),(n+1,x),(n+2,y)) if b])
        m += [[],[(n,1),(n+2,2)],[(n+1,1),(n+2,2)]]
        A.append(m)
    v={i:1,j+len(P):1}
    o=[1]*len(P)+[0]*len(N)+[1,0,0]
    assert apply(v,A[0])==v
    return A,M,v,o


def apply(vec,m):
    out={}
    for i,x in vec.items():
        for j,y in m[i]:
            out[j]=out.get(j,0)+x*y
    return {i:v for i,v in out.items() if v}


def binary(A,v):
    # V(n)=(v(n),v(2n),v(2n+1)).
    n=len(A[0])
    B=[]
    for bit in (0,1):
        a,b=A[2*bit:2*bit+2]
        m=[[(j+n,t) for j,t in col]+[(j+2*n,t) for j,t in row] for col,row in zip(a,b)]
        m += [[(j,1)] if bit==i else [] for i in (0,1) for j in range(n)]
        B.append(m)
    w={j+t*n:c for t,part in enumerate((v,v,apply(v,A[1]))) for j,c in part.items()}
    assert apply(w,B[0])==w
    return B,w


def annihilator(M,A,o):
    # Independent observations modulo PRIME give a lower bound over Q.
    # The exact integer invariant space below gives the matching upper bound.
    D=len(o)
    assert all(PRIME%i for i in range(2,isqrt(PRIME)+1))
    rows=np.array([o],np.int64)
    old=0
    while old<len(rows):
        p=rows[old:]
        q=np.zeros((len(p),4,D),np.int64)
        q[:,:,:-3]=p[:,M[:,:,0].T]+np.einsum('ik,jrk->irj',p[:,-3:],M[:,:,1:])
        q[:,:,-2]=p[:,[-3]]+2*p[:,[-1]]
        q[:,:,-1]=p[:,[-2]]+2*p[:,[-1]]
        candidates=np.vstack((rows,q.reshape(-1,D)))%PRIME
        mat=nmod_mat(candidates.T.tolist(),PRIME)
        red,count=mat.rref(inplace=True)
        piv=np.argmax(np.array(red.tolist(),dtype=np.int64)[:count]!=0,axis=1)
        assert list(piv[:len(rows)])==list(range(len(rows)))
        old=len(rows)
        rows=candidates[piv]
    mat=nmod_mat(rows.tolist(),PRIME)
    null,d=mat.nullspace()
    assert len(rows)+d==D
    Z=np.array(null.tolist(),dtype=np.int64)[:,:d].T
    Z=(Z+PRIME//2)%PRIME-PRIME//2
    # An identity submatrix lets us use integer coordinates throughout.
    units={int(np.argmax(col)):i for i,col in enumerate(Z.T) if
           np.count_nonzero(col)==1 and col.max()==1}
    assert len(units)==d
    basis=[{int(i):int(z[i]) for i in np.flatnonzero(z)} for z in Z]
    for z in basis:
        assert sum(o[i]*c for i,c in z.items())==0
        for m in A:
            v=apply(z,m)
            for i,b in enumerate(basis):
                c=v.get(units[i],0)
                if c:
                    for j,x in b.items():
                        v[j]=v.get(j,0)-c*x
            assert not any(v.values())
    print("dimension",D,"independent observations",len(rows),"invariant nullity",d)
    return basis


def add(v,basis):
    """Sparse integer row reduction over Q. Return a new pivot or None."""
    while v:
        i=min(v)
        row=basis.get(i)
        if row is None:
            g=gcd(*v.values())
            v={j:x//g for j,x in v.items()}
            basis[i]=v
            return v
        x,y=v[i],row[i]
        g=gcd(x,y)
        a,b=x//g,y//g
        if b!=1:
            v={j:t*b for j,t in v.items()}
        for j,t in row.items():
            z=v.get(j,0)-t*a
            if z:
                v[j]=z
            else:
                v.pop(j,None)
    return None


def kernel_rank(A,v,N,copies):
    basis={}
    work=deque([v])
    while work:
        r=add(work.popleft(),basis)
        if r is not None:
            for a in A:
                work.append(apply(r,a))
    reachable=len(basis)
    D=len(A[0])//copies
    for z in N:
        for j in range(copies):
            add({j*D+i:t for i,t in z.items()},basis)
    rank=len(basis)-copies*len(N)
    print("base",len(A),"reachable",reachable,"sum with nullspace",len(basis),"rank",rank)
    return rank


if __name__=="__main__":
    A,M,v,o=linear()
    N=annihilator(M,A,o)
    kernel_rank(A,v,N,1)
    B,w=binary(A,v)
    kernel_rank(B,w,N,3)
