"""Generate the finite proof data read by Lean for the 105*p calculation.
The integer checks in Cold/Machine.lean and Cold/Interval.lean verify
all inequalities and transitions. No Python result is an axiom.
"""
from fractions import Fraction as F
from pathlib import Path
from math import gcd, lcm, isqrt
from bisect import bisect_right, bisect_left
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]/'proofs105'/'Cold'


def packed(data,width):
    assert all(0<=v<1<<width for v in data)
    return '0x'+format(int.from_bytes(b''.join(x.to_bytes(width//8,'little') for x in data),'little'),'x')


def labels(states):
    """Binary digits on simple directed cycles determine rational values."""
    out = [0]*len(states)
    for start in range(len(states)):
        a=0
        x=start
        d=1
        while True:
            choices=[c for c in states[x] if c]
            assert len(choices)==1
            y=choices[0]
            a=a*2+y%2
            d*=2
            x=y//2-1
            if x==start: break
        r=F(a,d-1)
        out[start]=128*r.denominator+r.numerator
    return out


def reduce_graph(edges):
    # Ranks strictly decrease between different strongly connected components.
    g=nx.DiGraph()
    g.add_nodes_from(range(len(edges)))
    for i,row in enumerate(edges):
        for a in row:
            if a:
                g.add_edge(i,a//2-1)
    c=nx.condensation(g)
    comp=c.graph['mapping']
    heights={}
    for v in reversed(list(nx.topological_sort(c))):
        heights[v]=max([0]+[heights[w]+1 for w in c[v]])
    keep=[v for v in g if any(comp[v]==comp[w] for w in g[v])]
    key={v:i for i,v in enumerate(keep)}
    assert len(keep)<2048
    rank=[heights[comp[v]]*2048+key.get(v,0) for v in g]
    new_rows=[[2*key[a//2-1]+2+a%2 if a and comp[a//2-1]==comp[v] else 0
               for a in edges[v]] for v in keep]
    return rank,new_rows


def first():
    result=['import Cold.Machine','', 'namespace Cold','',
            'set_option maxRecDepth 100000','set_option maxHeartbeats 5000000','']
    rows=[[2*(h-4)+2+b if h>=4 else 0 for b,h in
           (divmod(2*r+e,11) for e in (0,1))] for r in range(4,11)]
    prev='initial'
    proofs=[]
    for q in (13,17,19,23):
        edges=[]
        for row in rows:
            for flag in [0,1]:
                for z in range(4,q):
                    tr=[]
                    for e,y in enumerate(row):
                        v=(2*z+(e if flag else y%2))%q
                        a=(2*(y//2-1)+flag)*(q-4)+v-4
                        tr.append(2*a+2+y%2 if v>=4 and y else 0)
                    edges.append(tr)
        rank,rows=reduce_graph(edges)
        new=f'm{q}'
        print(q, len(edges), 'raw states,',len(rows),'kept')
        result += [f'def {new} := tab {len(rows)} {packed([v for row in rows for v in row],16)}',
                   f'def w{q} : Nat := {packed(rank,32)}',
                   f'theorem check{q} : reduction (extend {prev} {q}) {new} w{q} = true := by decide +kernel','']
        proofs.append(f'  have r{q} := reduce_run check{q} (extend_run (by decide) r{prev.removeprefix("m")} a{q})')
        prev=new
    result += [f'def finalWeights : Nat := {packed(labels(rows),16)}',
               'theorem checked : labels m23 finalWeights = true := by decide +kernel','',
               'theorem impossible {u : Nat} (hu : 64 < u) (o : Orbit u) (e : Nat → Nat)',
               '    (rinitial : run initial o.b e)']
    result += [f'    (a{q} : Avoid {q} o.b ∨ Avoid {q} e)' for q in (13,17,19,23)]
    result += ['    : False := by'] + proofs + ['  exact labels_contradiction (o := o) hu checked r23','','end Cold']
    (ROOT/'First.lean').write_text('\n'.join(result)+'\n',encoding='utf-8')


def allowed(B,N):
    out={1:()}
    for i in range(2,N+1):
        for a in range(min(i,B),1,-1):
            if gcd(a,105)==1 and i%a==0 and i//a in out:
                out[i]=(a,)+out[i//a]
                break
    return out
def parts(B,S,N):
    ok=allowed(B,N)
    P=lcm(*ok)*S
    bands=sorted((P*j//a,P*(j*S+4)//(S*a),a,j) for a in ok for j in range(a))
    rows=[];t=0;z=0
    while t<P:
        high=t;d=0;b=0
        while z<len(bands) and bands[z][0]<=t:
            left,right,x,y=bands[z];z+=1
            if right>high: high,d,b=right,x,y
        if high==t: high=bands[z][0] if z<len(bands) else P
        rows.append((t,high,d,b))
        t=high
    cuts=[r[0] for r in rows]+[P]
    G=nx.DiGraph()
    reaches={}
    for i,(l,h,d,b) in enumerate(rows):
        if d:continue
        G.add_node(i)
        for r in [0,1]:
            a=max(0,bisect_right(cuts,2*l-r*P)-1)
            c=min(len(rows),bisect_left(cuts,2*h-r*P))
            reaches[i,r]=(a,c)
            for j in range(a,c):
                if rows[j][2]:continue
                assert not G.has_edge(i,j)
                G.add_edge(i,j,b=r)
    return ok,P,rows,G,reaches

def write_cover(B,S,N):
    ok,P,rows,G,reach=parts(B,S,N)
    comp=nx.condensation(G)
    ids=comp.graph['mapping']
    levels={}
    for v in reversed(list(nx.topological_sort(comp))):
        levels[v]=max([0]+[levels[w]+1 for w in comp[v]])
    values={}
    for i in G:
        start=i
        a=0
        d=1
        while True:
            nxt=[j for j in G[i] if ids[i]==ids[j]]
            if not nxt:break
            assert len(nxt)==1
            j=nxt[0]
            a=2*a+G[i][j]['b']; d*=2; i=j
            if i==start:
                f=F(a,d-1)
                assert f.denominator<=64
                values[start]=128*f.denominator+f.numerator
                break
    tag=[]
    for i,(l,h,m,j) in enumerate(rows):
        if m:
            factors=list(ok[m])+[1]*(3-len(ok[m]))
            x,y,z=factors
            code=x+(y<<7)+(z<<14)+(j<<21)
        else:
            code=(levels[ids[i]]<<7)+(values.get(i,0)<<21)
            for b in [0,1]:
                lo,hi=reach[i,b]
                code+=(lo+(hi<<14))<<(35+28*b)
        tag.append(code)
    cuts=[l for l,_,_,_ in rows]+[P]
    n=len(rows)
    print(f"{B} to {S}: {n} cells, scale {P}",flush=True)
    name=f'Cover{S}'
    content=f"""import Cold.Interval

namespace Cold
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

def cover{S} : Cover :=
  ⟨{n}, {P},
    field 128 {packed(cuts,128)},
    field 96 {packed(tag,96)}⟩

theorem ok{S} : cover{S}.valid {B} {S} = true := by decide +kernel
end Cold
"""
    (ROOT/(name+'.lean')).write_text(content,encoding='utf-8')


def small_table():
    data=[]
    for m in range(131):
        choices={}
        if m>=2 and gcd(m,105)==1:
            a=[x for x in range(1,m) if gcd(x,105)==1]
            for x in a:
                for y in a:
                    if x*y%m==0:
                        for r in range(1,m):
                            choices[r]=x+256*y
                    for c in (1,2,3):
                        if gcd(c,m)==1:
                            r=(-x*y*pow(c,-1,m))%m
                            choices[r]=x+256*y+65536*c
            assert all(r in choices for r in range(1,m))
        data.extend(choices.get(r,0) for r in range(m))
    s=f"""import Cold.Small

namespace Cold
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def factors : Nat := {packed(data,24)}
theorem factor_ok : validSmall factors = true := by decide +kernel
end Cold
"""
    (ROOT/'SmallData.lean').write_text(s,encoding='utf-8')


def small_prime_tables():
    # A proper factor rules out a prime; otherwise the slot must point to r.
    primes=[]
    lookup=[]
    for r in range(22051):
        d=next((d for d in range(2,isqrt(r)+1) if r%d==0),None)
        if not d and r>1:
            lookup.append(len(primes)+256)
            primes.append(r)
        else:
            lookup.append(d or 0)
    subset=[p for p in primes if 7<p<=420]
    s=['import Cold.Short','','namespace Cold','',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 10000000','',
        'set_option synthInstance.maxSize 8000', f'def slots : PrimeSlots := ⟨{len(primes)},field 16 {packed(lookup,16)},field 16 {packed(primes,16)}⟩',
        'theorem slots_ok : slots.valid = true := by decide +kernel','']
    tests=' ∨ '.join(f'i={p}' for p in subset)
    s += [f'def possibilities (i : Nat) := i ≤ 7 ∨ factorOf i (slots.lookup i) ∨ {tests}',
        'instance (i : Nat) : Decidable (possibilities i) := by unfold possibilities;infer_instance',
        'theorem all_p : allLt 421 (fun i => decide (possibilities i)) = true := by decide +kernel','']
    (ROOT/'PrimeData.lean').write_text('\n'.join(s)+'\nend Cold\n',encoding='utf-8')
    def witness(u,r):
        for i in range(1,33):
            if pow(2,i,u)*r%u<r:
                return i<<15
        for b in range(1,min(r,256)):
            if gcd(b,u)!=1: continue
            for c in range(4):
                if c and r>256:
                    a0=r+c*u
                    if a0%b==0 and a0//b<r:
                        return a0//b+(b<<15)
                a=(-c*u*pow(b,-1,r))%r
                if a and gcd(a,u)==1 and a*b+c*u<=4*u:
                    return a+(b<<15)+((c+a*b//u)<<30)
        raise ValueError((u,r))
    s=['import Cold.PrimeData','','namespace Cold','open OeisA380328','',
        'set_option maxRecDepth 20000','set_option maxHeartbeats 20000000','']
    for p in subset:
        u=105*p
        data=[witness(u,r) if gcd(u,r)==1 else 0 for r in primes if 2*r<=u]
        s+=[f'def data{p} : Nat := {packed(data,32)}',
            f'theorem valid{p} : rowValid slots {p} data{p} = true := by decide +kernel','']
    s+=[
        'theorem finite_full {p : Nat} (hp : IsPrime p) (lo : 7 < p) (hi : p ≤ 420) :',
        '    ∀ r, 1 ≤ r → r < 105*p → Nat.gcd r (105*p) = 1 → InCleanClosure (105*p) r := by',
        '  have h := allLt_spec all_p p (by omega)',
        '  rw [decide_eq_true_eq,possibilities] at h',
        '  rcases h with a|d|h',
        '  · omega','  · exact (no_factor hp d).elim']
    for p in subset[:-1]:
        s+=['  rcases h with rfl|h',f'  · exact short_full slots_ok hp lo hi valid{p}']
    s += ['  subst p',f'  exact short_full slots_ok hp lo hi valid{subset[-1]}','','end Cold']
    (ROOT/'Finite.lean').write_text('\n'.join(s)+'\n',encoding='utf-8')


if __name__=='__main__':
    small_prime_tables()
    small_table()
    first()
    for args in [(11,13,100),(13,19,500),(19,53,500),(53,130,1000)]:
        write_cover(*args)
