"""Base inequalities in the induction for OEIS A400093. Pure Python."""
from fractions import Fraction

f = [1]
terms = []
for m in range(1, 37):
    w = m if m <= 3 else f[m]
    terms.append(w)
    nxt = f + [0]*w
    for j, c in enumerate(f):
        nxt[j+w] += c
    f = nxt

s = sum(terms)
assert len(f) == s+1 and s >= 11*terms[-1] and terms[-1] >= 3*len(terms)
assert all(terms[j-1] > j for j in range(8,37))
assert all(min(j,s-j)**3 <= 300*c for j,c in enumerate(f))
D = [12*x-11*y for x,y in zip([0]+f, f+[0])]
assert min(D) >= -40 and min(D[35:]) >= 0
assert all(20*d <= z+40*36 for j,z in enumerate(D)
           if (d := min(j,s+1-j)) >= 100)
print("First 36 weights:",terms)
print("S_36 =",s,"; smallest D =",min(D))
print("Negative coefficients of D:",[(j,z) for j,z in enumerate(D) if z<0])
print("Largest d^3/F_36(j):",max(Fraction(min(j,s-j)**3,c) for j,c in enumerate(f)))
print("Minimum D(j)/d at d>=100:",min(Fraction(z,d) for j,z in enumerate(D)
                                            if (d:=min(j,s+1-j))>=100))
