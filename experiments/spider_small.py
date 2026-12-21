"""A rational upper bound on the collision probability of a finite spider.

All computations, including bounds on discretization and truncation, use
integers. No NumPy, simulation, or floating-point operations are needed.
See the accompanying note for the probability model and inequalities.
"""
from math import comb

S = 10**28


def ceildiv(a, b):
    return (a+b-1)//b


def endpoint(x, d, k, length, keep):
    """Poisson law at t=x/d scaled relative to its mode h=floor(t)."""
    h = x//d
    w = {h: S}
    j = h
    while j > 0 and w[j]:
        w[j-1] = w[j]*d*j//x
        j -= 1
    j = h
    while w[j]:
        w[j+1] = w[j]*x//(d*(j+1))
        j += 1

    # Each recurrence multiplies by a number <= 1 before flooring.
    # The error through j is <= (j+1)^2 including omitted lower indices.
    # The remaining upper tail is at most j*(j+1) by a geometric bound.
    err = 4*(j+1)**2
    total = sum(w.values())
    upper = sum(v for i,v in w.items() if i >= length)
    low_cdf = S*upper**(k-1)//(total+err)**(k-1)
    high_cdf = min(S, ceildiv(S*(upper+err)**(k-1), total**(k-1)))
    masses = [ceildiv(S*(w.get(length-m, 0)+err),total) for m in range(1,keep+1)]
    very_low = sum(v for i,v in w.items() if i < length-keep)
    return low_cdf, high_cdf, masses, ceildiv(S*(very_low+err),total)


def collision_upper(k=20, length=20000, d=2, keep=1600, start=19700, stop=21200):
    """Return an integer numerator and denominator of an upper bound."""
    assert 0 < keep < length and 0 < start < stop and d >= 1
    low, high, prev, left = endpoint(start*d,d,k,length,keep)
    left += high
    masses = [0]*keep
    for x in range(start*d+1,stop*d+1):
        lo, hi, curr, _ = endpoint(x,d,k,length,keep)
        step = hi-low
        # Each mode in the time variable is an integer, hence on the grid.
        for i,(a,b) in enumerate(zip(prev,curr)):
            masses[i] += step * max(a,b)
        low, prev = lo, curr
    lost = k*(left+S-low)  # upper bound on all omitted probability, scaled by S

    # Horner expansion of sum_m masses[m-1] * ((1+z)/2)^m.
    coeff = [0]
    for m in range(keep,0,-1):
        coeff[0] += masses[m-1] << (keep-m)
        coeff = [coeff[0]] + [a+b for a,b in zip(coeff,coeff[1:])] + [coeff[-1]]
    den = (S*S << keep)**2
    num = (k*coeff[0])**2 + k*sum(x*x for x in coeff[1:]) + 2*lost*(den//S)
    return num, den


if __name__ == "__main__":
    num,den = collision_upper()
    # m * c_m^2 increases for c_m = binom(2m,m)/4^m.
    m, pivot = 400000, 128
    scale = 10**12
    spider = ceildiv(num*scale,den)
    from math import isqrt
    path = isqrt(pivot*(scale*comb(2*pivot,pivot))**2//(m*16**pivot))
    print("20 arms, 20000 edges per arm, 400001 vertices")
    print("collision upper bound for spider:",spider,"/",scale)
    print("collision lower bound for path:  ",path,"/",scale)
    assert spider < path
