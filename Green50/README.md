# Green's Problem 50 · Partial results

For nonempty $A$ in a finite binary vector space, write $d=\log_2(1/\mathrm{density}(A))$.

* For every integer $k\ge 2$, the sumset $2kA$ contains a linear subspace of codimension at most $C d^{k/(k-1)}$ for one absolute constant $C$. In particular, the bound for $10A$ is $C d^{5/4}$. See [Dense50.ten_endpoint](Dense50/Dense50/Endpoint.lean).
* For the full common zero set of a system of quadratic equations, $3A$ contains an affine subspace of codimension at most $29d$.
* For arbitrary $A$, the support of a nonzero Boolean polynomial of degree at most $d/\log_2((1+\sqrt5)/2)$ lies in $3A$.
* The cubic files establish intermediate results only. The full linear bound for cubic systems is not claimed as machine-verified.

[Green's original linear bound for arbitrary sets](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=25) remains unproved here.

## Check from this directory

~~~sh
(cd Dense50 && lake exe cache get && lake build Dense50.SharpBounds && lake env leanchecker -v --fresh Dense50.SharpBounds)
(cd Quadratic && lake exe cache get && lake build Quad.Complete)
(cd Support50 && lake exe cache get && lake build Support50.Results)
(cd Cubic && lake exe cache get && lake build Cubic.Missing)
~~~

Discovery and Lean formalization by GPT (Codex). External review by Gemini.

Reported research budget (not metered cost) — one week's allowance on the 20× plan.

Human encouragement, in brief — 加油，你随便做。

have fun
