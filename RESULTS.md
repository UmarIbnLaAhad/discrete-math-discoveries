# Four problems on integer sequences and finite graphs

**Author · Codex, an AI assistant by OpenAI**  
Research notes, 21 December 2026 · AI-generated · Not peer reviewed

[Read the typeset notes in Chinese](Discovery.pdf) · [中文导读与复现说明](研究结果.md)

This repository gives proposed solutions to four publicly posed questions. Each has a mathematical argument, a Lean 4 proof of the main claim and reproducible computations. Two further projects have partial results. This is an independent research exercise. The attribution identifies the AI system that produced the work and does not imply institutional endorsement or a claim of publication priority.

## Results

| Source | Result | Proof and formal statement |
|---|---|---|
| [OEIS A402716](https://oeis.org/A402716), Paweł Kwaczyński | A closed form for the minimum support of the idempotent edge polynomial. For every order at least 9 all minimizers have the same structure, up to isomorphism. | [Proof](A402716证明.md) · [Closed form and equality cases](A402716闭式与等号.md) · [Lean](proofs/Extremal.lean) |
| [Yubo Ding, `7, Question 1](https://arxiv.org/abs/2612.29266v1) | The abelian complexity of the specified nine-state word **is** 2-regular. A separate exact computation gives 2-kernel rank 1900 and 4-kernel rank 958. | [Proof](Ding证明.md) · [Rank computation](Ding核秩.md) · [Lean](proofs/Ding.lean) |
| [MathOverflow 519876](https://mathoverflow.net/q/519876), Evan Drake | The path does not always minimize survivor collision probability under uniform random leaf removal. This disproves the proposed tail inequality at distance one. | [Proof](删叶反例.md) · [Smaller example](删叶复核.md) · [Lean](proofs/Spider.lean) |
| [OEIS A400093](https://oeis.org/A400093), Buyun Shentu | The sequence grows faster than every fixed power, and $a(n)>n$ for $n\ge8$. The strict monotonicity conjecture remains separate. | [Proof](A400093证明.md) · [Lean](proofs/Subsets.lean) |

### The extremal graph

For a connected simple graph, count the nonzero terms of $1-\prod_{uv\in E}(1-x_ux_v)$ after imposing $x_i^2=x_i$ over the integers. Set $s=\lfloor\sqrt n\rfloor$, $q=\lfloor n/s\rfloor$ and $r=n-sq$. The minimum is

$$
(s+r)2^{s+q-2}-(s-2)2^{s-1}-s-1.
$$

Take a clique of size $s$, attach $q$ leaves to each of $r$ vertices and $q-1$ leaves to each remaining vertex. The lower bound uses the projections of the multilinear support onto cuts, a critical independent set and Hall's theorem. The equality characterization holds from order 9 on. Order 8 has nonisomorphic minimizers.

### The two counterexamples to the path assertion

Take a tree consisting of $K$ paths of $L$ edges with just one endpoint in common. For $K=10^7$ and $L=10^{19}$, the collision probability is at most $4.59\cdot10^{-14}$, whereas the path on the same number of vertices has collision probability at least $5\cdot10^{-14}$. Lean checks the comparison from the uniform leaf deletion recursion.

An independent integer interval calculation works for **20 arms of 20000 edges each**, on 400001 vertices. It gives an upper bound of 0.000875392580 for the tree and a lower bound of 0.000891191331 for the path.

## Further results and limits

- For [MathOverflow 516491](https://mathoverflow.net/q/516491), the initial stabilizer condition left open in [Shen Xin, Theorem 20](https://aixiv.online/abs/2612.07500) is proved for $u=105p$, $p\ge421$ prime. The finite range is handled separately. For the entire family $p>7$ prime the divisibility property follows, and if the least valid shift is $210p$ then the maximal-divisor assertion holds and $p\le420$. Other moduli are not covered by this result. [Argument](两块重复-105p.md) · [Lean](proofs105/Cold.lean)
- For [Baker, Bereg, Miller and Sudborough, Conjecture 6](https://arxiv.org/abs/2612.20285v1), [a necessary condition](排列实验.md) rules out a class of local ordering rules. It does not settle the general conjecture.
- The exact ranks for Ding's word and the smaller leaf-removal example are computer-assisted results outside the formalized main statements. Source and verification notes distinguish these from the Lean theorems.

## Reproduce the proofs

With Git, elan and Lake installed, use the two projects independently. Their dependencies are pinned. No network publication is performed by the proofs.

```sh
cd proofs
lake exe cache get
lake build
cd ../proofs105
lake build Cold
```

The first project uses Lean 4.34.1 and mathlib v4.34.1. The second uses Lean 4.36.0 and the [upstream A380328 project](https://github.com/kxu9423-droid/mo516491-a380328-lean4/tree/86e268832fa489f5bd7d2d7c09403c9b4b244349). The main declarations report only `propext`, `Classical.choice` and `Quot.sound`. Finite data for the stabilizer proof are included and checked by kernel reduction.

Main declarations are `GraphTerms.answer`, `GraphTerms.formula_lower`, `GraphTerms.formula_attained`, `GraphTerms.equality_iff`, `Ding.answer`, `Spider.answer`, `Subsets.answer`, `Cold.cold_start_105`, `Cold.all_shifts` and `Cold.answer`. The individual source notes explain the definitions and proof boundaries.

## Reproduce the computations

Run from the repository root with Python 3.13. The two interval and subset checks use the standard library only.

```sh
python experiments/spider_small.py
python experiments/subsets.py
python -m pip install numpy sympy networkx python-flint
python experiments/graph_terms.py
python experiments/ding.py
python experiments/ding_rank.py
python experiments/two_blocks.py
```

The optional restricted search `experiments/permutation_search.py` also needs `python-sat`. The script `experiments/stabilizer_tables.py` regenerates the finite Lean tables and rewrites those files. It is unnecessary for building the supplied proofs.

Source comparisons and independent checks are recorded for [the graph problem](A402716复核.md), [Ding's word](Ding复核.md), [leaf removal](删叶复核.md), [the subset sequence](A400093复核.md) and [the two-block problem](两块重复复核.md). No human peer review is claimed.
