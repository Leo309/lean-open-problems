# lean-open-problems

Results on open problems and conjectures, each with a proof checked by the
Lean 4 kernel. Only finished and verified results are kept here.

So far: five results on OEIS conjectures about the sum-of-divisors function σ.

| OEIS entry | Directory | Result | Status |
| --- | --- | --- | --- |
| A215926 | [`a215926/`](a215926/) | The first conjecture in OEIS A215926 is equivalent to the conjecture that every almost perfect number is a power of 2; the second conjecture follows from it | Lean-verified. Numerical search to 10^16 not formalized |
| A017666 | [`a017666/`](a017666/) | Coleman's conjecture in OEIS A017666 (if the denominator of σ(n)/n is practical, then n is practical) is equivalent to the nonexistence of odd multiply perfect numbers | Lean-verified |
| A007691 | [`a017666/`](a017666/) | Coleman's conjecture in OEIS A007691 (every multiply perfect number is practical) is equivalent to the same statement | Lean-verified |
| A050972 | [`a050972/`](a050972/) | Coleman's conjecture in OEIS A050972 (if the smaller member of a friendly pair is practical, so is the larger) is false: (42, 544635) is a counterexample, and there are infinitely many | Lean-verified. Minimality of the counterexample found by search, not formalized |
| A390815 | [`a390815/`](a390815/) | Both conjectures in OEIS A390815 hold: for n ≠ 3, σ(n) divides n! if and only if σ(n) is not prime | Lean-verified |

## Paper

Hao Li, *Scanning OEIS Conjectures with an AI Coding Agent and Lean: A Case
Study with Five Verified Results on the Sum-of-Divisors Function*:
[`paper/paper.pdf`](paper/paper.pdf), source in
[`paper/paper.tex`](paper/paper.tex). It describes the workflow and gives
human-readable proofs of all five results. The paper cites release
[`v1`](https://github.com/Leo309/lean-open-problems/releases/tag/v1) of this
repository.

## Checking the proofs

All results share one Lean project, pinned to Lean 4.36.0 and Mathlib v4.36.0.

```
lake exe cache get   # optional, downloads prebuilt Mathlib
lake build           # builds every result
lake build A215926   # builds one result
```

A result is accepted here only if its file builds with no `sorry` and its main
theorems depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Each result's README lists the main theorems and says exactly
which claims are formalized and which are not.

## Use of AI

The proofs, the Lean formalizations and the programs in this repository were
produced by Claude, an AI system developed by Anthropic, at the request of the
repository owner. Correctness of the formalized theorems rests on the Lean
kernel, not on the AI system. Statements of conjectures are taken from their
original sources, which are cited in each directory.
