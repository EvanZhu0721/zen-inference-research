# A Representation Theorem for Sequential Information Costs

Yifan Zhu · Preprint

This note gives a direct Hahn–Banach proof of the representation that also appears in Theorem 3 of *The Calculus of Exact Generation*. Both papers use the three-state boundary example. Proposition 1 applies the representation to the range of compatible prices at a second prior. This application was developed during the internal review of the earlier working paper.

## Build and check

The LaTeX source is self-contained. From the extracted directory use Tectonic 0.17.0 and Python 3.10 or later with assertions enabled.

~~~sh
tectonic a-representation-theorem-for-sequential-information-costs.tex
python -B prices.py
~~~

The script uses rational arithmetic to check the opening example, the two extremal price schedules on selected experiments, and a finite grid of parameters. The paper proves the general interval result.

## Lean supplement

Use Lean 4.10.0 in a mathlib project built for this toolchain. From the project root run the following commands with the paths to the extracted files.

~~~sh
lake env lean /path/to/Reserve.lean
lake env lean /path/to/Face.lean
~~~

Reserve.lean formalizes abstract cancellation, support and integral recovery given approximation hypotheses. Face.lean checks inequalities used in the boundary example. The paper supplies the measure model, the construction of the approximations and the price-interval proof. The files were checked with a local mathlib build for Lean 4.10.0. The precise mathlib revision was unavailable.

AI systems assisted with derivations, checking and parts of the writing.
