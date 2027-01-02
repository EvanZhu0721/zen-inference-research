# Open problems

[Home](../README.md) · [Revised preprint](../preprints/04-economics/)

This directory preserves the five-page working paper. The revised six-page note adds a sharp price interval for buyers with different prior beliefs.

## [A Representation Theorem for Sequential Information Costs](sequential-information-costs/supports.pdf)

Yifan Zhu · Research manuscript · 2 January 2027

The paper studies the representation conjectured by [Bloedel and Zhong (2021, p. 22, note 34)](https://gtcenter.org/wp-content/uploads/2022/03/Bloedel_Zhong_StonyBrook22.pdf#page=23). It proves attainment on the original bounded domain and gives a counterexample to an extension across faces of the simplex.

[LaTeX source](sequential-information-costs/supports.tex) · [Reserve.lean](sequential-information-costs/Reserve.lean) · [Face.lean](sequential-information-costs/Face.lean)

From this directory, build with Tectonic 0.17.0.

```sh
tectonic sequential-information-costs/supports.tex
```

The Lean files cover cancellation, support, recovery under finite approximation hypotheses and inequalities for the boundary example. The paper supplies the measure-theoretic construction and limiting arguments. For Lean 4.10.0 and mathlib v4.10.0, follow the [setup instructions](../lean/VERIFY.md), then run from the repository's `lean/` directory.

```sh
lake env lean ../open/sequential-information-costs/Reserve.lean
lake env lean ../open/sequential-information-costs/Face.lean
```
