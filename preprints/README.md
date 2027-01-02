# Preprints

[Home](../README.md) · [Volume I](../A-Mathematical-Theory-of-Generation-Volume-I.pdf) · [Working papers](../papers/README.md)

Yifan Zhu

Each directory contains the paper, its self-contained LaTeX source and instructions for running the accompanying checks.

| | Preprint | Pages | Files |
|---|---|---:|---|
| 1 | [The Acuity of Exact Generation](01-acuity/the-acuity-of-exact-generation.pdf) | 44 | [LaTeX](01-acuity/the-acuity-of-exact-generation.tex) · [Checks](01-acuity/README.md) |
| 2 | [The Calculus of Exact Generation](02-calculus/the-calculus-of-exact-generation.pdf) | 24 | [LaTeX](02-calculus/the-calculus-of-exact-generation.tex) · [Checks](02-calculus/README.md) |
| 3 | [Critical Exponents in Generation and Batched Bandits](03-bandits/critical-exponents-in-generation-and-batched-bandits.pdf) | 12 | [LaTeX](03-bandits/critical-exponents-in-generation-and-batched-bandits.tex) · [Checks](03-bandits/README.md) |
| 4 | [A Representation Theorem for Sequential Information Costs](04-economics/a-representation-theorem-for-sequential-information-costs.pdf) | 6 | [LaTeX](04-economics/a-representation-theorem-for-sequential-information-costs.tex) · [Checks](04-economics/README.md) |

## How the results fit together

1. **Acuity** gives the least expected number of queries in the worst case for drawing one exact sample. The paper constructs an optimal sampler and studies what happens when many draws share a hard budget.
2. **Calculus** gives the sampler a private observation before it starts. A draft it can revise and a word it has already sent can have different values.
3. **Critical Exponents** takes up Theorem 5 and Proposition 4 of Acuity. It identifies a common scaling rule for sampling and a Gaussian decision problem in which feedback arrives in batches.
4. **Sequential Information Costs** proves the representation in Theorem 3 of Calculus directly. Proposition 1 then gives the exact range of prices that buyers with different initial beliefs can face.

Theorem 3 of the second paper and Theorem 1 of the fourth are the same result. They share a boundary example. The [earlier economics manuscript](../open/README.md) preserves the original proof and its Lean supplements.

## Reproduction

Build each manuscript from its own directory with Tectonic 0.17.0. Run the Python examples with assertions enabled. The numerical optimization in the third paper can report `optimal_inaccurate` on larger instances. Treat those values as approximate. The fourth paper includes two Lean modules for selected steps of its proof.
