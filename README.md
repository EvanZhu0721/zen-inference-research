# A Mathematical Theory of Generation

<a href="A-Mathematical-Theory-of-Generation-Volume-I.pdf"><img align="right" width="164" src="monograph/cover.png" alt="Volume I, The Information Cost of Exact Sampling"></a>

**[Volume I · The Information Cost of Exact Sampling](A-Mathematical-Theory-of-Generation-Volume-I.pdf)**<br>
Yifan Zhu & Zen Group · 543 pages · [Download PDF](https://github.com/EvanZhu0721/a-mathematical-theory-of-generation/raw/refs/heads/main/A-Mathematical-Theory-of-Generation-Volume-I.pdf)

How much of its input must a program read to give every possible answer the right probability?

A folded card shows either 49% or 51%. To say “yes” with exactly that probability, you only need to open the card **2% of the time**. To say which answer is more likely, you must open it **every time**. Page 20 gives the strategy and the proof.

The question grew out of work on [Zen](https://github.com/EvanZhu0721/zen), an inference engine for language models. The same cost problem arises when fetching weights from memory, asking a model for a prediction or buying information in stages.

<br clear="right">

[Chapter guide](monograph/README.md) · [Preprints](#preprints) · [Lean proofs](lean/README.md) · [Working papers](papers/README.md) · [Systems](systems/README.md) · [Technical reports](reports/README.md)

## Preprints

| | Paper | Question | Reproduce |
|---|---|---|---|
| 1 | [The Acuity of Exact Generation](preprints/01-acuity/the-acuity-of-exact-generation.pdf)<br>[10.5281/zenodo.25892683](https://doi.org/10.5281/zenodo.25892683) | How often must a sampler look at its input? What can it do with a fixed budget? | [Source and checks](preprints/01-acuity/) |
| 2 | [The Calculus of Exact Generation](preprints/02-calculus/the-calculus-of-exact-generation.pdf)<br>[10.5281/zenodo.25892689](https://doi.org/10.5281/zenodo.25892689) | How much work can a sampler save by remembering an earlier result? | [Source and checks](preprints/02-calculus/) |
| 3 | [Critical Exponents in Generation and Batched Bandits](preprints/03-bandits/critical-exponents-in-generation-and-batched-bandits.pdf)<br>[10.5281/zenodo.25892692](https://doi.org/10.5281/zenodo.25892692) | Why do the same powers appear in sampling and in decisions made in batches? | [Source and checks](preprints/03-bandits/) |
| 4 | [A Representation Theorem for Sequential Information Costs](preprints/04-economics/a-representation-theorem-for-sequential-information-costs.pdf)<br>[10.5281/zenodo.25892694](https://doi.org/10.5281/zenodo.25892694) | Which prices prevent a buyer from saving money by buying information in stages? | [Source and checks](preprints/04-economics/) |

[How the four papers fit together](preprints/README.md) · [Earlier economics manuscript](open/README.md)

## Reading paths

| Interest | Start here | Continue with |
|---|---|---|
| Foundations | Volume I, pp. 19–24, then Chapters 16–18 | [The price of one draw](papers/one-draw.pdf) and [exact sampling prices](papers/price-space.pdf) |
| AI inference | Chapters 6, 11 and 14 on weights, memory and bytes | [Partially read weights](systems/bits42-jets.pdf) and [speculative decoding](reports/single-chain-decoding.pdf) |
| Decision theory | Chapter 5 on comparing observations | [Information prices](preprints/04-economics/) and [decisions in batches](preprints/03-bandits/) |
| Formal proofs | [Set up Lean and check two examples](lean/VERIFY.md) | [Proof index](lean/README.md) |

The manuscripts are working drafts and preprints. AI systems assisted with derivations, checks and parts of the writing.
