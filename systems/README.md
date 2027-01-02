# Inference and data access

[Home](../README.md) · [Zen inference engine](https://github.com/EvanZhu0721/zen) · [Technical reports](../reports/README.md) · [Working papers](../papers/README.md)

A six-bit weight can be stored in two parts. A program reads four bits first and fetches the remaining two only when they can affect the result. Which reads can it skip while preserving the probabilities of entire sequences?

Start with [Which weights must a sampler read?](bits42-score.pdf) for the mathematical question or the [three-page engineering brief](bits42-handoff.pdf) for measurements on quantized models. Volume I, Chapter 14 discusses how to translate reads into bytes.

## Weights and memory pages

| Manuscript | Pages |
|---|---:|
| [Which weights must a sampler read?](bits42-score.pdf) | 25 |
| [Exact sampling with partially read weights](bits42-jets.pdf) | 23 |
| [Exact softmax sampling in two rounds](bits42-tiles.pdf) | 10 |
| [Planning parameter reads before decoding](bits42-levels.pdf) | 17 |
| [The residual cost of exact softmax sampling](bits42-residuals.pdf) | 6 |
| [The price of one bounded softmax query](frequency-one.pdf) | 5 |
| [How often must an exact sampler ask twice?](frequency-two.pdf) | 9 |

## Sequences and stored state

| Manuscript | Pages |
|---|---:|
| [Exact decoding with a hidden KV record](bits42-kernel.pdf) | 8 |
| [Exact sampling without a KV cache](bits42-no_kv.pdf) | 20 |
| [The price of forgetting a paused generation](junction-leases.pdf) | 5 |
| [How much parallelism can exact sequence sampling buy?](cascade-paper.pdf) | 6 |

## Noisy observations and hidden parameters

| Manuscript | Pages |
|---|---:|
| [Exact softmax from one noisy score per item](bits42-noisy.pdf) | 9 |
| [Exact softmax sampling from noisy scores](bits42-clocks.pdf) | 15 |
| [Exact sampling with a hidden parameter](bits42-colors.pdf) | 16 |
| [The cost of coupling two unknown coins](bits42-gate.pdf) | 18 |
| [Exact sampling of positive polynomials](degree-paper.pdf) | 5 |

## Engineering briefs in Chinese

| Manuscript | Pages |
|---|---:|
| [4+2 渐进读取的成本、采样与状态](bits42-handoff.pdf) | 3 |
| [4+2 渐进读取与精确采样 · 交接简报](bits42-brief.pdf) | 2 |
| [4+2 阶段简报补充 · 整段精确采样与非线性传播](bits42-addendum.pdf) | 2 |
| [Zen 研究阶段简报 · 4+2 渐进读取和精确采样](bits42-stage2130.pdf) | 4 |
| [Zen 阶段简报与补充 · 4+2 渐进读取与精确采样](zen-progress.pdf) | 6 |
