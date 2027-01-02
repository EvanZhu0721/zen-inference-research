# Lean proofs

[Home](../README.md) · [Setup and verification](VERIFY.md) · [Module index](MODULES.md) · [Economics supplement](../preprints/04-economics/README.md#lean-supplement)

The proof library covers selected results and intermediate steps. Each file states the assumptions used in its proofs. For a first run, follow [VERIFY.md](VERIFY.md) and check `leanrow` and `leanbill` together.

| Topic | Module | Example result |
|---|---|---|
| What the sampler remembers | [Record](leanrow/Record.lean) | `theorem2_all` gives an optimal feedback score for finite tables. |
| Paying for a first read | [Bill](leanbill/Bill.lean) | `prop3_checkpoints` gives the minimum read probability in two checkpoint models. |
| Paying for observations along a path | [GridPath](chain/GridPath.lean) | `grid_mean` evaluates the total price at the mean. |
| Sending an answer by a deadline | [Commitment](deadlines/Commitment.lean) | `two_deadlines` proves the minimum cost under erasure at two deadlines. |

## Finding a proof

Browse [all proof modules by name](MODULES.md). The directory above a file is its argument to [check.py](check.py). The checker also compiles local imports.

The [cancellation and support lemmas](../preprints/04-economics/Reserve.lean) and [boundary inequalities](../preprints/04-economics/Face.lean) accompanying the fourth preprint have [separate instructions](../preprints/04-economics/README.md#lean-supplement).
