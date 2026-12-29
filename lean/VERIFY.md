# Verifying the Lean proofs

Run these commands from `lean/` with Elan, Git and Python 3.10 or later.
[`lean-toolchain`](lean-toolchain) selects Lean 4.10.0 and
[`lakefile.lean`](lakefile.lean) pins mathlib4 to `v4.10.0`.

```sh
lake update
lake exe cache get
lake env python -B check.py --names
```

If Lean 4.10.0 is already on `PATH` and `LEAN_PATH` includes the compiled
libraries for that mathlib tag and its dependencies, run
`python -B check.py --names` directly. For a smaller check, use
`python -B check.py leanrow leanbill` in the same environment.

The full run rebuilds all proof modules in a fresh temporary directory,
following local imports and using one Lean worker per invocation. It then
imports all modules together. A successful run prints one `MODULE` line
per module. `--names` lists non-internal theorem names. The counts include
compiler-generated theorems and do not measure coverage.

The checker treats warnings as errors and rejects explicit local axioms,
public unsafe declarations and axiom dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`. It trusts the released Lean and mathlib
toolchains. Each conclusion depends on its stated hypotheses. Applying a
model to a particular program requires a separate argument.

| Module | Result |
| --- | --- |
| [Record](leanrow/Record.lean) | `theorem2_all` gives an optimal feedback score for finite tables. |
| [Bill](leanbill/Bill.lean) | `prop3_checkpoints` gives the minimum read probability for two checkpoint models. |
| [GridPath](chain/GridPath.lean) | `grid_mean` computes the total grid price at the mean. |
| [Commitment](deadlines/Commitment.lean) | `two_deadlines` proves the minimum cost under erasure at two deadlines. |
