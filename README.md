# Langton’s ant highway certificates

Can we get an eleven-square counterexample by changing Peiyuan Cai’s
[twelve-square start](https://github.com/Peiyuan-Cai/langton-ant-spiral-12/blob/6b82a159548e8b5914fdf0406af92279256d8164/seed.json)?

**Removing any two of Cai’s squares and adding one black square anywhere
on the grid always leads to the standard highway.** The same holds if
we keep any three of his squares and put a fourth anywhere. These are
computer-assisted results with written proofs and reproducible checks.

For three removals and two additions, we prove highway formation for
**43,560 families** in which both distances can grow independently.
Whether *every* pair of new squares works is open.

## Try an example

Remove (1,11) and (4,10). Add (−129,151). The highway begins after
117,053 moves. Move the new square to (−131,153) and it takes 117,365.
Every further shift by (−2,2) adds exactly 312 moves.

```sh
node extension/predict.cjs 318772675 -129 151
node extension/predict.cjs 318772675 -131 153
```

The number 318772675 [identifies the ten retained cells](certificates/README.md).
Paste [the first board](extension/examples/117053.json) or
[the second](extension/examples/117365.json) into the atlas’s
[Check a start](https://nasqret.github.io/langton/#check).
The [proof for all distances](extension/Far.md) explains the extra three
periods per shift.

## What has been proved?

| Result | Evidence |
| --- | --- |
| [One new square](extension/README.md) on each of 220 triples and 66 ten-cell subsets | 577,170 finite first encounters and 6,292 infinite rays, with an induction covering every distance |
| [Two new squares](pairs/README.md) on nine retained cells | 220 choices of retained cells, nine first channels and 22 second channels, with exact onset formulae |
| [An exact onset of 481](lean/Langton/Cai481.lean) | Unconditional Lean theorem covering 512 subsets and arbitrarily many further cells outside the walk |
| [Soundness of the one-square checker](lean/Langton/CheckFamily.lean) | Lean proves that passing the finite checks implies highway formation. The complete dataset has **not** been verified by the kernel. |

The ant starts at (0,0) facing north. Positive x is east and positive y is
north. Turn right on white or left on black, flip the current cell, then
advance one step. All unspecified cells are white. A standard highway
repeats [this 104-turn word](Proof.md) up to cyclic rotation, restores the
heading and moves two cells along each axis per period. Leaving every
bounded region is a separate [unboundedness result](https://github.com/barislabs/langtons-ant-unbounded).

## Reproduce the checks

Use Node.js 24. There are no npm dependencies. From the repository root run

```sh
node check.cjs
node check.cjs --all
```

The first command runs examples, regressions and rejection tests.
The second replays both complete computer-assisted studies and compares
their results with the supplied data. It takes longer. A failed certificate
stops the run. No simulation time limit proves an infinite claim.

With the [pinned Lean toolchain](lean/lean-toolchain) installed, run

```sh
cd lean
lake build
lake env lean Audit.lean
lake env lean Tests.lean
```

See [the Lean guide](lean/README.md) for the statements, data exporter
and outstanding proof obligations.

## Tools used

- **Lean 4.36.0 and Lake** built the project. Lean’s kernel checked the formal proofs.
- **Lean Doctor** checked the saved Lake build logs for errors. It is optional for reproduction.
- **Node.js 24** ran the certificate checks and generated the Lean inputs.
- **OpenAI Codex** assisted with the mathematics, implementation and independent AI review.

## Credit

**Baris Ari · BarisLabs** directed this investigation using OpenAI Codex.
AI agents developed the arguments, wrote the software and Lean proofs,
and performed separate checks. The reviews were by AI agents. No human
peer review is claimed.

Thanks to Bartosz Naskręcki for the [atlas and invitation](https://github.com/nasqret/langton/issues/1),
Peiyuan Cai for the start and Hao Ke for the method of treating distant
squares. See [sources, prior work and licences](SOURCES.md).
