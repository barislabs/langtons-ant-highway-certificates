# Langton’s ant highway certificates

How much would we have to change one of the three nine-square starts
to get down to eight?

Choose [Bartosz Naskręcki’s 9 or Henrique Balieiro’s 9b or 9c](nines/seeds.json).
Start at (0,0) facing north.

* **Keep any seven** and put an eighth anywhere else on the grid.
  The ant always reaches the standard highway.
* **Keep any three** and put a fourth anywhere else.
  Again the ant always reaches the standard highway.

So an eight-square counterexample would need at least two squares
outside each of the three starts. We still don’t know whether one exists
or whether every four-square start reaches the highway.

[Aussiemini’s result](https://github.com/nasqret/langton/issues/1#issuecomment-8094254285)
covers every proper subset, with an exception for restoring the original
nine. Our [independent JavaScript check](nines/) covers the four- and
eight-square rows and the five-square example with three insertions.
The proof is computer-assisted.

With Node.js 24 and no npm dependencies, run the examples, the
three-insertion check and the complete four- and eight-square replay
from the repository root.

```sh
node nines/replay.cjs
node nines/replay.cjs --416
node nines/replay.cjs --all
```

## Peiyuan Cai’s twelve-square start

Can we get an eleven-square counterexample by changing Peiyuan Cai’s
[twelve-square start](https://github.com/Peiyuan-Cai/langton-ant-spiral-12/blob/6b82a159548e8b5914fdf0406af92279256d8164/seed.json)?

**Removing any two of Cai’s squares and adding one black square anywhere
on the grid always leads to the standard highway.** The same holds if
we keep any three of his squares and put a fourth anywhere. These are
computer-assisted results with written proofs and reproducible checks.

## What if we remove three squares and add two?

Keep any nine of Cai’s squares and add two distinct black squares outside
the original twelve. Let the ant start at (0,0) facing north.

Suppose the ant first reaches one of the new squares at least **6,240 moves
after the nine-square board would have started its highway**. If it first
reaches the other square within the next **104 moves**, the eleven-square
board always reaches the standard highway.

This gives [130,460 infinite families](window/). In each family we can move
both new squares together by any non-negative multiple of the nine-square
highway’s displacement. The [computer-assisted proof](window/Proof.md)
uses induction on that distance.

In [this example](window/interop-24/stride-18-exception.json) the ant
reaches the two new squares at moves 8,879 and 8,921. The highway begins
at move 87,519. Oliver Boersma’s and Bartosz Naskręcki’s checkers gave
the same exact onset for all [nine examples](window/interop-24/samples.json).
These checks cover individual boards. The induction covers every distance.

The [earlier 43,560 families](pairs/) allow the two distances to vary
independently under different conditions. We report the counts separately.
Whether every pair of additions works remains open.

## Can you help check the Lean proof?

We’re formalising the **one-addition result for Cai’s start** in Lean. If you have Lean
4.36.0 and a few minutes, I’d be grateful if you could try the
[small reproduction test](contribute/) and let me know your operating
system, how long it took and whether it passed.

The test uses one completed batch. We can split its 27 parts between
machines. We still rebuild and check every part ourselves, so this gives
us an independent check without shortening the main computation.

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

The table below concerns Cai’s twelve-square start. The
[checks on the three nines](nines/) are separate.

| Result | Evidence |
| --- | --- |
| [One new square](extension/README.md) on each of 220 triples and 66 ten-cell subsets | 577,170 finite first encounters and 6,292 infinite rays, with an induction covering every distance |
| [Two new squares](pairs/README.md) on nine retained cells | 220 choices of retained cells, nine first channels and 22 second channels, with exact onset formulae |
| [Two new squares reached within 104 moves of each other](window/README.md) under the late first-contact condition above | 130,438 direct schedules and 22 families treated by residue classes |
| [An exact onset of 481](lean/Langton/Cai481.lean) | Unconditional Lean theorem covering 512 subsets and arbitrarily many further cells outside the walk |
| [Soundness of the one-square checker](lean/Langton/CheckFamily.lean) | Lean proves that passing the finite checks implies highway formation. The complete dataset has **not** been verified by the kernel. |

The ant starts at (0,0) facing north. Positive x is east and positive y is
north. Turn right on white or left on black, flip the current cell, then
advance one step. All unspecified cells are white. A standard highway
repeats [this 104-turn word](Proof.md) up to cyclic rotation, restores the
heading and moves two cells along each axis per period. Leaving every
bounded region is a separate [unboundedness result](https://github.com/barislabs/langtons-ant-unbounded).

## Reproduce the checks

For the three nines, use `node nines/replay.cjs --all` and
`node nines/replay.cjs --416`. The commands below concern Cai’s start.

Use Node.js 24. There are no npm dependencies. From the repository root run

```sh
node check.cjs
node check.cjs --all
```

The first command runs examples, regressions and rejection tests.
The second replays the original one- and two-addition studies for Cai’s start and compares
their results with the supplied data. It takes longer. A failed certificate
stops the run. No simulation time limit proves an infinite claim.

Run the 104-move two-addition checks separately with Python 3.10+ and Node.js 24.
The first command checks the window counts, the exceptional families and
the examples. The second also replays every direct schedule.

```sh
python -B window/check.py --quick
python -B window/check.py
```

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
- **Python** runs the two independent certificate tools and the Lean reproduction test.
- **OpenAI Codex** assisted with the mathematics, implementation and independent AI review.

## Credit

**Baris Ari · BarisLabs** directed this investigation using OpenAI Codex.
AI agents developed the arguments, wrote the software and Lean proofs,
and performed separate checks. The reviews were by AI agents. No human
peer review is claimed.

Thanks to Bartosz Naskręcki for the [atlas and invitation](https://github.com/nasqret/langton/issues/1),
Peiyuan Cai for the start and Hao Ke for the method of treating distant
squares. See [sources, prior work and licences](SOURCES.md).
