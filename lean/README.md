# What Lean checks

Use Lean 4.36.0 with its bundled libraries. The toolchain is pinned.
Run these commands in this directory.

```sh
lake build
lake env lean Audit.lean
lake env lean Tests.lean
```

## The exact 481-move result

Begin with the black square (−2,1). Keep any subset of the nine cells

```text
(1,9)  (1,11)  (2,-11)  (2,11)  (3,-10)  (4,10)  (9,-2)  (9,4)  (11,-1)
```

This gives 512 starts from Cai’s board. One may further add any finite
number of cells with **x > 4 or y < −6**. Each such start has first
104-periodic turn at **481**, phase 103 of the reference word and
displacement (−2,2). The pose and rules are those of the [main result](../Proof.md).

The theorem [cai481_add_allowed](Langton/Cai481.lean) quantifies over
lists of additions. The 512 count is the number of subsets of the nine
optional cells. The more general `cai481_add_offTrace` allows every
extra site missed by the singleton trajectory.

Lean proves that a finite list-based replay agrees with the physical
model, checks a block and its entire forward footprint, and shows the
reads at times 480 and 584 differ. Therefore the suffix cannot begin
earlier. No external table or numerical hypothesis is needed.

## The general one-addition checker

- [Physical](Langton/Physical.lean) defines the ant and proves locality
  and translation. [Insertion](Langton/Insertion.lean) handles any
  number of copies of a block, including the aligned board differences.
- [Standard](Langton/Standard.lean) fixes the observed reference word and
  the seed. [Highway](Langton/Highway.lean) derives the infinite highway
  from a single block with the required guards.
- [Coverage](Langton/Coverage.lean) and [Guards](Langton/Guards.lean)
  reduce the first reads and translated ray tests to finite data.
- [Family](Langton/Family.lean), [CheckPlan](Langton/CheckPlan.lean) and
  [CheckFamily](Langton/CheckFamily.lean) compose these steps.
- [Example](Langton/Example.lean) runs the general block checker in the
  kernel on a concrete 13-cell highway frame. Run `node derive-example.cjs`
  to reproduce its coordinates from the observed blank walk.

**The full family is conditional in Lean.** The theorem
`Langton.checkCai_sound` assumes a proof of `checkCai entries = true`.
The finite checker is proved sound. This repository does not supply
the kernel proof that the complete input passes it. The numerical delay
bounds and simultaneous two-distance argument also remain outside Lean.

## Regenerate the inputs

Use Node.js 24. In a shell with UTF-8 redirection, after the build, run

```sh
node export.cjs all > .lake/CaiData.lean
lake env lean -j2 -o .lake/build/lib/lean/CaiData.olean .lake/CaiData.lean
lake env lean DataTests.lean
```

The exporter creates `CaiData.entries`. For a smaller sample use
`node export.cjs 318772675 > .lake/OneBase.lean` and then
`lake env lean .lake/OneBase.lean`. Sample counts are 1, 19,962 and 22.

[DataTests.lean](DataTests.lean) is an interpreter test. It independently
replays the 286 base walks, checks classifications for 3,251,455 prefix
times including 577,170 first encounters, and tests the base words,
poses and 6,292 heads. It does not verify every perturbed walk and cannot
discharge the assumption in `checkCai_sound`.

The kernel checks include `decide +kernel` for concrete goals. The
reported axiom dependencies are confined to `propext`, `Classical.choice`
and `Quot.sound`. No proof uses `native_decide`.
