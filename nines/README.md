# Adding one square to three or seven from a nine

Choose one starting board from [Bartosz Naskręcki’s 9](https://nasqret.github.io/langton/#9)
or Henrique Balieiro’s [9b](https://nasqret.github.io/langton/#9b) and
[9c](https://nasqret.github.io/langton/#9c). Keep **any three** or **any
seven** of its black squares. Put one more black square on any unoccupied
square of the integer grid, even one you just removed. Leave every other
square white.

**The ant always reaches the standard highway.** Start at (0,0) facing
north. East and north are positive. Turn right on white or left on black,
flip the square and move forward. The standard highway repeats
[the usual 104 turns](../Proof.md) up to cyclic rotation, with the heading
restored and a shift of two squares along each axis per period.

These are two cases of [Aussiemini’s broader result](https://github.com/Aussiemini/langton-spirals/blob/bb0dc0dfe235a260a9a633fe7ed9e69c376964f8/one-square.md).
We checked them separately with the JavaScript implementation here.
We also checked the specific five-square family below. This leaves the
general four- and eight-square questions open.

## Try it

Run from the repository root with Node.js 24. No npm dependencies are needed.

```sh
node nines/replay.cjs
node nines/replay.cjs --416
node nines/replay.cjs --all
```

The first command checks the two catalogues, two triples and a seven-square
reference. It also tests rejection of a missing ray and a bad insertion.
The second checks Aussiemini’s example. The last checks every triple and
seven-square reference. It prints each reference, the number of early
placements and the SHA-256 of its full receipt serialised by `JSON.stringify`.

* **Four squares.** Keep (3,4), (5,5) and (7,11) from 9b and add
  (−119,132). The highway starts after 7,154 moves. Each further shift
  of the fourth square by (−2,2) adds 104 moves.
* **Eight squares.** From 9 remove (3,4) and (3,14), then add (−131,145).
  The [example](example.json) reaches the highway after 96,766 moves.
  Each further shift of the added square by (−2,2) adds 208 moves.
  You can also paste the example into [Check a start](https://nasqret.github.io/langton/#check).

## Why 182 triples?

The [three boards](seeds.json) have the same seven squares in common
and each pair shares just those seven. Each nine gives 84 triples.
The 35 triples from the common seven occur three times, so we have
3 × 84 − 2 × 35 = 182 distinct triples. Similarly, the one shared
seven-square set leaves 3 × 36 − 2 = 106 distinct sets of seven.

| Final black squares | Distinct references | Early placements | Infinite rays |
|---|---:|---:|---:|
| 4 | 182 | 352,919 | 4,004 |
| 8 | 106 | 191,186 | 2,332 |

[The replay](replay.cjs) enumerates the subsets within each nine and
removes duplicates. Each reference has its own cutoff 60 periods after
its exact highway onset. We count initially white squares first read
before that cutoff and 22 infinite rays of later first reads. An addition
outside the entire trace leaves every turn unchanged. The fourth or eighth
square may be read before any of the retained squares. We impose no order
and exclude no placements. Different references can give the same final board.

These totals agree with [Aussiemini’s table](https://github.com/nasqret/langton/issues/1#issuecomment-8094254285).
We include the placements already covered by
[Oliver Boersma’s radius-ten result](https://github.com/oliverboersma/langtons-ant-4x4/tree/dec979e17e92633de1e5ded088970207a7bbfa14/near)
so the replay can stand on its own.

## Three insertions

[Aussiemini asked for a check](https://github.com/nasqret/langton/issues/1#issuecomment-8094254285)
of the following start, for every integer `n ≥ 0`.

```text
(2,7) (4,4) (5,8) (6,11) (−148−2n,−117−2n)
```

The exact highway onset is **174,207 + 416n** moves, with displacement
(2,−2) every 104 moves. The four fixed squares give a cutoff at move
25,003 with displacement (−2,−2). Moving the fifth square one step
along that ray adds 104 moves before contact. On the walk for `n = 0`,
the three additional blocks start at moves 82,839, 92,673 and 127,334.
Their displacements are (2,2), (−2,−2) and (2,2). Each contributes
another 104 moves per step along the ray.

The `--416` command checks the three specified insertion times against
the board differences below. It rejects a one-move change to the middle
time. The direct checks at depths 0, 1 and 16 are examples. The induction
on the inserted blocks gives the conclusion at every depth.

## Try another reference

For example, from a shell that writes UTF-8 files, run

```sh
node nines/check.cjs nines/triple.json > receipt.json
node nines/check.cjs --verify receipt.json
```

Set `black` to an array of distinct integer points. An optional `omit` array
lists initially white cells explicitly excluded from the claim. An optional
`options` object accepts `limit` (104–500,000 moves, default 500,000),
`depths` (candidate cutoffs in units of 104 moves after the base onset,
default `[60,120,240]`) and `maxInsertions` (0–6, default 3). The checker uses
the first valid cutoff geometry. A different cutoff or insertion budget can
certify a family left open by the defaults. Reference and excluded coordinates
are bounded in absolute value by 2²⁰ − 16 to keep the arithmetic exact.

Each `early` row is `[x,y,onset,firstRead]`. A null onset leaves the associated
point open. For a certified channel with head `q` and phase `p`, every addition
`q + n·shift` with integer `n ≥ 0` first affects the base path at
`cutoff + p + 104n` and has onset `anchorOnset + n·movesPerDepth`. Explicit
exclusions still apply. The stated displacement `outgoingShift` is the final
highway's block displacement. Cells outside the exact base trace retain its
onset. An unresolved channel identifies a whole ray where this run has yet to
supply a certificate. A missing base certificate prevents a partition of the
plane.

`status: "certified"` requires all 22 channels and every required early trial.
Other statuses give provisional coverage or an unresolved base. Verification
replays the supplied anchor and insertion times, recomputes the early trials
and requires the complete receipt. Its exit code is 0 for full certification,
1 for an invalid receipt and 2 for a consistent but incomplete receipt.

## Why the checks suffice

1. A verified base highway gives a repeating block with read set `F`,
   shift `d` and aligned board difference `D`. At the cutoff `T`,
   partition `F` into classes modulo `d`. Within each class let `h` be
   the forwardmost point. Check that the ray `h+nd`, `n≥0`, misses every
   earlier read and initial black cell. Check that from each other point of
   `F` up to `h-d` the intervening points belong to the prefix. Induction
   on the repeated block now assigns each late first read to exactly one
   of the 22 rays. The unperturbed prefix gives all other first reads.
2. Before the first read of the new cell the trajectories coincide. For
   each earlier contact, the trial starts from that shared configuration.
   The dense trial proves its infinite highway by checking consecutive
   translated blocks until their footprints have passed the initial and
   transient support in the horizontal direction. The required overlap
   count uses the actual extrema. The sparse fallback uses the explicit
   aligned-difference test against all future rays. A turn mismatch
   before the repeating word establishes the exact onset.
3. Before block `n`, the aligned base board differs from the original
   cutoff board by `X_n(D,-d)`, where `X_n(A,s)` is the symmetric
   difference of `A+js` over `0≤j<n`. At `T+104n`, the new cell is
   at `h` in this frame, so the same difference relates the perturbed
   trajectory to its anchor. Ordinary copying requires all archive rays
   to miss the anchor’s corresponding read sets, including its whole
   infinite tail.
4. If copying meets the archive, an insertion uses a 104-move anchor
   block with restored heading and displacement `s` in the current
   archive direction. For its before and after boards `C,C₁` set
   `D_s = C △ (C₁ − s)` and `A' = D_s △ (A − s)`.
   After `r` of `n` extra copies, align the board at the insertion
   pose. Its difference from `C` is
   `X_(n−r)(A,s) △ X_r(A',−s)`.
   Each copy follows the same block because both sets of archive rays miss
   the block footprint. Translating back by `s` cancels `D_s`,
   `A − s` and `A'`, proving the recurrence. After `n` copies the
   new archive `X_n(A',−s)` remains. Repeating this step for the checked
   insertions, then copying the certified tail, proves the affine onset.
   Each insertion ends by the anchor onset, leaving the last predecessor
   and its observed mismatch in the copied trace.

The finite searches only propose times. The exact ray and board conditions
justify the infinite conclusion. The receipt concerns the standard highway,
with the turn word defined in the [original proof](../Proof.md). The geometry and
anchor checks can fail even when the underlying statement is true. An
open check leaves infinite behaviour undecided. This result is computer-assisted.

See the [finite check](../extension/Near.md), [ray induction](../extension/Far.md)
and [sources, licences and AI disclosure](../SOURCES.md).
