# Distant addition of one black cell

Use the [parent conventions and standard highway word](../Proof.md). In particular,
coordinates point east and north, time `t` is the state after `t` updates, and the
ant starts at the origin facing north. Let `S` be a ten-cell subset or a three-cell
subset of the [pinned Cai start](../twelve.json). An addition at `q` starts from
`S ∪ {q}`. All translates and set additions below refer to the full integer plane.

The checker covers every additional cell whose first read by the unperturbed
ant occurs at or after `T = t + 60·104`, where `t` is the exact onset for `S`.
Every cell outside the entire unperturbed trace leaves the trace unchanged.
The companion finite replay covers the cells read before `T`. The far checker
allows arbitrarily large coordinates through the set identities below. It only
simulates bounded representatives and checks their finite certificates.

Hao Ke's [universal one-black proof](https://github.com/kehao95/langtons-ant-core/blob/b3429c25c33519c14f58f0a7171a857092bbd4cc/one_black/PROOF.md)
(proof-document blob `d3b4a17bdb7b8abd523eb984881d3f8ad6c4b17c`) supplies the
22-channel viewpoint and the treatment of reverse scattering by translating
and cancelling difference layers. The checks here use the actual aligned boards
of the Cai subsets. A common insertion identity also handles an anchor that
traverses a second, forward block before its final highway.

## First-read channels at the cutoff

Let `B` be the unperturbed board at `T`, `d` its highway displacement in 104
moves, and `F` the set of cells read during those moves. The checker confirms
the base highway, so block `n ≥ 0` reads `F + nd` starting at `T + 104n`.

Partition `F` by equivalence under integer multiples of `d`. For each class
choose its furthest member `h` in direction `d`. The checker finds 22 classes.
It tests that all the rays `h + nd`, `n ≥ 0`, miss the reads before `T` and the
initial black cells. For each `p ∈ F` with `p = h − jd`, `j > 0`, it checks
that `p, p+d, …, h−d` all occur among the reads before `T`.

Consequently, the first read of `h + nd` is at the translated first read of `h`
in block `n`. Prior blocks reach at most `h + (n−1)d` on its class. Every other
point of `F + nd` is `h + (n−j)d` with `j > 0`. For `n ≥ j` it was read in
block `n−j`. For `n < j` it is one of the checked prefix cells. Thus the 22
families enumerate every late first read exactly once. Before that first read,
adding `h + nd` changes no move of the unperturbed ant, including throughout
the interval leading up to `T + 104n`.

## The initial difference after extra forward blocks

Write `△` for finite symmetric difference and `P` for the set of cells read
an odd number of times in one block. If a block starts from board `B` and
advances by `d`, its next aligned board is `(B △ P) − d`. Set

```text
D = B △ ((B △ P) − d)
X_m(A, s) = △_{0 ≤ j < m} (A + js).
```

Here `X_0(A, s)` is empty. The repeating base block and the aligned-board
recurrence in the parent proof give `B △ X_n(D, −d)` in the frame translated
back by `nd` at time `T + 104n`. Adding `h + nd` puts the extra black cell
at `h` in this frame. The ant's position and heading now match the anchor
trajectory which starts from `S ∪ {h}` and reaches time `T`. Its board there
is `B ∪ {h}`. The two boards differ by `X_n(D, −d)`.

If the union of rays `D − jd`, `j ≥ 0`, misses the complete anchor trajectory
from `T`, all reads, turns and positions agree with the translated anchor
from this time onwards. A certified anchor with exact onset `a > T` therefore
has exact onset `a + 104n` at depth `60+n`.

## Inserting one block per extra period of depth

Suppose that at some anchor time `b` the ant poses agree in the chosen frame
and the boards differ by `X_n(A, s)`. Suppose the anchor's next 104 moves restore
the heading and advance by `s`, and call their read set `G` and odd-read set `P_s`.
Write `C` for the anchor board at `b`, and set

```text
D_s = C △ ((C △ P_s) − s)
A' = D_s △ (A − s).
```

Assume every `A + js` and `A' − js`, `j ≥ 0`, misses `G`. These are sufficient
to execute `n` extra copies of the anchor block. After `r` of these copies, in
the frame translated back by their total displacement `rs`, the board is

```text
C △ X_{n−r}(A, s) △ X_r(A', −s),    0 ≤ r ≤ n.
```

This is the incoming board for `r = 0`. At each `r < n` the two difference
sets miss the block's reads, so the ant follows the anchor block. Pulling the
result back by `s` replaces `C` by `C △ D_s`. It replaces `X_{n−r}(A, s)` by
`(A − s) △ X_{n−r−1}(A, s)` and `X_r(A', −s)` by
`A' △ X_{r+1}(A', −s)`. The three terms `D_s`, `A − s`, and `A'` cancel,
proving the formula. At `r = n` the ant is aligned with the anchor pose at
`b` again. The remaining difference is `X_n(A', −s)`, so the anchor suffix
starting at `b` can be copied for as long as the new rays miss its read sets.
In particular this suffix begins with the anchor's original copy of `G`.

For the reverse case use `A=D` and `s=−d`. The checker requires `D − jd`
to miss the anchor prefix from `T` through the reverse block. After `n` extra
reverse copies, the position's net shift from the anchor is zero and the
remaining layers use `L = D_{−d} △ (D + d)` in direction `d`. When all the
rays `L+jd` miss the suffix from `b`, including the final highway, this proves
the exact onset formula `a + 208n`.

When the anchor has a second insertion at time `c ≥ b + 104`, its 104-step
displacement is `d` and it restores the heading. The `L + jd` rays must miss
every read from `b` through this forward block. This includes the original
reverse block and all intervening reads. The same identity with `A=L` and
`s=d` gives the remaining layers `M = D_d △ (L − d)` in direction `−d`.
The `M − jd` rays must miss the suffix from `c`, including the forward block
and final highway. The far start then reaches the exact onset at `a + 312n`
with net translation `nd` relative to the final anchor highway.

Each checked insertion block ends by the anchor onset `a`. The final copied
segment includes the read immediately preceding `a`. That read differs from
the last read in the first certified block, as checked by the parent onset
criterion. The same disagreement occurs at the corresponding translated times
in the far run. This proves exactness for each delay formula.

## Finite checks and interface

The checker reads the anchor onset and insertion times from the certificate table. It
replays the anchor from `T`, checks the word, heading and disagreement immediately
preceding the candidate onset, and checks stability through the aligned-board
difference test. It checks each claimed inserted block for its word, restored
heading and signed displacement. All the guard tests use integer ray geometry.

For each ray family, reflecting the axes to make its step `(2,2)` gives a
diagonal, a parity and a least forward coordinate for each class. This decides
whether one of its points lies on a ray. Parallel rays intersect according to
class, relative orientation and head order. For perpendicular steps `u, v`,
the checker solves `p + ku = q + lv` using determinants and accepts an
intersection exactly when `k` and `l` are both non-negative integers. Application
of these tests to the final repeating block covers all its future translates.

The finite replays use the same integer bounds and packed coordinate convention
as the parent study. The far-cutoff replay adds at most 6,240 moves to the base
certificate replay. Translating terms in `D`, `L` and `M` uses alternating
shifts, so each initial coordinate moves by at most two units on each axis.
Every queried `y` is between `−2²⁰` and `2²⁰−1`, and packings and finite shifts
are below the safe-integer bound. The computed determinants are small integers
and division in the perpendicular test is by `8` or `−8`.

`require('./far.cjs').far(black, t, tag)` uses the [certificate table](../certificates/README.md)
for the specified tag. It returns `depth`, the base `shift`, and
22 `channels` sorted by first-read `phase` within the block at `T`. For each
channel it returns the anchor position `q`, `anchorOnset`, `movesPerDepth`,
the `outgoingShift`, and the absolute times and displacements of any
`insertions`. For every integer `n ≥ 0`, the additional cell `q + n·shift`
has the exact onset `anchorOnset + n·movesPerDepth`. The onset remains `t`
for cells never read on the unperturbed path. An addition at an already-black
initial cell also leaves the start unchanged.
