# A second check by a finite overlap bound

This check uses an ordinary array, unit heading vectors and a different stopping
rule. It does not use the search, a packed grid, cyclic phase lookup or the ray
test. It takes only the initial black squares and a proposed first periodic turn
as mathematical input. The conventions are as in [Proof.md](Proof.md).

Let time `t` be the proposed onset. Replay the prefix and the next 104 turns.
Require a restored heading and a displacement `d = (±2, ±2)`. Take the coordinate
`s(x,y) = sign(d.x) x`, so adding `d` increases `s` by two. Let

- `m` be the least `s` among the cells read in this first block,
- `M` be the greatest `s` among all initial black cells, the origin and all cells
  read from time zero through this block,
- `K = floor((M − m) / 2) + 1`.

Check the identical turn word in each of blocks 1 through **K inclusive**, with
the original block numbered zero. Thus even the lowest point of block K in the
chosen direction lies strictly beyond M. Merely clearing the original board is
insufficient. The bound also accounts for interactions between successive blocks.

## Induction

Write `pᵢ` for the absolute position just before turn i of block zero.
In a putative repetition the corresponding position in block n is `pᵢ + nd`.
For n ≥ K its colour at time t is white by the bound on M. Its colour when
read is therefore the parity of two counts.

1. Earlier visits in the same block, at indices j < i with `pⱼ = pᵢ`.
2. Visits in previous blocks at lags h from 1 through n, at indices j with
   `pⱼ = pᵢ + hd`.

The second count has no terms at lags h ≥ K, since `s(pᵢ + hd) > M`.
Both counts are independent of n for n ≥ K. They give the actual colours in
the checked block K. Induct on subsequent blocks, and then within each block
on i. Equal previous turns give exactly the translated positions used in the
counts. The next colour and turn must therefore match block K. The heading and
displacement checks close the induction.

For t > 0 the preceding turn must differ from the last turn of block zero.
Otherwise the periodic suffix already starts at t − 1. A difference excludes
every earlier period-104 onset. The verifier constructs the reference word from
the blank-board certificate at 9,977 and accepts only rotations of it. The
[independent replay](extension/independent.cjs) also checks that the first
nontrivial match of the word with itself is at shift 104.

[replay.cjs](replay.cjs) uses a 512 by 512 array only during the finite replay.
It aborts on an out-of-bounds read or seed. The proof after the replay is on the
infinite grid. All coordinates, indices and counts in this calculation are exact
integers within the JavaScript safe range.
