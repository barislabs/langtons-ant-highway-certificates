# Reading a certificate

The [atlas snapshot](../twelve.json) supplies a coordinate order and Peiyuan
Cai’s seed. Its SHA-256 is checked by [replay.cjs](../replay.cjs). For
the **mask**, collect the 31 distinct points across all rows, sort by x
and then y, and number from zero. Bit i means that point i is black.
Only subsets of the first row are used for the results here. To list
the ten-cell masks run `node extension/predict.cjs list 11`.

## Channel tables

[channels.json](channels.json) contains 2,486 tables of 22 rows.

| Key | Count | State before the additional cell |
| --- | ---: | --- |
| Three- or ten-cell mask | 286 | One of the bases of the one-addition theorem |
| Nine-cell mask | 220 | A base of the two-distance theorem |
| Nine-cell mask, slash, first phase | 1,980 | That base with the first ray head added |

For instance, key `285218183/28` refers to a nine-cell base plus the head
whose first visit is at phase 28. A phase here is an offset from 0 to 103
in the block at the cutoff. It is distinct from the phase of the 104-bit
reference word.

Each row is `[phase, onset, ...insertionTimes]`. The insertion list has
length 0, 1 or 2. All times except the phase are measured from the
original start of the representative walk, before any extra blocks.
The first insertion is a reverse block and the second, if present,
is a forward block. Times are candidates. The verifier recomputes the
ray head and checks each guard, pose, word and preceding mismatch. A
first-read phase missing from its table prevents verification.

## Two distances

[pairs/results.json](../pairs/results.json) contains the 94 joint returns
and a row-major 3 by 3 matrix. Row r and column s, starting at zero,
give the number of families with r insertions per unit n and s per unit m.
The onset is `onset + nSlope*n + slope*m`. The checker independently
identifies which cases need the older difference, verifies their
`nInsertions` and compares the reconstructed records with the file.

For the examples, `ant` is the initial coordinate, `heading` is 0 for
north and `black` contains the initial black cells. All other cells are
white. The examples may be pasted directly into the atlas.

## Other finite data

The [early trials](../extension/Near.md) are recomputed from the first
visits rather than read from a list of onsets. The [Lean exporter](../lean/export.cjs)
also emits a time-indexed input with one entry for each prefix step and
one plan for each ray head. See the [Lean guide](../lean/README.md).
