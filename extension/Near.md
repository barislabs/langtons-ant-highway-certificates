# Reducing the finite part to first encounters

Fix a finite black set B. The ant starts at the origin facing north. Turn
right on white, left on black, flip and advance. East and north are positive.
Time t is the number of completed moves. The turn at t reads the cell
under the ant before move t + 1.

Consider an initially white cell q, and compare B with B ∪ {q}. Up to the
first read of q on the run from B the two paths agree. This follows by
induction since both runs have performed the same flips at every visited
cell, and the only initial difference is q. If q is never read, the two
turn sequences agree forever. If q was already in B, the union changes
nothing. For statements about exactly one *new* cell we omit this latter case.

## Complete enumeration before a given time

For a cutoff T, follow the unmodified ant for moves 0 through T − 1.
At each first read of an initially white cell, copy the entire current
board, change just that cell to black and run the resulting trial, keeping
the original position and heading. The shared prefix and this trial are
exactly the run from the modified initial set. Each relevant q appears once
within a given base. Choosing a different base can describe the same final
board. Counts of trials therefore refer to pairs (B,q).

The split is by first read time. It places no distance restriction on q.
[Far.md](Far.md) handles first reads from T onwards on the periodic part of
the base path. Together with the never-read case above this covers the plane.

## Why a successful trial is conclusive

The trial checks consecutive blocks of 104 moves starting at contact.
A potential first block has the standard blank-grid word up to cyclic
rotation, the same incoming and outgoing heading and displacement (±2,±2).
The first 20 bits identify a unique phase, checked at module initialisation.
The remaining 84 bits are tested explicitly. Further blocks must have the
same phase. The deterministic turns restore the same heading and give the
same displacement each time. Any failed test restarts the search.

The trial maintains bounds on x over every initial black cell, including q,
and every read up to the end of the candidate block. If the shift is east,
use the greatest such x minus the least x read in this block. If west, use
the greatest x of the block minus the least x overall. For this difference
D the verifier checks floor(D/2) + 1 **additional** identical blocks. The
[finite overlap argument](../Window.md) proves that all later reads repeat.
An equal preceding turn at distance 104 extends the periodic suffix by one
move. The checker walks back across the prefix while this is true. A mismatch
excludes any earlier onset. This yields the exact initial index of the
periodic turn sequence, even if it precedes the first candidate block.

## Implementation limits

[near.cjs](near.cjs) stores a finite replay in a square array. It checks all
accesses and reserves the first column as a guard against wrapping between
rows. Changing y moves by one whole row. The initial grid has side 512.
A boundary hit discards that base's partial results and retries on a grid
of side 1,024. A second failure aborts the check. Work arrays are reused.
Before every trial the full grid is copied and the trial overwrites the log
from the contact time onward. Every earlier entry is the base prefix.
Any trial still unresolved after the last full block within 500,000 total
moves stops the run. No timeout or boundary hit counts as evidence of a
highway. Neither the cap nor the array bounds limit the infinite conclusion.
