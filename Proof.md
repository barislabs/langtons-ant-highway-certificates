# Certificate for the standard Langton highway

A start is a finite set of black cells in the integer plane. The ant is initially
at `(0, 0)` facing north. Positive `x` is east and positive `y` is north. At each
move it reads its current cell, turns right on white or left on black, flips the
cell, and advances by one. Time `t` is the state after `t` moves, before reading
the cell for move `t` in zero-based numbering.

The reference word is the sequence of colours read at times 9977 through 10080
inclusive on the blank board. Black is `1` and white is `0`.

```text
10110000110110000110000110100001011110000100100001111010000100001111010000101100111100110000110010110110
```

The blank board is one of the starts the verifier checks. The certificate tests
below establish that its word repeats indefinitely, with net shift `(-2, -2)`.
Other starts may enter this same highway at any cyclic phase and with either sign
on each component of the shift.

## The finite check

A certificate stores the onset `t`. Replay from the given start through move
`t + 103`. Write `B` for the black set at time `t`, `B₁` for the black set
104 moves later, `F` for the set of cells read in these 104 moves, and `d` for
the displacement of the ant. The verifier requires that the heading is restored,
each component of `d` is `±2`, and the word is a cyclic phase of the reference.

For a set `A`, write `A + v` for its translate by `v`, and use `△` for symmetric
difference. Form the aligned difference `D = B △ (B₁ − d)` and the future read
set `U = ⋃ₙ₌₀^∞ (F + nd)`. The test requires `D ∩ U = ∅`.

Every point of `D` belongs to the union of `B₁`, `B₁ − d`, and the set `P` of
cells read an odd number of times. This follows from `B = B₁ △ P`. On `P`, the
test amounts to checking that the colours of `B₁` at `q` and `q + d` differ.
Outside `P`, a discrepancy can arise only at a black cell of `B₁` or of `B₁ − d`.
The checker scans these finite supports and tests whether any discrepancy is in
`U`.

To test `q ∈ U`, reflect each axis according to the sign of the corresponding
component of `d`. In the reflected coordinates `(a, b)`, a forward translate
adds `(2, 2)`. The ray from a footprint cell contains exactly the points with
the same `a − b`, the same parity of `a`, and an `a` value at least as large.
For each pair consisting of `a − b` and parity, the least `a` among matching
members of `F` therefore represents the whole union of rays with that pair.

## Why it proves an infinite highway

Let `Cₙ` be the board before block `n` translated back by `nd` and set `C₀ = B`.
Suppose the ant starts the block at the expected translated position and heading,
and `Cₙ` agrees with `B` on `F`. During the block, it reads the same colours as
in the first block, including at revisited cells because it makes the same flips.
It therefore follows the translated first-block path, restores its heading and
advances by `d`. The next aligned board is `(Cₙ △ P) − d`, so

```text
Cₙ₊₁ △ B = ((Cₙ △ B) − d) △ D.
```

Starting with `C₀ △ B = ∅`, this recurrence expresses `Cₙ △ B` as the symmetric
difference of `D, D − d, …, D − (n−1)d`. Each term is disjoint from `F`, since
`D` is disjoint from every `F + jd` for `j ≥ 0`. This supplies the agreement
with `B` needed at each block and proves by induction that every block repeats
the 104-step trace with its prescribed translation.

The difference condition is necessary for the prescribed infinite repetition too.
Start one copy from `B` and a second from `B₁ − d` with the same position and
heading as the first copy. If the trace repeats forever with shift `d`, the
second copy is the first copy one block later, translated back by `d`. They have
identical future paths and reads. At the first visit to any cell of `U`, neither
copy has previously flipped that cell. Their equal reads give the equal initial
colours required by the difference test.

## Why the onset is exact

If the infinite word repeats from `t > 0` and the colour at `t − 1` equals the
colour at `t + 103`, the periodic suffix extends backwards by one move. The
headings at `t − 1` and `t + 103` then agree because the following headings
agree and the turns are equal. The preceding move also has the expected
translation. One can keep backing up while the predecessor colours match.
A mismatch rules out every earlier onset of the 104-periodic standard trace,
since any such onset would imply that predecessor equality. Thus the checker
requires `t = 0` or a mismatch. Discovery scans forward for this exact boundary
and independently checks the board condition there.

## Scope and arithmetic

The finite verifier allows at most 500,000 moves including the full certificate
block. If it cannot verify a certificate within this budget, the case remains
unresolved. The [one-addition](extension/README.md) and [two-distance](pairs/README.md)
arguments use the finite result at specified starts and prove the remaining
infinite families by induction.

The board uses a sparse set of integer keys `x * 2²¹ + y`. Initial coordinates
have absolute value at most `2²⁰ − 4`, and the ant advances at most 500,000
unit moves. All queried coordinates, including shifted queries, thus satisfy
`−2²⁰ ≤ y < 2²⁰`, and every packed key has absolute value below `2⁵³`.
Recovering `x` by `floor((key + 2²⁰) / 2²¹)` and then `y` is exact. The ring
buffer holds the 104 moves and their predecessor. The last 20 colour bits
index candidate phases. These windows are checked to be unique on loading,
and the verifier explicitly compares the other 84 bits.
