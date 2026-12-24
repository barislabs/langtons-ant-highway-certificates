# Why the finite checks cover every distance

Use the conventions and hypotheses in the [statement](README.md).
Write + for translation of a set of black cells and △ for symmetric difference.
Two boards with the same pose make the same moves as long as every read
avoids their difference. Flipping the same cell on both preserves that difference.

## A highway certificate

At a proposed onset let the board be B and the next 104 reads have footprint F.
The checkers replay the block, check the cyclic word, restored heading and
diagonal shift d, and compute D = B △ (B₁ − d), where B₁ is the ending board.
They test that D misses F + jd for every integer j ≥ 0. This test is finite.
For each point of D and each point of F, solve for a common non-negative
integer j in the two coordinates.

Write Xₙ(A,v) for the symmetric difference of A + jv over 0 ≤ j < n.
After n blocks, translated back by nd, the pose is the starting pose and
the difference from B is Xₙ(D,−d). Indeed, this difference misses F, so
the next moves copy the block. Translating back by one more d shifts each
old layer by −d and introduces D. This proves induction and infinite
continuation. A preceding turn that disagrees with the periodic word also
certifies minimality when an exact onset is required.

## Why the list of pairs is complete

For each of 220 nine-square boards the verifiers check its exact onset t
and the block at T = t + 60 × 104. Use F and D at T from here on.
Before first encounter neither new square affects any move. Divide u − T by
104 to get depth n and phase i. Thus the first square is p + nd with p the
phase-i read of the base block. A repeated position in that block cannot
be a new contact. For an otherwise eligible p seen before T the checks find
p + kd in F with k = 1 or 2. Hence p + nd was visited in block n − k.
These blocks exist even at n = 0, as T is 60 blocks into the highway.
For the remaining heads the entire ray misses all pre-T reads and the
original twelve, and p + kd misses F for all k ≥ 1. There are exactly 22
fresh heads per board.

Place the first square at its anchor p. All reads from T through T + i + 104
inclusive miss D − jd for all j ≥ 0. The first square translates with the
walk and cancels in the aligned difference. Therefore this whole part of
the one-addition walk copies at depth n. The two-addition walk follows it
until the first read of the second square. Each of the next 104 reads
after the first encounter gives a candidate q. Discard a repeat since T
or a position with q + kd in F for k = 1 or 2. All remaining q pass the
same pre-T, original-twelve and prior-block tests as p. Thus the proposed
pairs have exactly the stated encounters.

| First-only direction | Candidates | Repeats | Earlier blocks | Fresh |
|---|---:|---:|---:|---:|
| Perpendicular | 275,080 | 172,881 | 27,724 | 74,475 |
| Same or opposite | 228,280 | 154,652 | 17,643 | 55,985 |

The intersection of the eleven black cells with the original twelve recovers
the base. The first contact recovers n and i and the other position then
recovers q. This proves there is no double counting.

## How to copy the altered walk

For a schedule of stride k with anchor depth r write n = r + km, e = kd.
At T + 104r the base board is B. Run for 104k more steps to obtain B₁ and
set A = B △ (B₁ − e). At T + 104n translate the board back by me.
The pose agrees with the anchor at T + 104r and the difference is
Xₘ(A,−e) by the same block identity. The two new squares at p + rd and
q + rd are still unread and cancel against the same squares on the anchor.

An insertion specifies a block of positive length L on the paired anchor.
Let its actual displacement be v, matching the incoming layer direction,
and require the heading to return. For its start and end boards C and C₁ put

    A′ = C △ (C₁ − v) △ (A − v).

After j extra copies the aligned difference is

    X_{m−j}(A,v) △ X_j(A′,−v).

For j < m the incoming and outgoing rays miss every read in the block.
The walk copies it, preserving the difference. Pulling back by v shifts
the layers, leaving A − v and the change C △ (C₁ − v) to form A′.
At j = m the incoming layers have disappeared. The original block can
now be followed with outgoing layers alone. The guards cover the reads
before and between insertions as well as the entire infinite last footprint.
A final ray meeting is decided by integer intersection of diagonal rays,
including divisibility, direction and non-negative parameters. This proves
a highway for all m. A simulation of a few values of m would not suffice.

## Witnesses

The [perpendicular](audit-cross/verify.cjs) and
[same and opposite](audit-directions/verify.cjs) checkers together verify
130,438 schedules with k = 1, r = 0. For the other 22, the
[residue checker](audit-residues/verify.cjs) checks 94 stride-six schedules
and 114 stride-eighteen schedules. Per family, these partition the 18
residues. In total 94 × 3 + 114 = 396 classes. The
[12 depths below their progressions](audit-residues/verified.json) have
direct infinite-tail certificates. The checker verifies all 546 inserted
blocks in this part. Together these cases exhaust every n ≥ 0.

The mask is the bit set in the lexicographically sorted union of the atlas
coordinates, starting at bit zero. Each line in a rows file records one
nine-cell base, the cut and drift, then the contact and insertion evidence.
The pairs directories retain just the masks and coordinates used to cross-check
overlap with earlier fixed-site work. Those overlap counts play no role in
the induction.
