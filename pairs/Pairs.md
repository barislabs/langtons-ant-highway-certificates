# Two independent distances on the same incoming highway

The rules, word and aligned difference are those of the [parent proof](../Proof.md).
Use the [one-cell induction](../extension/Far.md), including its first-read
partition and insertion lemma. All directions below are physical, with x east and y north.
The computation starts at the origin facing north on each nine-cell base B.
The two added sites are initially black. All unspecified sites are white.

## Two contacts

Write P = 104. At T, sixty periods after B's certified onset, choose any one of
the nine ordinary first channels for which the outgoing displacement equals
the incoming displacement d. Write p for its head. This means that, with
p + n d added, after T + P n moves its walk is the anchor for p at T, shifted
by n d and carrying an extra board difference X_n(D,−d) in the anchor frame.
Here D is B's aligned one-block difference at T, and
X_k(A,s) is the XOR of A + i s for 0 ≤ i < k. The guard for this first
channel says D − i d, for i ≥ 0, misses that anchor's whole suffix.

Now let V be sixty periods after the onset for B with p added. At V choose
**any** of the 22 fresh second channels, with head q. For n,m ≥ 0 add

    p + n d             and             q + (n+m)d.

The two heads are distinct. The second head projects strictly further along
the signed x-axis than every point in the first footprint at T. As q + j d
is fresh in the first anchor up to V for all j ≥ 0, the second site misses
the unperturbed prefix before T. It also misses the next n base blocks by
the strict projection inequality. In the translated first anchor, q + m d
then misses its entire prefix to V and the next m blocks, by the fresh-ray
test there. This also proves both sites are outside B. The first contact
is at T + P n plus the first phase. The second is at V + P(n+m) plus the
second phase. Both additions are read. The script checks all p,q by finite
replay and the monotone signed projection can also be used to compare to
the 12 original cells.

Let E be the aligned one-block difference at V on the first anchor. Translate
the actual state back by (n+m)d at V + P(n+m). Compared with the two-site
anchor at V, the position and heading agree, and the board difference is

    (X_n(D,−d) − m d) XOR X_m(E,−d).                              (1)

Indeed the first term is carried unchanged during the copied first-anchor
moves and the m blocks, then translated back. The second term is the ordinary
base-block identity at V. Toggling the new site at the common aligned position
q cancels in the difference. These statements use only prefixes before reads.

## Combining insertions

For each individual plan the [one-cell lemma](../extension/Far.md) certifies
the colours throughout the anchor segment up to the insertion, the inserted
block and the segment onward, ending with the entire outgoing highway.
Its guard is stronger than disjointness for a fixed number of XOR layers.
It checks the union of the rays for **all** layer indices j ≥ 0. Hence an
inactive packet X_k(A,s) translated a further l s for l ≥ 0 is also harmless
over the guarded segment. During another packet's insertion it translates
by the negative of the inserted displacement on each realignment. The
packets combine by XOR, so they need not be disjoint from one another.

Call the plan for E the m-plan and the plan for D the n-plan. A reverse
insertion has direction −d and a forward insertion has direction d. Each
insertion replaces its packet by the outgoing packet in the opposite
direction. Positions in the following schedule are times on the common
anchor, before extra blocks are inserted.

1. If all rays D − j d miss the entire two-site anchor from V, use only the
   m-plan. Its cumulative reverse displacement is between 0 and −m d, and
   a possible forward insertion undoes it. The inactive D packet thus
   always has offset −l d with 0 ≤ l ≤ m, including the final tail.
2. Otherwise compute a separate guarded plan for D on the same anchor.
   Both plans must have their reverse insertion at the very same time.
   Until then both packets in (1) are covered by their guards. Insert m
   reverse copies first. The D offset rises from −m d to zero while its
   guard covers the copied block. Then insert n reverse copies. The
   outgoing E packet, now pointing along d, gains offset 0 through n d.
   Its outgoing guard covers that same block. The D packet now points
   along d with zero offset.
3. If neither needs a forward insertion, keep these offsets forever. If
   the n-plan needs a forward insertion, insert its n copies first. The
   outgoing E offset falls from n d to zero. This is covered by its guard
   because the m-plan either has no forward insertion, or its forward time
   is at or after the n-plan's forward time. The D packet now points along
   −d. Finally, if the m-plan needs a forward insertion, insert its m
   copies. The D offset falls from zero to −m d, again along its guarded
   direction. This works also for coincident forward times. An m-only
   forward insertion when both plans returned is rejected.

All movements between insertions copy the corresponding anchor moves. At
each step the active packet has zero offset when its insertion starts. The
inactive packet misses every read, including the original copy of the block.
The described offsets stay on the guarded rays. The ordinary induction
for one insertion therefore applies without altering the other packet.
This proves agreement until the next event, then on the infinite suffix.
Each insertion ends on the anchor no later than its certified onset a, so
the final copied part includes the preceding colour mismatch. If the plans
have r and s insertions for n and m respectively, the exact onset is

    a + 104(1+r)n + 104(1+s)m.

## Verification boundary

[double.cjs](double.cjs) tests the old D rays on the finite second anchor
and the outgoing rays, using signed diagonal and parity classes. For the
remaining cases it calls olderPlan in [far.cjs](../extension/far.cjs) and checks the
schedule above. The individual guards are the same finite calculations as
in the earlier study. All packed computations are on representatives only.
In absolute coordinates, walks use at most 510,000 moves from the origin,
and the few translated board comparisons stay inside the signed packing
interval of width 2²¹ in y. No computer integer encodes unbounded n or m.
The joint induction is a written proof. The Lean checker in the sibling
directory covers the one-addition argument and its individual insertions.
It does not formalise the two-packet schedule here.
