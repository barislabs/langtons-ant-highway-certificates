# Three removals and two additions

Keep any nine of Cai’s twelve cells. Choose a first ray on which the ant
resumes the same highway direction after the encounter without an extra
return block. There are nine such rays per base. Then choose any one of
the 22 fresh rays on the resulting highway. Use the [standard initial
pose and colour rule](../Proof.md).

For the certified heads p, q and common displacement d, add the two cells

```text
p + n d       and       q + (n + m) d         n,m ≥ 0 independently.
```

Both are outside the original twelve and both are read. This gives
220 × 9 × 22 = 43,560 families. The two parameters vary the distance
to the first encounter and the additional travel to the second. They
do not cover all pairs in the plane.

## Exact onsets

The onset is a + b n + c m. The [joint induction](Pairs.md) explains
why two sets of extra blocks can be combined without altering the
colours read between insertions.

| b | c | Families |
| ---: | ---: | ---: |
| 104 | 104 | 43,246 |
| 104 | 208 | 220 |
| 208 | 208 | 81 |
| 312 | 208 | 5 |
| 312 | 312 | 8 |

The last three rows require an additional check on a returning walk.
[results.json](results.json) records these 94 cases.

Remove (2,−11), (4,10) and (9,4). Add (−91−2n,155+2n) and
(−222−2(n+m),280+2(n+m)). The first periodic turn is at
**122,998 + 312n + 312m**. The common reverse block begins at
83,706 on the anchor walk. The forward blocks begin at 100,897
and 114,782. These times precede any extra copies.

## Check or export a board

From the repository root run

```sh
node pairs/example.cjs 39 0 0
node pairs/example.cjs 39 2 5
node pairs/study.cjs --base 285218183
node pairs/study.cjs
```

The first two commands output [122,998](examples/122998.json) and
[125,182](examples/125182.json) in atlas format. Arguments are the
zero-based index in the 94 return cases, n and m. The calculator uses
arbitrary-precision integers, with the board on stdout and the prediction
on stderr. The atlas has finite resource limits.

The third command verifies the 198 families for one base and prints
one JSON object per family. The final command verifies all 43,560.
The slope fields `nSlope` and `slope` correspond to b and c respectively.
The proof uses [the one-addition lemma](../extension/Far.md).
The combined induction is a written argument, outside the Lean result.
