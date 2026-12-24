# One added square anywhere

Let C be Peiyuan Cai’s twelve black cells, as listed in row one of
[the pinned atlas data](../twelve.json).

```text
(-2,1)   (1,9)   (1,11)   (2,-11)  (2,-3)  (2,0)
(2,11)   (3,-10) (4,10)   (9,-2)   (9,4)   (11,-1)
```

Start from any three or ten cells of C and add a black square at any
initially white site of the integer plane. With the [specified ant pose
and rule](../Proof.md), the standard highway always forms. The new square
may restore a removed cell. Consequently an eleven-cell counterexample
in this frame would need at least two cells outside C.

| Final size | Bases | Earlier first visits | Infinite rays |
| ---: | ---: | ---: | ---: |
| 4 | 220 | 435,874 | 4,840 |
| 11 | 66 | 141,296 | 1,452 |

## Why checking finitely many starts suffices

Until the ant reads the added square it follows the unaltered walk. A
square never read has no effect. For each base, the cutoff is sixty
104-move periods after the certified onset.

1. [Earlier visits](Near.md) give individual trials. A [finite overlap
   bound](../Window.md) proves that each verified suffix repeats forever.
2. [Later visits](Far.md) lie on 22 rays per base. We verify the partition
   and use the difference between two translated boards to prove the result
   for every depth. The three possible delays per shift are 104, 208 and
   312 moves. The preceding colour mismatch proves the onset is exact.
3. [Bounds.md](Bounds.md) gives the maximum onset as a function of the
   radius allowed for the extra square.

The 312-move case has mask 318772675. For n ≥ 0 the extra square is
(−129−2n,151+2n) and the onset is 117,053 + 312n. On the anchor walk,
the two checked insertion blocks start at 71,080 and 109,665.

## Commands from the repository root

```sh
node extension/predict.cjs list 11
node extension/predict.cjs 318772675 -129 151
node extension/predict.cjs max 4 859
node extension/study.cjs
node extension/independent.cjs --example
```

The list accepts 4 or 11. The point query accepts arbitrary-precision
integer coordinates. The maximum query reads [results.json](results.json).
The study recomputes that file using the [certificate tables](../certificates/README.md).
The independent replay checks the example from time zero using a separate
grid and ray geometry. Omit `--example` to apply it to every base.
[cross.cjs](cross.cjs) is a further direct check of the early onsets.
