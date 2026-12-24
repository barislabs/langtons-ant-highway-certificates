# Two additions within 104 moves

**Baris Ari · BarisLabs**

Remove any three black squares from [Peiyuan Cai’s twelve](https://github.com/Peiyuan-Cai/langton-ant-spiral-12/blob/6b82a159548e8b5914fdf0406af92279256d8164/seed.json).
Add two distinct black squares outside the original twelve. All other squares are white.
Start Langton’s ant at the origin facing north, with east and north positive.
Turn right on white or left on black, flip the square, then move one step.
Times count completed moves before reading the current square.

**Theorem.** Let *t* be the exact onset of the standard highway on the nine-square
board. Let *u* < *v* be the first visits to the two added squares on the
eleven-square board, in encounter order. Assume both visits occur. If

    u ≥ t + 6,240     and     1 ≤ v − u ≤ 104,

then the eleven-square board reaches a standard highway. Its turns repeat a
cyclic rotation of the 104 turns at times 9,977 through 10,080 on the
empty board forever. The heading returns and the ant moves by (±2, ±2)
in every period.

The table groups families by the eventual drift with just the first square
added at its anchor *p* (depth zero).
For each family, add the two squares at *p* + *nd* and *q* + *nd*, where *d*
is the nine-square drift and *n* is any non-negative integer. They move together.

| First-only drift relative to d | First-contact positions per 104 moves, summed over 220 boards | Families |
|---|---:|---:|
| Same | 1,980 | 51,040 |
| Opposite | 215 | 4,945 |
| Perpendicular | 2,645 | 74,475 |
| **Total** | **4,840** | **130,460** |

The [proof](Proof.md) covers every depth, including 22 families requiring
several progressions. The unrestricted two-addition problem remains open.
[The earlier 43,560 families](https://github.com/barislabs/langtons-ant-highway-certificates/tree/ebb5b09244b13c6e8849e772ab091ed8f167347a)
allow two independent distances under different encounter conditions.

## Reproduce the checks

Use Python 3.10 or later and Node.js 24. No package installation or internet
connection is needed. From this directory run `python -B check.py`.
Use `python3` if that is the Python command on your system.

1. The script checks the manifest, matches the two copies of the exception
   inputs, then runs the separate perpendicular and same/opposite verifiers.
   They reconstruct the windows, check the exact rows and verify 130,438
   direct schedules. The 22 remaining rows are passed to the residue proof
   through the pinned tables.
2. The third verifier checks all 396 residue classes and 12 earlier
   exceptions. Its tests include a collision beyond a finite sample.
3. [A separate replay](interop-24/contacts.cjs) checks the nine retained
   squares, both exact onsets and both first contacts for each of the
   [nine examples](interop-24/samples.json). Run it in this repository
   with `node interop-24/contacts.cjs`. It uses the parent directory’s
   board data, mask decoder and highway checker.
4. Oliver Boersma’s and Bartosz Naskręcki’s Python checkers both recover
   the same exact onset for all nine. In
   [this example](interop-24/stride-18-exception.json) the nine-square
   highway starts at 692. The added squares are first read at 8,879 and
   8,921, a gap of 42 moves. The new highway starts at 87,519.
   Both tools accept 19 valid records, reject three invalid ones and reproduce
   two certificates. Use unique coordinates. Oliver rejects duplicates and
   Bartosz treats them as a set.

For a shorter check, `python -B check.py --quick` omits both long direct
schedule replays. It checks the window counts, the 22 residue proofs and the
Python examples. This alone cannot establish the whole result.

## Sources and tools

The starting data are a byte-for-byte copy of
[Bartosz Naskręcki’s atlas table](https://github.com/nasqret/langton/blob/4db45345b90e755365bfd10e2f8d5f9335c6ea2d/data/twelve.json).
Row one is [Cai’s construction](https://hexagonmath.org/2612.06991v1)
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The boards here
remove three squares and add two, retaining the pose. The other rows credit
[offroad-ant](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/tree/96c945fd42c4b0e4df629c3de813a7f4f1f6e357).
They keep the original mask numbering stable.
[Hao Ke’s work](https://github.com/kehao95/langtons-ant-core) supplies the
channel and difference-layer approach.

[Oliver Boersma’s checker](https://github.com/oliverboersma/langtons-ant-4x4/blob/622936ef3cfd41bfd1e15107b7cb755e512c0d8a/certificates/hwcert.py)
and [Bartosz Naskręcki’s checker](https://github.com/nasqret/langton/blob/bea4ebceb24f72cdc2f6d69644b5af3868bfe337/tools/highway.py)
use the [shared format](https://github.com/oliverboersma/langtons-ant-4x4/blob/622936ef3cfd41bfd1e15107b7cb755e512c0d8a/certificates/FORMAT.md).
Their licences accompany the scripts. The [atlas](licenses/atlas.txt) and
[offroad-ant](licenses/offroad-ant.txt) notices are retained. The accompanying
[project licence](LICENSE) applies to original project code.

Baris Ari directed this work with Codex. Separate Codex agents implemented
and reviewed the checks, including Astra review of the residue proof.
This is a computer-assisted proof. The two upstream checkers verify individual
examples. Neither a Lean proof nor human peer review of this theorem is claimed.
Lean Doctor compared saved Lean build logs for the separate one-addition
formalisation. Lean checks the proofs in that project.
