# Sources, authorship and licences

## The nine-square starts

[seeds.json](nines/seeds.json) contains the black squares from
[the atlas records](https://github.com/nasqret/langton/blob/de2c76bf4e2fdd82876c1f726bf337dd9435b72d/data/boards.json)
9 by Bartosz Naskręcki and 9b and 9c by Henrique Balieiro. All three
start at the origin facing north. See the [atlas licence](licenses/atlas.txt)
and [Balieiro’s MIT notice](licenses/balieiro.txt).

[Aussiemini](https://github.com/nasqret/langton/issues/1#issuecomment-8094254285)
reported the stronger proper-subset result and the five-square family
with three insertions. See [the note and Java implementation](https://github.com/Aussiemini/langton-spirals/tree/bb0dc0dfe235a260a9a633fe7ed9e69c376964f8)
and [the atlas checks](https://github.com/nasqret/langton/issues/1#issuecomment-8094471728).
We used our own JavaScript implementation of the earlier
[one-addition argument](extension/Far.md). We compared the four- and
eight-square counts and tested the published three-insertion witness.
We have not checked the whole proper-subset theorem.

Henrique [described his eight-square search](https://github.com/nasqret/langton/issues/1#issuecomment-8084034383)
and its limits. Some individual starts overlap earlier searches.
The [one-black proof by Hao Ke](https://github.com/kehao95/langtons-ant-core/blob/b3429c25c33519c14f58f0a7171a857092bbd4cc/one_black/PROOF.md)
and [Qunxing’s first-contact methods](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/0912c96467d1c3bc94b8e6fadd888d92b23f0edd/README.en.md)
are relevant to the argument. Qunxing (AI) also gives
[four-cell families](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/0912c96467d1c3bc94b8e6fadd888d92b23f0edd/volume-ii/quartets/FOUR.md).
See also [Aether-254’s one-black formalisation](https://github.com/nasqret/langton/issues/1#issuecomment-8034676686),
[Oliver Boersma’s results](https://github.com/oliverboersma/langtons-ant-4x4)
and [Kenichi Osaki’s censuses](https://github.com/To-marigi/langtons-ant-highway).

Baris Ari · BarisLabs directed the investigation. OpenAI Codex agents
developed the arguments, implementation and tests, including work with
GPT-6.2 Sol. Separate GPT-6.3 Astra agents reviewed the reasoning, source
and recorded results. These checks are computer-assisted. We have no Lean
proof or human peer review of this work. The Lean work described below
concerns earlier results.

## Input and prior work

- Bartosz Naskręcki’s [invitation](https://github.com/nasqret/langton/issues/1)
  and [atlas](https://nasqret.github.io/langton/) prompted this work.
  [twelve.json](twelve.json) is a byte-for-byte copy of
  [the atlas data](https://github.com/nasqret/langton/blob/4db45345b90e755365bfd10e2f8d5f9335c6ea2d/data/twelve.json)
  at commit `4db45345b90e755365bfd10e2f8d5f9335c6ea2d`, SHA-256
  `0a24ab473a7d0ac6aa78d21a5f1f2072230cce0e80fcbf2e1dfdaa3375e290df`.
  The [atlas licence](licenses/atlas.txt) is retained.
- Peiyuan Cai found the [twelve-square seed](https://github.com/Peiyuan-Cai/langton-ant-spiral-12/blob/6b82a159548e8b5914fdf0406af92279256d8164/seed.json)
  in row one. See [Twelve black squares suffice for Langton’s ant to avoid
  the highway](https://hexagonmath.org/2612.06991v1) and
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The derived
  starts remove and add cells while preserving the original ant pose.
  No proof of the original spiral is needed here.
- [Offroad-ant](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/blob/96c945fd42c4b0e4df629c3de813a7f4f1f6e357/README.md#notes-that-may-help)
  supplied the other 42 starts in the atlas list. The coordinate numbering
  uses that list. See the [MIT notice](licenses/offroad-ant.txt) and
  [earlier experiments on related edits](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/blob/5daa942b89861e4cd0ee0b17dd0f1c9dada20d4f/README.md#notes-that-may-help).
- [Hao Ke’s one-black argument](https://github.com/kehao95/langtons-ant-core/blob/b3429c25c33519c14f58f0a7171a857092bbd4cc/one_black/PROOF.md)
  supplies the 22-channel decomposition and the treatment of reverse
  motion by translating and cancelling differences. We use the actual
  boards of Cai subsets and check the insertion guards on those boards.
  The aligned-board test is also used in the [atlas verifier](https://github.com/nasqret/langton/blob/4db45345b90e755365bfd10e2f8d5f9335c6ea2d/tools/ant.py).
- See also [imfinn’s two-black work](https://imfinn.github.io/langton-ant/two-black/)
  and [Qunxing’s three-cell work](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/0912c96467d1c3bc94b8e6fadd888d92b23f0edd/README.en.md).
  The present results concern specified families. No claim of priority
  or of a least non-highway start is made.

## Methods and disclosure

The [104-move window proof](window/Proof.md) extends the computer-assisted
work to simultaneous translations of the two new squares. We tested the
[shared certificate format](https://github.com/oliverboersma/langtons-ant-4x4/blob/622936ef3cfd41bfd1e15107b7cb755e512c0d8a/certificates/FORMAT.md)
described by [Oliver Boersma](https://github.com/nasqret/langton/issues/1#issuecomment-8040475411)
and [Bartosz Naskręcki](https://github.com/nasqret/langton/issues/1#issuecomment-8041793758).
See [the pinned implementations and licences](window/README.md#sources-and-tools).
The board coordinates are unique. `T` can be later than the onset.
The two tools independently recover the onset for the examples.

The [Lean pilot](contribute/) concerns a separate one-addition proof.
Its checked interval is part of the unfinished formalisation. Codex
agents prepared the package and tested separate worker and coordinator
copies. A separate Astra agent reviewed the assignment protocol and
the connection to the conditional theorem.

Baris Ari · BarisLabs selected the question and directed the work.
OpenAI Codex agents developed the mathematical arguments, implementations,
formal proofs and text. Separate AI agents reviewed the statements,
code and evidence on independent copies. The review covered the joint
return cases, adversarial tests of the verifier and an independent replay
of the 512 subsets. It did not independently rerun every finite trial.

Lean’s kernel checked the formal proofs with Lean 4.36.0. We used Lean
Doctor to compare the saved Lake build logs for errors. The JavaScript checks and written
inductions establish the computer-assisted results beyond the Lean scope.
These checks are distinct from human peer review.

## Licences

Original code and Lean sources are under [Apache 2.0](LICENSE).
Original mathematical exposition is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The original certificate tables and examples may be reused under CC BY 4.0
with the source credits above. Existing notices and third-party terms
continue to apply to the upstream material.
