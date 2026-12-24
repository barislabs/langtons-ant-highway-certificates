# Can you reproduce one batch of the Lean proof?

**Baris Ari · BarisLabs**

I’m looking for people who can run this on their own machines. The most
useful things to know are whether it works, how long it takes and where
it fails if it doesn’t.

This is a small part of the proof for **one** added black square.
The two-addition result has a separate computer-assisted proof.

## Try it

1. Use a short path in a fresh, writable copy of this directory. You need
   Python 3.11 or later and the official Lean 4.36.0 release with
   `leanchecker`. With elan installed, run
   `elan toolchain install leanprover/lean4:v4.36.0` if needed.
   No Mathlib, pip packages, account or access to our machines is needed.
2. Run the following in this directory. On Linux use `python3` if needed.

   ```sh
   lean --version
   python -I run.py trial
   ```

3. Look for `Trial passed. Nothing to return.` This checks six first
   contacts in [Part26](Jobs/M7/T0/Part26.lean). If you’d like to help,
   please use the Issues tab of
   [the project](https://github.com/barislabs/langtons-ant-highway-certificates).
   Include your OS, Python and Lean versions, the time after
   `replay complete` and any error with personal paths removed.
   Please say how you would like to be credited, or if you prefer no credit.

The trial took about 84 seconds on both tested x86-64 machines. It built
and replayed 17 modules. On Linux it used 75.6 CPU seconds, with a peak
resident size of about 770 MiB and 7.7 MB of output. Leave headroom for
the toolchain. These numbers describe one run on each system. We tested
Python 3.12.14 on Linux and 3.14.3 on Windows. The full split and
coordinator run were tested on Windows. macOS and ARM are untested.

## What is proved?

Start at (0,0) facing north with (−2,1), (1,9) and (1,11) black.
Turn right on white and left on black, flip the square and move.
If a square outside those three is first read at move 0 through 454
on this board, adding it at the start gives a standard highway.
Time counts moves already made.

[Prefix](Jobs/M7/T0/Prefix.lean) checks the history and lists the 126
fresh contacts. The 27 parts check the altered walks and their infinite
continuations. [Final](Jobs/M7/T0/Final.lean) combines them in
`Langton.Cai7.T0.interval` and `Langton.Cai7.T0.highway`.
The trial alone checks just one part. This batch leaves 22 further
early intervals for this seed. The full one-addition proof is in progress.

## Checking a larger part

Ask for a part range in the project issue before starting. The maintainer
assigns non-overlapping ranges in **this completed batch only**.
For example, the following would check parts 0 through 12 if assigned.

```sh
python -I run.py work --ticket pilot-a --parts 0 13 --jobs 2
```

Use the exact ticket and range you receive. Only share the resulting
`.work/pilot-a.json` for that example, plus your timing and system details.
No compiled files, source patches, ZIPs or full logs are needed.
The JSON identifies the expected sources and declarations. It cannot
establish who ran Lean. We rebuild and replay everything independently.
This pilot tests reproducibility. It does not reduce our production queue.

## If something goes wrong

- Check `lean --version` for commit
  `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Check the selected elan
  toolchain and that `leanchecker` is installed beside Lean.
- If an input changed, start with a clean copy. Keep the original line
  endings. Use [SHA256SUMS](SHA256SUMS) from the trusted release to compare.
- On interruption, wait for the previous processes to finish. Rerun the same
  command in the same folder. It checks the completed local outputs before
  reuse and repeats kernel replay. Use `--jobs 1` for lower memory use.
  Never share a working folder or reuse someone else’s cache.
- If you cannot finish, tell the maintainer which ticket to cancel.

[Coordinator instructions and timings](COORDINATOR.md) · [Input manifest](batch.json)

The starting cells come from Peiyuan Cai’s
[twelve-square construction](https://hexagonmath.org/2612.06991v1)
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), keeping three
cells with the original pose. Thanks to Bartosz Naskręcki for the
[atlas](https://nasqret.github.io/langton/), to offroad-ant for the
other starts used in the mask numbering, and to Hao Ke for the channel
method. The [atlas](licenses/atlas.txt) and [offroad-ant](licenses/offroad-ant.txt)
notices accompany the [project licence](LICENSE).
Baris Ari directed the work. Codex agents wrote and independently
reviewed the code and proofs. Lean checked the proofs. Lean Doctor
compared saved diagnostics during development.
