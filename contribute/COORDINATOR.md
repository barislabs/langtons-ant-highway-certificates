# Reproducing the complete pilot

Only the first completed interval of mask 7 is available here.
Use one trusted coordinator and a single SQLite registry in its own
fresh copy. Keep the database, tools and source tree under your control.
Give each worker a separate clean copy. Do not copy any build products
between them.

## Test the handoff

1. On the coordinator, test rejection handling and reserve both ranges.

   ```sh
   python -I test_protocol.py
   python -I coordinate.py assign pilot-a 0 13
   python -I coordinate.py assign pilot-b 13 27
   python -I coordinate.py list
   ```

2. In two separate worker copies run one command each.

   ```sh
   python -I run.py work --ticket pilot-a --parts 0 13 --jobs 2
   python -I run.py work --ticket pilot-b --parts 13 27 --jobs 2
   ```

3. Collect the two JSON files from the respective `.work` folders.
   Store them as plain files outside the coordinator directory, for example
   in a sibling folder called `incoming`. Do not unpack or import submitted
   archives, scripts or Lean objects. Run in the coordinator directory.

   ```sh
   python -I coordinate.py receive pilot-a ../incoming/pilot-a.json
   python -I coordinate.py receive pilot-b ../incoming/pilot-b.json
   python -I coordinate.py verify --jobs 4
   python -I coordinate.py list
   ```

The receiver compares bounded input bytes with the exact report it expects.
A match changes the ticket to `reported`. Anyone with the sources can
generate the same metadata. Only the local build and successful replay
of all 44 modules change the records to `verified`. The final theorems
must have no axioms beyond propext, Classical.choice and Quot.sound.
Lean’s own leanchecker replays modules. This is separate from AI review
and does not use a second kernel implementation.

## Restart and assignments

The registry holds an exclusive write transaction during verification.
Keep one copy of it. Back it up while idle. After a failed verification
or interruption, check `list` and rerun `verify` if the tickets are
still reported. Only use locally generated cache files. In a separate
fresh copy, replay the assignment and receipt commands for a cold rebuild.

Tickets begin with `pilot-` and use lower-case letters, digits and hyphens.
Use `python -I coordinate.py cancel pilot-a` for an unreported assignment
only after the worker stops. Issue a new ticket for its range. Stale
and duplicate returns are rejected. Keep contributor names and consent
separate from the proof files. Do not issue live production jobs here.

## What can run in parallel?

This interval starts at zero. Each worker builds the pinned history from
the seed. Its 27 parts are independent once that prefix is ready.
Every other interval on the same board needs its earlier prefix chain.
With shared checkpoints, Part0 must also finish before dependent parts.
Different starting boards have separate histories. The supplied kit
cannot reserve future work on a live producer or write production receipts.

The [batch file](batch.json) records the source revision, original input
and schedule digests, seed, interval, module names and expected declarations.
The generated sources are included in full, so the upstream dataset and
development checkout are unnecessary. [pins.json](pins.json) binds the
worker and mathematical inputs. Check the entire package including the
operator scripts against a trusted revision before using it.

## Measured cost

Two isolated Windows worker directories on one host each used two slots.
The workers took 182.5 and 218.8 seconds in parallel. The four-slot clean
coordinator took another 199.9 seconds including 110.9 seconds to build
and about 89 seconds to replay. It wrote 23.9 MB. The JSON reports
totalled 8,215 bytes. A separate low-priority Linux trial exercised one
part. A complete handoff between independent physical hosts has not been
tested. These measurements omit setup and transport.

Waiting for both workers and then checking took about 419 seconds,
compared with about 200 seconds for the trusted verification itself.
This protocol adds independent testing, with no demonstrated speedup.
