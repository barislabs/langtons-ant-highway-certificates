import Langton.Flat
import Langton.Family
import Langton.PackedTrace

namespace Langton.Shared

open Packed

/-! Share one checked base prefix between all first-read branches in an interval. -/

/-- Toggle the supplied packed mask, leaving the pose and grid width fixed. -/
def flip (s mask : Walk) : Walk := {s with bits := s.bits ^^^ mask.bits}

private theorem flip_state {s mask : Walk} {q : Cell}
    (hm : Walk.start s.width [q] = some mask) :
    (flip s mask).state = adjust s.state (singleton q) := by
  have maskBoard : board s.width mask.bits = singleton q := by
    rw [start_board hm]
    funext p
    simp [ofCells, singleton]
  simp only [flip, Walk.state, adjust]
  congr 1
  funext p
  rw [xorBoard, ← maskBoard]
  cases hp : index s.width p <;> simp [board, hp]

/-- An altered replay from a contact state has a certified outgoing block. -/
abbrev Branch (s : State) (q : Cell) : Prop :=
  ∃ t phase d, BlockCert (run (adjust s (singleton q)) t) phase d

/-- Join two successful packed replays without evaluating their composition. -/
theorem runJoin {a b c : Walk} {m n : Nat} (h : a.run m = some b) (g : b.run n = some c) :
    a.run (m + n) = some c := by
  induction m generalizing a with
  | zero =>
    cases Option.some.inj h
    simpa using g
  | succ m ih =>
    obtain ⟨first, step, tail⟩ := Option.bind_eq_some_iff.mp h
    rw [show m + 1 + n = m + n + 1 by omega, Walk.run, step]
    exact ih tail

/-- Get an early branch by replaying to its contact and then replaying the altered state. -/
theorem branchOfReplay {checkpoint contact toggle last : Walk} {k t phase : Nat} {q d : Cell}
    (reached : Flat.replay checkpoint k = some contact)
    (mask : Walk.start contact.width [q] = some toggle)
    (suffix : (flip contact toggle).run t = some last)
    (block : BlockCert last.state phase d) : Branch (run checkpoint.state k) q := by
  refine ⟨t, phase, d, ?_⟩
  rw [← Flat.replay_sound reached, ← flip_state mask, ← Walk.run_sound suffix]
  exact block

/-- Each read in `[lo, hi)` repeats an earlier read or belongs to a supplied branch. -/
def checkCoverage (reads : List Cell) (lo hi : Nat) (solved : List (Nat × Cell)) : Bool :=
  (List.range' lo (hi - lo)).all fun k =>
    match reads[k]? with
    | none => false
    | some q => (reads.take k).contains q || solved.contains (k, q)

private theorem checkCoverage_at {reads lo hi solved k}
    (checked : checkCoverage reads lo hi solved = true) (lower : lo ≤ k) (upper : k < hi) :
    ∃ q, reads[k]? = some q ∧ (q ∈ reads.take k ∨ (k, q) ∈ solved) := by
  have hk : k ∈ List.range' lo (hi - lo) := List.mem_range'_1.mpr ⟨lower, by omega⟩
  unfold checkCoverage at checked
  have atK := List.all_eq_true.mp checked k hk
  cases get : reads[k]? with
  | none => simp [get] at atK
  | some q => exact ⟨q, rfl, by simpa [get, List.contains_iff_mem] using atK⟩

private theorem trace_get {checkpoint : Walk} {reads : List Cell}
    (complete : (checkpoint.run reads.length).isSome = true)
    (traceEq : trace checkpoint reads.length = reads) {k : Nat} (hk : k < reads.length) :
    reads[k]? = some (run checkpoint.state k).pos := by
  have model : foot checkpoint.state reads.length = reads :=
    (trace_eq checkpoint reads.length complete).symm.trans traceEq
  rw [← model, foot, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem read_at {checkpoint : Walk} {reads : List Cell}
    (complete : (checkpoint.run reads.length).isSome = true)
    (traceEq : trace checkpoint reads.length = reads) {k q} (read : reads[k]? = some q) :
    (run checkpoint.state k).pos = q :=
  Option.some.inj ((trace_get complete traceEq (List.getElem?_eq_some_iff.mp read).1).symm.trans read)

private theorem checkpointRun {initial width base} {start checkpoint : Walk}
    (started : Walk.start width initial = some start)
    (reached : Flat.replay start base = some checkpoint) (j : Nat) :
    run checkpoint.state j = run (init (ofCells initial)) (base + j) := by
  rw [Flat.replay_sound reached, Walk.start_sound started, run_add]

/-- A checked interval supplies the early obligation for every fresh first read in it. -/
theorem early {initial : List Cell} {width base lo hi : Nat} {start checkpoint : Walk}
    {reads : List Cell} {solved : List (Nat × Cell)}
    (started : Walk.start width initial = some start)
    (reached : Flat.replay start base = some checkpoint)
    (complete : (checkpoint.run reads.length).isSome = true)
    (traceEq : trace checkpoint reads.length = reads)
    (covered : checkCoverage reads lo hi solved = true)
    (branches : ∀ k q, (k, q) ∈ solved → Branch (run checkpoint.state k) q)
    (q i) (lower : base + lo ≤ i) (upper : i < base + hi) (_fresh : q ∉ initial)
    (first : FirstRead (fun j => (run (init (ofCells initial)) j).pos) q i) :
    Branch (run (init (ofCells initial)) i) q := by
  let k := i - base
  have splitTime : base + k = i := by dsimp [k]; omega
  have stateAt := checkpointRun started reached
  obtain ⟨p, read, evidence⟩ := checkCoverage_at covered
    (k := k) (by dsimp [k]; omega) (by dsimp [k]; omega)
  have same : p = q := by
    rw [← read_at complete traceEq read, stateAt k, splitTime]
    exact first.1
  subst p
  rcases evidence with earlier | solvedHere
  · obtain ⟨j, hj, eq⟩ := List.mem_take_iff_getElem.mp earlier
    have earlierRead := read_at complete traceEq ((List.getElem?_eq_some_iff.mpr ⟨_, eq⟩))
    rw [stateAt j] at earlierRead
    have before : base + j < i := by omega
    exact (first.2 (base + j) before earlierRead).elim
  · rw [← splitTime, ← stateAt]
    exact branches k q solvedHere

private theorem read_index_some {s last : Walk} {n j : Nat} (h : s.run n = some last)
    (hj : j < n) : (index s.width (run s.state j).pos).isSome = true := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    obtain ⟨u, step, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, next⟩ := Option.bind_eq_some_iff.mp step
    have width : u.width = s.width := by rw [← Option.some.inj next]
    cases j with
    | zero =>
      change (index s.width s.pos).isSome = true
      simp [hp]
    | succ j =>
      rw [show j + 1 = 1 + j by omega, run_add]
      change (index s.width (run (Langton.step s.state) j).pos).isSome = true
      rw [← Walk.step_sound step, ← width]
      exact ih rest (by omega)

/-- Successful replay in a square excludes all exterior cells from its reads. -/
theorem missBeforeReplay {initial width base q} {s : Walk}
    (started : Walk.start width initial = some s)
    (replay : (Flat.replay s base).isSome = true) (outside : index s.width q = none) :
    ∀ j < base, (run (init (ofCells initial)) j).pos ≠ q := by
  obtain ⟨last, h⟩ := Option.isSome_iff_exists.mp replay
  intro j hj hit
  have inside := read_index_some (Flat.replay_agrees h) hj
  rw [Walk.start_sound started, hit, outside] at inside
  contradiction

/-- A narrow replay and a shared trace together locate a first read in the whole run. -/
theorem firstRead {initial width narrowWidth base k q} {start checkpoint narrow : Walk}
    {reads : List Cell}
    (started : Walk.start width initial = some start)
    (reached : Flat.replay start base = some checkpoint)
    (complete : (checkpoint.run reads.length).isSome = true)
    (traceEq : trace checkpoint reads.length = reads)
    (narrowStarted : Walk.start narrowWidth initial = some narrow)
    (narrowReplay : (Flat.replay narrow base).isSome = true) (outside : index narrow.width q = none)
    (read : reads[k]? = some q) (absent : q ∉ reads.take k) :
    FirstRead (fun j => (run (init (ofCells initial)) j).pos) q (base + k) := by
  have stateAt := checkpointRun started reached
  constructor
  · exact (congrArg State.pos (stateAt k)).symm.trans (read_at complete traceEq read)
  · intro j hj hit
    change (run (init (ofCells initial)) j).pos = q at hit
    by_cases before : j < base
    · exact missBeforeReplay narrowStarted narrowReplay outside j before hit
    · let offset := j - base
      have join : base + offset = j := by dsimp [offset]; omega
      have earlier : offset < k := by omega
      have hk := (List.getElem?_eq_some_iff.mp read).1
      have cell := trace_get complete traceEq (k := offset) (by omega)
      rw [stateAt, join, hit] at cell
      obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp cell
      exact absent (List.mem_take_iff_getElem.mpr ⟨offset, by omega, eq⟩)

/-- A certified first-contact branch gives a standard highway for the added-cell start. -/
theorem highwayOfEarly {initial : List Cell} {q : Cell} {i : Nat}
    (fresh : q ∉ initial)
    (first : FirstRead (fun j => (run (init (ofCells initial)) j).pos) q i)
    (branch : Branch (run (init (ofCells initial)) i) q) :
    StandardHighway (init (addCell (ofCells initial) q)) := by
  have white : ofCells initial q = false := by simp [ofCells, fresh]
  apply standardHighway_of_run (t := i)
  rw [run_added_until white first.2]
  obtain ⟨_, _, _, block⟩ := branch
  exact block.highway

#print axioms runJoin
#print axioms branchOfReplay
#print axioms early
#print axioms missBeforeReplay
#print axioms firstRead
#print axioms highwayOfEarly

end Langton.Shared
