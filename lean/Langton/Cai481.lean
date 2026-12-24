import Langton.Guards

/-! A concrete onset check for one Cai cell and every addition outside its trajectory. -/

namespace Langton

private structure Replay where
  black : List Cell
  pos : Cell
  heading : Heading

private def Replay.physical (s : Replay) : State :=
  ⟨ofCells s.black, s.pos, s.heading⟩

private def Replay.step (s : Replay) : Replay :=
  let black := decide (s.pos ∈ s.black)
  let h := s.heading.turn black
  let cells := if black then s.black.filter (· != s.pos) else s.pos :: s.black
  ⟨cells, cellAdd s.pos h.vector, h⟩

private theorem Replay.step_physical (s : Replay) : s.step.physical = Langton.step s.physical := by
  unfold Replay.step Replay.physical Langton.step
  congr 1
  funext q
  by_cases hp : q = s.pos
  · subst q
    by_cases hm : s.pos ∈ s.black <;> simp [ofCells, singleton, xorBoard, hm]
  · by_cases hm : s.pos ∈ s.black <;> simp [ofCells, singleton, xorBoard, hm, hp]

private def Replay.run (s : Replay) : Nat → Replay
  | 0 => s
  | n + 1 => (s.run n).step

private theorem Replay.run_physical (s : Replay) (n : Nat) :
    (s.run n).physical = Langton.run s.physical n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Replay.run, Replay.step_physical, ih, Langton.run]

/-- The one-cell start from the pinned Cai coordinates. -/
def caiSingle : State := init (ofCells [(-2, 1)])

private def replayStart : Replay := ⟨[(-2, 1)], (0, 0), .north⟩
private def replayAt := replayStart.run 481
private def replayPost := replayAt.run 104

private theorem replayAt_physical : replayAt.physical = run caiSingle 481 :=
  replayStart.run_physical 481

private theorem replayPost_physical : replayPost.physical = run replayAt.physical 104 :=
  replayAt.run_physical 104

private def Replay.foot (s : Replay) (n : Nat) : List Cell :=
  (List.range n).map (fun i => (s.run i).pos)

private theorem Replay.foot_physical (s : Replay) (n : Nat) :
    s.foot n = Langton.foot s.physical n := by
  apply List.map_congr_left
  intro i _
  exact congrArg State.pos (s.run_physical i)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem replayWord :
    ∀ i : Fin 104, read (replayAt.run i).physical = standard (103 + i) := by
  decide +kernel

private theorem replayPose :
    replayPost.pos = cellAdd replayAt.pos (-2, 2) ∧ replayPost.heading = replayAt.heading := by
  decide +kernel

private def diff481 : Board :=
  xorBoard (ofCells replayAt.black) (shift (ofCells replayPost.black) (2, -2))

private def diffSupport481 : List Cell :=
  replayAt.black ++ replayPost.black.map (cellAdd · (2, -2))

private theorem diff481_physical : diff481 = difference replayAt.physical 104 (-2, 2) := by
  unfold diff481 difference
  rw [← replayPost_physical]
  rfl

private theorem replayGuard :
    diffSupport481.all (fun p => !diff481 p ||
      (replayAt.foot 104).all (fun q => !onRay p (2, -2) q)) = true := by
  decide +kernel

private theorem certificate481 : BlockCert (run caiSingle 481) 103 (-2, 2) := by
  rw [← replayAt_physical]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i hi
    rw [← replayAt.run_physical]
    exact replayWord ⟨i, hi⟩
  · constructor <;> rw [← replayPost_physical]
    · exact replayPose.1
    · exact replayPose.2
  · rw [← diff481_physical]
    have hc : Covers diff481 diffSupport481 :=
      (covers_ofCells _).xor ((covers_ofCells _).translate (2, -2))
    apply clearSegment_sound hc (by decide : Diagonal (2, -2))
    unfold clearSegment
    rw [← Replay.foot_physical]
    exact replayGuard

/-- The one-cell base has a standard highway at 481 moves, with phase 103. -/
theorem caiSingle_highway481 : StandardAt (run caiSingle 481) 103 (-2, 2) :=
  certificate481.standardAt

/-- The nine other Cai cells the one-cell walk never reads. -/
def cai481Extras : List Cell :=
  [(1, 9), (1, 11), (2, -11), (2, 11), (3, -10), (4, 10), (9, -2), (9, 4), (11, -1)]

/-- The base and the nine options are exactly the stated selection from Cai's list. -/
theorem cai481_pinned : (-2, 1) :: cai481Extras =
    cai.filter (fun q => q != (2, -3) && q != (2, 0)) := by
  decide

/-- Test the prefix trace and the forward rays of the repeating block. -/
def caiSingleSafe (q : Cell) : Bool :=
  !(replayStart.foot 481).contains q &&
    (replayAt.foot 104).all (fun p => !onRay p (-2, 2) q)

private theorem replayFoot_mem {s : Replay} {i k : Nat} (hi : i < k) :
    (run s.physical i).pos ∈ s.foot k := by
  rw [← s.run_physical]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem caiSingle_late_pos (j : Nat) :
    (run caiSingle (481 + j)).pos =
      rayPoint (run (run caiSingle 481) (j % 104)).pos (-2, 2) (j / 104) := by
  rw [run_add]
  calc
    (run (run caiSingle 481) j).pos =
        (run (run caiSingle 481) (104 * (j / 104) + j % 104)).pos := by
      rw [Nat.div_add_mod]
    _ = _ := certificate481.pos _ _ (Nat.mod_lt j (by decide))

/-- A cell passing the finite test is absent from the entire one-cell trace. -/
theorem caiSingle_safe_sound {q : Cell} (h : caiSingleSafe q = true) (t : Nat) :
    (run caiSingle t).pos ≠ q := by
  simp only [caiSingleSafe, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro he
  by_cases ht : t < 481
  · have hmem := replayFoot_mem (s := replayStart) ht
    change (run caiSingle t).pos ∈ _ at hmem
    exact Bool.false_ne_true (h.1.symm.trans (List.contains_iff_mem.mpr (he ▸ hmem)))
  · let j := t - 481
    have hj : 481 + j = t := by omega
    rw [← hj, caiSingle_late_pos] at he
    have hi := Nat.mod_lt j (by decide : 0 < 104)
    have hmem := replayFoot_mem (s := replayAt) hi
    rw [replayAt_physical] at hmem
    have hn := List.all_eq_true.mp h.2 _ hmem
    have hy := (onRay_iff (Or.inr rfl : (-2 : Int) = 2 ∨ (-2 : Int) = -2)).mpr
      ⟨j / 104, he.symm⟩
    simp [hy] at hn

private theorem allExtrasSafe : cai481Extras.all caiSingleSafe = true := by
  decide +kernel

/-- Each of the nine listed cells misses the whole trace. -/
theorem cai481Extra_off_trace {q : Cell} (h : q ∈ cai481Extras) (i : Nat) :
    (run caiSingle i).pos ≠ q :=
  caiSingle_safe_sound (List.all_eq_true.mp allExtrasSafe q h) i

private theorem replayBounds :
    (replayStart.foot 481 ++ replayAt.foot 104).all
      (fun p => decide (p.1 ≤ 4 ∧ -6 ≤ p.2)) = true := by
  decide +kernel

private theorem bounded_read {q : Cell}
    (h : q ∈ replayStart.foot 481 ++ replayAt.foot 104) : q.1 ≤ 4 ∧ -6 ≤ q.2 :=
  of_decide_eq_true (List.all_eq_true.mp replayBounds q h)

/-- Every read in the one-cell walk has x ≤ 4 and y ≥ -6. -/
theorem caiSingle_trace_bounds (t : Nat) :
    (run caiSingle t).pos.1 ≤ 4 ∧ -6 ≤ (run caiSingle t).pos.2 := by
  by_cases ht : t < 481
  · exact bounded_read (List.mem_append_left _ (replayFoot_mem (s := replayStart) ht))
  · let j := t - 481
    have hj : 481 + j = t := by omega
    rw [← hj, caiSingle_late_pos]
    have hi := Nat.mod_lt j (by decide : 0 < 104)
    have hmem := replayFoot_mem (s := replayAt) hi
    have hb := bounded_read (List.mem_append_right (replayStart.foot 481) hmem)
    rw [replayAt_physical] at hb
    simp only [rayPoint, cellAdd, scale] at *
    omega

private theorem mismatch481 : read (run caiSingle 480) ≠ read (run caiSingle 584) := by
  change read (run replayStart.physical 480) ≠ read (run replayStart.physical 584)
  rw [← replayStart.run_physical, ← replayStart.run_physical]
  decide +kernel

private theorem period481 : PeriodicFrom caiSingle 104 481 := by
  intro i hi
  let j := i - 481
  have hdiv := Nat.div_add_mod j 104
  have ha : i = 481 + (104 * (j / 104) + j % 104) := by omega
  have hb : i + 104 = 481 + (104 * (j / 104 + 1) + j % 104) := by omega
  have hp := Nat.mod_lt j (by decide : 0 < 104)
  calc
    read (run caiSingle (i + 104)) = standard (103 + j % 104) := by
      rw [hb, run_add]
      exact caiSingle_highway481.colours (j / 104 + 1) (j % 104) hp
    _ = read (run caiSingle i) := by
      rw [ha, run_add]
      exact (caiSingle_highway481.colours (j / 104) (j % 104) hp).symm

/-- The one-cell start has first onset 481 among all 104-periodic colour suffixes. -/
theorem caiSingle_exact481 : FirstPeriodicTime caiSingle 104 481 :=
  exact_from_mismatch period481 (Or.inr mismatch481)

private theorem preservesCai481 {A : Board} (ha : ∀ i, A (run caiSingle i).pos = false) :
    StandardAt (run (adjust caiSingle A) 481) 103 (-2, 2) ∧
      FirstPeriodicTime (adjust caiSingle A) 104 481 := by
  have hav (k : Nat) : Avoids A caiSingle k := fun j _ => ha j
  have hr (i : Nat) : read (run (adjust caiSingle A) i) = read (run caiSingle i) :=
    read_perturbed (hav (i + 1))
  have H := caiSingle_highway481
  constructor
  · refine ⟨H.diagonal, ?_, ?_, ?_⟩
    · intro n i hi
      rw [← run_add, hr, run_add]
      exact H.colours n i hi
    · intro n
      rw [← run_add, run_perturbed (hav _), adjust_pos, run_add,
        run_perturbed (hav 481), adjust_pos]
      exact H.positions n
    · intro n
      rw [← run_add, run_perturbed (hav _), adjust_heading, run_add,
        run_perturbed (hav 481), adjust_heading]
      exact H.headings n
  · apply exact_from_mismatch
    · intro i hi
      rw [hr, hr]
      exact period481 i hi
    · right
      rw [hr, hr]
      exact mismatch481

/-- Any finite collection of added cells outside the trace preserves the exact onset. -/
theorem cai481_add_offTrace {extra : List Cell}
    (h : ∀ q ∈ extra, ∀ i, (run caiSingle i).pos ≠ q) :
    StandardAt (run (init (ofCells ((-2, 1) :: extra))) 481) 103 (-2, 2) ∧
      FirstPeriodicTime (init (ofCells ((-2, 1) :: extra))) 104 481 := by
  let A := xorBoard caiSingle.board (ofCells ((-2, 1) :: extra))
  have he : adjust caiSingle A = init (ofCells ((-2, 1) :: extra)) := by
    unfold adjust caiSingle init
    congr 1
    funext q
    simp [A, caiSingle, init, xorBoard]
  rw [← he]
  apply preservesCai481
  intro i
  have hm : (run caiSingle i).pos ∉ extra := fun hm => h _ hm i rfl
  change xorBoard (ofCells [(-2, 1)]) (ofCells ((-2, 1) :: extra)) (run caiSingle i).pos =
    false
  simp [xorBoard, ofCells, hm]

/-- Every subset of the nine optional Cai cells and any additions left off the trace
by the same half-plane bounds preserve the 481-move onset. -/
theorem cai481_add_allowed {extra : List Cell}
    (h : ∀ q ∈ extra, q ∈ cai481Extras ∨ 4 < q.1 ∨ q.2 < -6) :
    StandardAt (run (init (ofCells ((-2, 1) :: extra))) 481) 103 (-2, 2) ∧
      FirstPeriodicTime (init (ofCells ((-2, 1) :: extra))) 104 481 := by
  apply cai481_add_offTrace
  intro q hq i
  rcases h q hq with hc | hx | hy
  · exact cai481Extra_off_trace hc i
  · intro he
    have hb := (caiSingle_trace_bounds i).1
    rw [he] at hb
    omega
  · intro he
    have hb := (caiSingle_trace_bounds i).2
    rw [he] at hb
    omega

#print axioms caiSingle_exact481
#print axioms cai481_add_offTrace
#print axioms cai481_add_allowed

end Langton
