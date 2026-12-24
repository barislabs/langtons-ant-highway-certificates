import Langton.PackedTrace

/-!
The checker reads the standard word and collects the footprint in one packed replay.
The difference of the two aligned boards must vanish on every forward ray through
that footprint. A ray needs checking only until both boards are white by their
horizontal bounds.
-/

namespace Langton.Packed

private def scan (s : Walk) (phase : Nat) : Nat → Option (Walk × List Cell)
  | 0 => some (s, [])
  | k + 1 =>
    if read s.state == standard phase then do
      let u ← s.step
      let (t, ps) ← scan u (phase + 1) k
      return (t, s.pos :: ps)
    else none

private theorem run_step (s : State) (i : Nat) :
    Langton.run (Langton.step s) i = Langton.run s (i + 1) := by
  rw [Nat.add_comm, Langton.run_add]
  rfl

private theorem scan_sound {s t : Walk} {ps : List Cell} {phase k : Nat}
    (h : scan s phase k = some (t, ps)) :
    s.run k = some t ∧ ps = trace s k ∧
      ∀ i < k, read (Langton.run s.state i) = standard (phase + i) := by
  induction k generalizing s phase ps with
  | zero =>
    have eq := Option.some.inj h
    cases eq
    simp [Walk.run, trace]
  | succ k ih =>
    by_cases colour : read s.state = standard phase
    · simp only [scan, colour, beq_self_eq_true, ite_true] at h
      obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨v, qs⟩, more, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj eq
      obtain ⟨ran, path, word⟩ := ih more
      refine ⟨by simp [Walk.run, hu, ran], by simp [trace, hu, path], ?_⟩
      intro i hi
      cases i with
      | zero => simpa [Langton.run] using colour
      | succ i =>
        rw [← run_step, ← Walk.step_sound hu, show phase + (i + 1) = phase + 1 + i by omega]
        exact word i (by omega)
    · simp [scan, beq_iff_eq, colour] at h

/-- The first depth at which the horizontal coordinate has passed the square. -/
private def rayEnd (w : Nat) (q d : Cell) : Nat :=
  let x := q.1 + (w / 2 : Nat)
  if d.1 = 2 then (((w : Int) - x + 1) / 2).toNat else ((x + 2) / 2).toNat

private theorem white_after {w bits j : Nat} {q d : Cell}
    (hd : d.1 = 2 ∨ d.1 = -2) (hj : rayEnd w q d ≤ j) :
    board w bits (rayPoint q d j) = false := by
  cases hin : index w (rayPoint q d j) with
  | none => simp [board, hin]
  | some i =>
    simp [index] at hin
    obtain ⟨⟨lo, hi, _, _⟩, _⟩ := hin
    change 0 ≤ (rayPoint q d j).1 + (w / 2 : Nat) at lo
    change (rayPoint q d j).1 + (w / 2 : Nat) < (w : Int) at hi
    rcases hd with h | h <;> simp [rayEnd, cellAdd, scale, h] at lo hi hj <;> omega

private theorem next_point (q d : Cell) (j : Nat) :
    cellAdd (rayPoint q d j) d = rayPoint q d (j + 1) := by
  rw [← rayPoint_add]
  simp [cellAdd, scale]

private def agrees (s t : Walk) (ps : List Cell) (d : Cell) : Bool :=
  ps.eraseDups.all fun q =>
    (List.range (max (rayEnd s.width q d) (rayEnd t.width q d))).all fun j =>
      let p := rayPoint q d j
      s.state.board p == t.state.board (cellAdd p d)

private theorem agrees_sound {s t : Walk} {ps : List Cell} {q d : Cell}
    (hd : Diagonal d) (h : agrees s t ps d = true) (hq : q ∈ ps) (j : Nat) :
    s.state.board (rayPoint q d j) = t.state.board (cellAdd (rayPoint q d j) d) := by
  by_cases hj : j < max (rayEnd s.width q d) (rayEnd t.width q d)
  · exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h q (List.mem_eraseDups.mpr hq)) j (List.mem_range.mpr hj))
  · have hs := Nat.le_trans (Nat.le_max_left ..) (Nat.le_of_not_lt hj)
    have ht := Nat.le_trans (Nat.le_max_right ..) (Nat.le_of_not_lt hj)
    rw [next_point]
    change board s.width s.bits (rayPoint q d j) =
      board t.width t.bits (rayPoint q d (j + 1))
    rw [white_after hd.1 hs, white_after hd.1 (Nat.le_succ_of_le ht)]

private theorem clear_sound {s t : Walk} {d : Cell} (hd : Diagonal d)
    (ran : s.run 104 = some t) (h : agrees s t (trace s 104) d = true) :
    ∀ j, Avoids (shift (difference s.state 104 d) (scale j (cellNeg d))) s.state 104 := by
  intro j i hi
  have hit := trace_mem (w := s) (by simp [ran]) hi
  have same := agrees_sound hd h hit j
  simp only [shift, difference, scale_neg, cellSub_neg, ← Walk.run_sound ran, xorBoard]
  rw [same]
  simp

/-- Check the standard word, endpoint and full future footprint of a packed block. -/
def fastBlock (s : Walk) (phase : Nat) (d : Cell) : Bool :=
  decide (Diagonal d) &&
    match scan s phase 104 with
    | none => false
    | some (t, ps) =>
      decide (t.pos = cellAdd s.pos d ∧ t.heading = s.heading) && agrees s t ps d

/-- Passing the packed guard establishes standard highway repetition on the full grid. -/
theorem fastBlock_sound {s : Walk} {phase : Nat} {d : Cell}
    (h : fastBlock s phase d = true) : BlockCert s.state phase d := by
  simp only [fastBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, h⟩ := h
  cases hs : scan s phase 104 with
  | none => simp [hs] at h
  | some result =>
    obtain ⟨t, ps⟩ := result
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ran, rfl, word⟩ := scan_sound hs
    refine ⟨hd, word, ?_, clear_sound hd ran h.2⟩
    constructor <;> rw [← Walk.run_sound ran]
    · exact h.1.1
    · exact h.1.2

#print axioms fastBlock_sound

end Langton.Packed
