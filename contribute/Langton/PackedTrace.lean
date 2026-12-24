import Langton.Packed
import Langton.Guards

namespace Langton.Packed

deriving instance DecidableEq for Walk

/-- A packed initial state represents the supplied cells at the requested width. -/
theorem start_board {w ps s} (h : Walk.start w ps = some s) :
    board w s.bits = ofCells ps := by
  have hw : s.width = w := by
    unfold Walk.start at h
    obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hs
    rfl
  rw [← hw]
  exact congrArg State.board (Walk.start_sound h)

/-- List the cells read by the packed walk, stopping at its first failed read. -/
def trace (s : Walk) : Nat → List Cell
  | 0 => []
  | n + 1 =>
    match s.step with
    | none => []
    | some t => s.pos :: trace t n

/-- A complete packed trace lists the physical reads in chronological order. -/
theorem trace_eq (s : Walk) (n : Nat) (ok : (s.run n).isSome = true) :
    trace s n = foot s.state n := by
  induction n generalizing s with
  | zero => simp [trace, foot]
  | succ n ih =>
    cases ht : s.step with
    | none => simp [Walk.run, ht] at ok
    | some t =>
      have rest : (t.run n).isSome = true := by simpa [Walk.run, ht] using ok
      simp only [trace, ht, ih t rest, foot, List.range_succ_eq_map, List.map_cons,
        List.map_map, Walk.step_sound ht]
      congr 1
      apply List.map_congr_left
      intro i _
      have runFirst : Langton.run (Langton.step s.state) i = Langton.run s.state (i + 1) := by
        rw [Nat.add_comm, Langton.run_add]
        rfl
      exact congrArg State.pos runFirst

/-- Every physical read in a successful segment occurs in its trace. -/
theorem trace_mem {w : Walk} {i k : Nat} (ok : (w.run k).isSome = true)
    (hi : i < k) : (Langton.run w.state i).pos ∈ trace w k := by
  rw [trace_eq w k ok]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

#print axioms trace_eq

end Langton.Packed
