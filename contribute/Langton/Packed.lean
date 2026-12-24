import Langton.Physical

/-! A finite packed replay that fails if any read falls outside its board. -/

namespace Langton.Packed

private def offset (w : Nat) (x : Int) : Int := x + (w / 2 : Nat)

/-- Flatten a cell inside the centred square of side length `w`. -/
def index (w : Nat) (p : Cell) : Option Nat :=
  let x := offset w p.1
  let y := offset w p.2
  if 0 ≤ x ∧ x < (w : Int) ∧ 0 ≤ y ∧ y < (w : Int) then
    some (x.toNat + w * y.toNat)
  else
    none

private theorem index_inj {w p q i} (hp : index w p = some i) (hq : index w q = some i) :
    p = q := by
  simp [index] at hp hq
  obtain ⟨⟨px, pl, py, _⟩, pe⟩ := hp
  obtain ⟨⟨qx, ql, qy, _⟩, qe⟩ := hq
  have pl' := (Int.toNat_lt px).mpr pl
  have ql' := (Int.toNat_lt qx).mpr ql
  have same := pe.trans qe.symm
  have x : (offset w p.1).toNat = (offset w q.1).toNat := by
    have hm := congrArg (fun k => k % w) same
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt pl', Nat.mod_eq_of_lt ql'] using hm
  have yw : w * (offset w p.2).toNat = w * (offset w q.2).toNat := by omega
  have y := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt pl') yw
  unfold offset at *
  exact Prod.ext (by omega) (by omega)

/-- Interpret the packed board as white outside the square. -/
def board (w bits : Nat) : Board := fun q =>
  match index w q with
  | none => false
  | some i => bits.testBit i

private theorem board_mask {w p i} (h : index w p = some i) :
    board w (1 <<< i) = singleton p := by
  funext q
  by_cases hq : q = p
  · subst q
    simp [board, h, singleton, Nat.one_shiftLeft]
  · cases ht : index w q with
    | none => simp [board, singleton, hq, ht]
    | some j =>
      have ne : i ≠ j := fun he => hq (index_inj (he ▸ ht) h)
      simp [board, singleton, hq, ht, Nat.one_shiftLeft, ne]

private theorem board_xor (w a b : Nat) :
    board w (a ^^^ b) = xorBoard (board w a) (board w b) := by
  funext q
  cases h : index w q <;> simp [board, xorBoard, h]

private theorem board_or (w a b : Nat) (q : Cell) :
    board w (a ||| b) q = (board w a q || board w b q) := by
  cases h : index w q <;> simp [board, h]

private theorem board_zero (w : Nat) : board w 0 = emptyBoard := by
  funext q
  cases h : index w q <;> simp [board, emptyBoard, h]

private def pack (w : Nat) : List Cell → Option Nat
  | [] => some 0
  | p :: ps => do
    let i ← index w p
    let tail ← pack w ps
    return (1 <<< i) ||| tail

private theorem pack_sound {w initial bits} (h : pack w initial = some bits) :
    board w bits = ofCells initial := by
  induction initial generalizing bits with
  | nil =>
    cases Option.some.inj h
    exact board_zero _
  | cons p ps ih =>
    obtain ⟨i, hi, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    funext q
    rw [board_or, board_mask hi, ih ht]
    simp [singleton, ofCells]

/-- The packed colours and the ant's pose, which may be outside the square. -/
structure Walk where
  width : Nat
  bits : Nat
  pos : Cell
  heading : Heading

/-- Interpret every cell of a packed state as a physical colouring. -/
def Walk.state (s : Walk) : State := ⟨board s.width s.bits, s.pos, s.heading⟩

/-- Pack an initial seed if every black cell is in the square. -/
def Walk.start (width : Nat) (initial : List Cell) : Option Walk := do
  let bits ← pack width initial
  return ⟨width, bits, (0, 0), .north⟩

/-- Initialisation preserves the given seed on the whole integer grid. -/
theorem Walk.start_sound {width initial s} (h : Walk.start width initial = some s) :
    s.state = init (ofCells initial) := by
  obtain ⟨bits, hb, hs⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj hs
  exact congrArg init (pack_sound hb)

/-- Refuse a step if its read is outside the square. -/
def Walk.step (s : Walk) : Option Walk := do
  let i ← index s.width s.pos
  let heading := s.heading.turn (s.bits.testBit i)
  return ⟨s.width, s.bits ^^^ (1 <<< i), cellAdd s.pos heading.vector, heading⟩

/-- A successful packed step is a physical Langton step. -/
theorem Walk.step_sound {s t : Walk} (h : s.step = some t) :
    t.state = Langton.step s.state := by
  obtain ⟨i, hi, ht⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj ht
  have hr : read s.state = s.bits.testBit i := by simp [read, state, board, hi]
  rw [Langton.step, hr]
  simp only [state, board_xor, board_mask hi]

/-- Stop with `none` if any of the specified moves reads outside the square. -/
def Walk.run (s : Walk) : Nat → Option Walk
  | 0 => some s
  | n + 1 => do
    let t ← s.step
    t.run n

/-- A successful finite replay agrees with the unbounded-grid model. -/
theorem Walk.run_sound {s t : Walk} {n : Nat} (h : s.run n = some t) :
    t.state = Langton.run s.state n := by
  induction n generalizing s with
  | zero => cases Option.some.inj h; rfl
  | succ n ih =>
    obtain ⟨u, hs, hu⟩ := Option.bind_eq_some_iff.mp h
    rw [ih hu, step_sound hs]
    change Langton.run (Langton.run s.state 1) n = _
    rw [← Langton.run_add, Nat.add_comm 1 n]

private theorem run_pose {s : Walk} {n : Nat} {p : Cell} {h : Heading}
    (checked : (s.run n).map (fun s => (s.pos, s.heading)) = some (p, h)) :
    (Langton.run s.state n).pos = p ∧ (Langton.run s.state n).heading = h := by
  obtain ⟨t, ht, hp⟩ := Option.map_eq_some_iff.mp checked
  rw [← Walk.run_sound ht]
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
/-- From the empty board, at move 1000 the ant is at (8,6) facing south. -/
theorem blank_pose1000 :
    (Langton.run (init emptyBoard) 1000).pos = (8, 6) ∧
      (Langton.run (init emptyBoard) 1000).heading = .south := by
  let s : Walk := ⟨128, 0, (0, 0), .north⟩
  have start : s.state = init emptyBoard := congrArg init (board_zero 128)
  rw [← start]
  apply run_pose
  decide +kernel

#print axioms Walk.start_sound
#print axioms Walk.step_sound
#print axioms Walk.run_sound
#print axioms blank_pose1000

end Langton.Packed
