import Langton.Packed

/-!
The flat replay works directly on a row-major index and a packed colour mask.
Every move checks the destination before committing. A successful replay
therefore agrees with the packed replay, including all colours and the pose.
-/

namespace Langton.Packed.Flat

/-- Shift zero-based grid coordinates back to the centred physical square. -/
private def cell (w x y : Nat) : Cell :=
  ((x : Int) - (w / 2 : Nat), (y : Int) - (w / 2 : Nat))

/-- The row-major index, heading and complete colour mask of the replay. -/
private structure Snapshot where
  pos : Nat
  heading : Heading
  bits : Nat

/-- Reconstruct a packed state from a flat snapshot. -/
private def Snapshot.unpack (s : Snapshot) (w : Nat) : Walk :=
  ⟨w, s.bits, cell w (s.pos % w) (s.pos / w), s.heading⟩

-- Horizontal moves must stay in the same row. A flat range check alone
-- would let an east or west move cross the seam between two rows.
private def advance (w limit p : Nat) (heading : Heading) : Option Nat :=
  match heading with
  | .north => if p + w < limit then some (p + w) else none
  | .east => if p % w + 1 < w then some (p + 1) else none
  | .south => if w ≤ p then some (p - w) else none
  | .west => if 0 < p % w then some (p - 1) else none

private def loop (w limit p : Nat) (heading : Heading) (bits : Nat) :
    Nat → Option Snapshot
  | 0 => some ⟨p, heading, bits⟩
  | n + 1 =>
    let heading := heading.turn (bits.testBit p)
    match advance w limit p heading with
    | none => none
    | some q => loop w limit q heading (bits ^^^ (1 <<< p)) n

/-- Replay a packed walk, requiring its start and every landing to be inside its square. -/
def replay (s : Walk) (n : Nat) : Option Walk := do
  let p ← index s.width s.pos
  let last ← loop s.width (s.width * s.width) p s.heading s.bits n
  return last.unpack s.width

/-- Recover the row-major index of a cell inside the square. -/
private theorem index_cell {w x y : Nat} (hx : x < w) (hy : y < w) :
    index w (cell w x y) = some (x + w * y) := by
  let a := (x : Int) - (w / 2 : Nat) + (w / 2 : Nat)
  let b := (y : Int) - (w / 2 : Nat) + (w / 2 : Nat)
  change (if 0 ≤ a ∧ a < (w : Int) ∧ 0 ≤ b ∧ b < (w : Int) then
    some (a.toNat + w * b.toNat) else none) = _
  simp [a, b, hx, hy]

/-- A successful index lookup supplies both bounded grid coordinates. -/
private theorem index_coordinates {w pos p} (h : index w pos = some p) :
    ∃ x y, x < w ∧ y < w ∧ p = x + w * y ∧ pos = cell w x y := by
  obtain ⟨px, py⟩ := pos
  simp [index] at h
  obtain ⟨⟨hx, hxw, hy, hyw⟩, eq⟩ := h
  refine ⟨_, _, (Int.toNat_lt hx).mpr hxw, (Int.toNat_lt hy).mpr hyw, eq.symm, ?_⟩
  simp [cell, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  change px = px + (w / 2 : Nat) - (w / 2 : Nat) ∧ py = py + (w / 2 : Nat) - (w / 2 : Nat)
  simp

/-- Division and remainder recover the position from the row-major index. -/
private theorem unpack_cell {w x y bits} {heading : Heading} (hx : x < w) :
    Snapshot.unpack ⟨x + w * y, heading, bits⟩ w = ⟨w, bits, cell w x y, heading⟩ := by
  simp [Snapshot.unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left, Nat.div_eq_of_lt hx, Nat.zero_lt_of_lt hx]

/-- Every accepted move stays inside the square and follows the heading. -/
private theorem advance_cell {w x y q heading} (hx : x < w) (hy : y < w)
    (h : advance w (w * w) (x + w * y) heading = some q) :
    ∃ x' y', x' < w ∧ y' < w ∧ q = x' + w * y' ∧
      cell w x' y' = cellAdd (cell w x y) heading.vector := by
  have hxmod : (x + w * y) % w = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  cases heading <;> simp [advance, hxmod] at h <;> rcases h with ⟨edge, rfl⟩
  case north =>
    have hy' : y + 1 < w := by
      apply Nat.lt_of_mul_lt_mul_left (a := w)
      rw [Nat.mul_succ]
      omega
    refine ⟨x, y + 1, hx, hy', ?_, ?_⟩
    · rw [Nat.mul_succ, Nat.add_assoc]
    · simp [cell, cellAdd, Heading.vector]
      omega
  case east =>
    refine ⟨x + 1, y, edge, hy, by omega, ?_⟩
    simp [cell, cellAdd, Heading.vector]
    omega
  case south =>
    cases y with
    | zero => simp [Nat.not_le_of_gt hx] at edge
    | succ y =>
      refine ⟨x, y, hx, by omega, ?_, ?_⟩
      · rw [Nat.mul_succ]
        omega
      · simp [cell, cellAdd, Heading.vector]
        omega
  case west =>
    cases x with
    | zero => contradiction
    | succ x =>
      refine ⟨x, y, by omega, hy, by omega, ?_⟩
      simp [cell, cellAdd, Heading.vector]
      omega

/-- At each step the two replays read and flip the same bit. -/
private theorem loop_agrees {w x y bits n last} {heading : Heading}
    (hx : x < w) (hy : y < w)
    (h : loop w (w * w) (x + w * y) heading bits n = some last) :
    (Walk.mk w bits (cell w x y) heading).run n = some (last.unpack w) := by
  induction n generalizing x y bits heading with
  | zero =>
    simp only [loop, Option.some.injEq] at h
    subst last
    rw [unpack_cell hx]
    rfl
  | succ n ih =>
    simp only [loop] at h
    split at h
    next => contradiction
    next p hp =>
      obtain ⟨x', y', hx', hy', rfl, hcell⟩ := advance_cell hx hy hp
      simp only [Walk.run, Walk.step, index_cell hx hy]
      change (Walk.mk w _ (cellAdd _ _) _).run n = _
      rw [← hcell]
      exact ih hx' hy' h

/-- Every success gives exactly the packed replay's bits, pose and width. -/
theorem replay_agrees {s t : Walk} {n : Nat} (h : replay s n = some t) :
    s.run n = some t := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨last, hlast, ht⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj ht
  obtain ⟨x, y, hx, hy, rfl, hpos⟩ := index_coordinates hp
  obtain ⟨w, bits, pos, heading⟩ := s
  change pos = cell w x y at hpos
  subst pos
  exact loop_agrees hx hy hlast

/-- Every successful replay agrees with physical motion on the whole integer grid. -/
theorem replay_sound {s t : Walk} {n : Nat} (h : replay s n = some t) :
    t.state = Langton.run s.state n :=
  Walk.run_sound (replay_agrees h)

#print axioms replay_agrees
#print axioms replay_sound

end Langton.Packed.Flat
