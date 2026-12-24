import Init

namespace Langton

/-- Cells of the full grid, with positive axes east and north. -/
abbrev Cell := Int × Int

/-- A colour at every integer grid cell, where true means black. -/
abbrev Board := Cell → Bool

/-- Componentwise addition of grid vectors. -/
def cellAdd (p q : Cell) : Cell := (p.1 + q.1, p.2 + q.2)
/-- Componentwise subtraction of grid vectors. -/
def cellSub (p q : Cell) : Cell := (p.1 - q.1, p.2 - q.2)
/-- The opposite of a grid displacement. -/
def cellNeg (v : Cell) : Cell := (-v.1, -v.2)
/-- A grid displacement repeated n times. -/
def scale (n : Nat) (v : Cell) : Cell := ((n : Int) * v.1, (n : Int) * v.2)

theorem cellAdd_assoc (p q r : Cell) :
    cellAdd (cellAdd p q) r = cellAdd p (cellAdd q r) := by
  apply Prod.ext <;> simp [cellAdd, Int.add_assoc]

theorem cellAdd_comm (p q : Cell) : cellAdd p q = cellAdd q p := by
  apply Prod.ext <;> simp [cellAdd, Int.add_comm]

@[simp] theorem cellAdd_zero (p : Cell) : cellAdd p (0, 0) = p := by
  cases p
  simp [cellAdd]

@[simp] theorem cellSub_zero (p : Cell) : cellSub p (0, 0) = p := by
  cases p
  simp [cellSub]

@[simp] theorem cellSub_add_cancel (p q : Cell) : cellSub (cellAdd p q) q = p := by
  apply Prod.ext <;> simp [cellSub, cellAdd]

@[simp] theorem cellAdd_sub_cancel (p q : Cell) : cellAdd (cellSub p q) q = p := by
  apply Prod.ext <;> simp [cellSub, cellAdd]

@[simp] theorem cellSub_neg (p q : Cell) : cellSub p (cellNeg q) = cellAdd p q := by
  apply Prod.ext <;> simp [cellSub, cellAdd, cellNeg, Int.sub_eq_add_neg]

@[simp] theorem cellAdd_neg (p q : Cell) : cellAdd p (cellNeg q) = cellSub p q := by
  apply Prod.ext <;> simp [cellSub, cellAdd, cellNeg, Int.sub_eq_add_neg]

@[simp] theorem cellNeg_neg (v : Cell) : cellNeg (cellNeg v) = v := by
  apply Prod.ext <;> simp [cellNeg]

theorem cellSub_add (p q r : Cell) :
    cellSub (cellSub p r) q = cellSub p (cellAdd q r) := by
  apply Prod.ext <;> simp [cellSub, cellAdd] <;> omega

@[simp] theorem scale_zero (v : Cell) : scale 0 v = (0, 0) := by
  simp [scale]

theorem scale_succ (n : Nat) (v : Cell) : scale (n + 1) v = cellAdd (scale n v) v := by
  apply Prod.ext <;> simp [scale, cellAdd, Int.add_mul]

theorem scale_neg (n : Nat) (v : Cell) : scale n (cellNeg v) = cellNeg (scale n v) := by
  apply Prod.ext <;> simp [scale, cellNeg, Int.mul_neg]

/-- The board that is white everywhere. -/
def emptyBoard : Board := fun _ => false
/-- Pointwise symmetric difference of two colourings. -/
def xorBoard (A B : Board) : Board := fun q => A q ^^ B q
/-- A board with exactly one black cell. -/
def singleton (p : Cell) : Board := fun q => decide (q = p)
/-- The listed cells are black and all other cells are white. -/
def ofCells (ps : List Cell) : Board := fun q => decide (q ∈ ps)
/-- Set the chosen cell to black. -/
def addCell (A : Board) (p : Cell) : Board := fun q => A q || singleton p q

/-- Translate a board by pulling back its colour queries. -/
def shift (A : Board) (v : Cell) : Board := fun q => A (cellSub q v)

@[simp] theorem xorBoard_empty (A : Board) : xorBoard A emptyBoard = A := by
  funext q
  simp [xorBoard, emptyBoard]

@[simp] theorem empty_xorBoard (A : Board) : xorBoard emptyBoard A = A := by
  funext q
  simp [xorBoard, emptyBoard]

theorem xorBoard_assoc (A B C : Board) :
    xorBoard (xorBoard A B) C = xorBoard A (xorBoard B C) := by
  funext q
  exact Bool.xor_assoc _ _ _

theorem xorBoard_comm (A B : Board) : xorBoard A B = xorBoard B A := by
  funext q
  simp [xorBoard, Bool.xor_comm]

@[simp] theorem shift_zero (A : Board) : shift A (0, 0) = A := by
  funext q
  simp [shift]

@[simp] theorem shift_empty (v : Cell) : shift emptyBoard v = emptyBoard := rfl

theorem shift_xor (A B : Board) (v : Cell) :
    shift (xorBoard A B) v = xorBoard (shift A v) (shift B v) := rfl

theorem shift_add (A : Board) (v w : Cell) :
    shift (shift A v) w = shift A (cellAdd v w) := by
  funext q
  simp [shift, cellSub_add]

@[simp] theorem shift_singleton (p v : Cell) :
    shift (singleton p) v = singleton (cellAdd p v) := by
  funext q
  simp only [shift, singleton, decide_eq_decide]
  constructor
  · intro h
    simpa using congrArg (fun x => cellAdd x v) h
  · intro h
    simpa using congrArg (fun x => cellSub x v) h

theorem addCell_eq_self {A : Board} {q : Cell} (h : A q = true) : addCell A q = A := by
  funext p
  by_cases hp : p = q
  · subst p
    simp [addCell, h]
  · simp [addCell, singleton, hp]

theorem addCell_eq_xor {A : Board} {q : Cell} (h : A q = false) :
    addCell A q = xorBoard A (singleton q) := by
  funext p
  by_cases hp : p = q
  · subst p
    simp [addCell, xorBoard, h]
  · simp [addCell, xorBoard, singleton, hp]

/-- The ant faces one of the four compass directions. -/
inductive Heading where
  | north | east | south | west
  deriving DecidableEq, Repr

/-- Turn right on white and left on black. -/
def Heading.turn (black : Bool) (h : Heading) : Heading :=
  match black, h with
  | false, .north | true, .south => .east
  | false, .east | true, .west => .south
  | false, .south | true, .north => .west
  | false, .west | true, .east => .north

/-- The unit displacement in the given direction. -/
def Heading.vector : Heading → Cell
  | .north => (0, 1)
  | .east => (1, 0)
  | .south => (0, -1)
  | .west => (-1, 0)

/-- The whole colouring and the ant's pose before a read. -/
structure State where
  board : Board
  pos : Cell
  heading : Heading

/-- The initial ant is at the origin facing north. -/
def init (B : Board) : State := ⟨B, (0, 0), .north⟩

/-- Read the colour directly under the ant. -/
def read (s : State) : Bool := s.board s.pos

/-- Turn from the colour at the current cell, flip it, then advance. -/
def step (s : State) : State :=
  let h := s.heading.turn (read s)
  ⟨xorBoard s.board (singleton s.pos), cellAdd s.pos h.vector, h⟩

/-- The state after a given number of moves from s. -/
def run (s : State) : Nat → State
  | 0 => s
  | n + 1 => step (run s n)

theorem run_add (s : State) (m n : Nat) : run s (m + n) = run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

/-- A copy of a state with only the named board difference. -/
def adjust (s : State) (A : Board) : State := {s with board := xorBoard s.board A}

/-- Translate both the board and ant into the physical frame at displacement v. -/
def moveFrame (s : State) (v : Cell) : State :=
  ⟨shift s.board v, cellAdd s.pos v, s.heading⟩

@[simp] theorem adjust_pos (s : State) (A : Board) : (adjust s A).pos = s.pos := rfl
@[simp] theorem adjust_heading (s : State) (A : Board) :
    (adjust s A).heading = s.heading := rfl
@[simp] theorem moveFrame_pos (s : State) (v : Cell) :
    (moveFrame s v).pos = cellAdd s.pos v := rfl
@[simp] theorem moveFrame_heading (s : State) (v : Cell) :
    (moveFrame s v).heading = s.heading := rfl

@[simp] theorem adjust_empty (s : State) : adjust s emptyBoard = s := by
  cases s
  simp [adjust]

@[simp] theorem moveFrame_zero (s : State) : moveFrame s (0, 0) = s := by
  cases s
  simp [moveFrame]

theorem moveFrame_add (s : State) (v w : Cell) :
    moveFrame (moveFrame s v) w = moveFrame s (cellAdd v w) := by
  simp [moveFrame, shift_add, cellAdd_assoc]

theorem moveFrame_adjust (s : State) (A : Board) (v : Cell) :
    moveFrame (adjust s A) v = adjust (moveFrame s v) (shift A v) := rfl

theorem read_adjust {s : State} {A : Board} (h : A s.pos = false) :
    read (adjust s A) = read s := by
  simp [read, adjust, xorBoard, h]

@[simp] theorem read_moveFrame (s : State) (v : Cell) : read (moveFrame s v) = read s :=
  congrArg s.board (cellSub_add_cancel s.pos v)

private theorem step_adjust {s : State} {A : Board} (h : A s.pos = false) :
    step (adjust s A) = adjust (step s) A := by
  simp only [step, adjust_pos, adjust_heading, read_adjust h]
  congr 1
  funext q
  exact Bool.xor_right_comm _ _ _

private theorem step_moveFrame (s : State) (v : Cell) :
    step (moveFrame s v) = moveFrame (step s) v := by
  simp only [step, read_moveFrame]
  simp only [moveFrame, shift_xor, shift_singleton]
  rw [cellAdd_assoc, cellAdd_assoc, cellAdd_comm v]

/-- A perturbation is absent from all cells read in the specified finite segment. -/
def Avoids (A : Board) (s : State) (k : Nat) : Prop :=
  ∀ i < k, A (run s i).pos = false

/-- A missed perturbation survives a segment as the same board difference. -/
theorem run_perturbed {A : Board} {s : State} {k : Nat} (h : Avoids A s k) :
    run (adjust s A) k = adjust (run s k) A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, run, ih (fun i hi => h i (by omega)), step_adjust (h k (by omega))]

/-- The colour at a missed read is copied exactly, including on revisits. -/
theorem read_perturbed {A : Board} {s : State} {i : Nat} (h : Avoids A s (i + 1)) :
    read (run (adjust s A) i) = read (run s i) := by
  rw [run_perturbed (fun j hj => h j (by omega)), read_adjust (h i (by omega))]

/-- Translation commutes with all finite physical runs. -/
theorem run_translated (s : State) (k : Nat) (v : Cell) :
    run (moveFrame s v) k = moveFrame (run s k) v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, run, ih, step_moveFrame]

/-- Copy a finite anchor segment in its translated physical frame. -/
theorem cover_through {A : Board} {s : State} {k : Nat} (v : Cell) (h : Avoids A s k) :
    run (moveFrame (adjust s A) v) k = moveFrame (adjust (run s k) A) v := by
  rw [run_translated, run_perturbed h]

/-- The read at a phase before the end of a copied segment. -/
theorem cover_read {A : Board} {s : State} {k : Nat} (v : Cell) (h : Avoids A s k)
    {i : Nat} (hi : i < k) :
    read (run (moveFrame (adjust s A) v) i) = read (run s i) := by
  rw [run_translated, read_moveFrame, read_perturbed (fun j hj => h j (by omega))]

/-- An entirely missed perturbation copies all times of the anchor suffix. -/
theorem cover_forever {A : Board} {s : State} (v : Cell)
    (h : ∀ i, A (run s i).pos = false) (i : Nat) :
    (run (moveFrame (adjust s A) v) i).pos = cellAdd (run s i).pos v ∧
    (run (moveFrame (adjust s A) v) i).heading = (run s i).heading ∧
    read (run (moveFrame (adjust s A) v) i) = read (run s i) := by
  rw [cover_through v (fun j _ => h j), moveFrame_pos, moveFrame_heading,
    adjust_pos, adjust_heading, read_moveFrame, read_adjust (h i)]
  exact ⟨rfl, rfl, rfl⟩

end Langton
