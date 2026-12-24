import Langton.Physical

namespace Langton

/-- The symmetric difference of the first n translates in direction v. -/
def layers (A : Board) (v : Cell) : Nat → Board
  | 0 => emptyBoard
  | n + 1 => xorBoard A (shift (layers A v n) v)

@[simp] theorem layers_empty (v : Cell) (n : Nat) : layers emptyBoard v n = emptyBoard := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layers, ih]

theorem cellAdd_neg_self (v : Cell) : cellAdd v (cellNeg v) = (0, 0) := by
  apply Prod.ext <;> simp [cellAdd, cellNeg] <;> omega

/-- One opposite translation peels off the first layer. -/
theorem shift_layers_succ (A : Board) (v : Cell) (n : Nat) :
    shift (layers A v (n + 1)) (cellNeg v) =
      xorBoard (shift A (cellNeg v)) (layers A v n) := by
  rw [layers, shift_xor, shift_add, cellAdd_neg_self, shift_zero]

/-- A cell that misses all the layers is unaffected by their symmetric difference. -/
theorem layers_false {A : Board} {v : Cell} {q : Cell}
    (h : ∀ j : Nat, shift A (scale j v) q = false) (n : Nat) : layers A v n q = false := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have hq : A q = false := by simpa using h 0
    have hs : layers A v n (cellSub q v) = false := ih (fun j => by
      change shift (shift A (scale j v)) v q = false
      rw [shift_add, ← scale_succ]
      exact h (j + 1))
    simp [layers, xorBoard, shift, hq, hs]

theorem layers_avoids {A : Board} {v : Cell} {s : State} {k : Nat}
    (h : ∀ j : Nat, Avoids (shift A (scale j v)) s k) (n : Nat) :
    Avoids (layers A v n) s k :=
  fun i hi => layers_false (fun j => h j i hi) n

theorem avoids_xor {A B : Board} {s : State} {k : Nat}
    (hA : Avoids A s k) (hB : Avoids B s k) : Avoids (xorBoard A B) s k :=
  fun i hi => by simp [xorBoard, hA i hi, hB i hi]

/-- The block restores its heading and moves by the prescribed displacement. -/
structure FitsBlock (s : State) (k : Nat) (v : Cell) : Prop where
  position : (run s k).pos = cellAdd s.pos v
  heading : (run s k).heading = s.heading

/-- The board difference after one block, in the original frame. -/
def difference (s : State) (k : Nat) (v : Cell) : Board :=
  xorBoard s.board (shift (run s k).board (cellNeg v))

/-- Align a perturbed block and compute its board difference from the anchor. -/
theorem align_after_block {s : State} {k : Nat} {v : Cell} {A : Board}
    (hfit : FitsBlock s k v) (hA : Avoids A s k) :
    moveFrame (run (adjust s A) k) (cellNeg v) =
      adjust s (xorBoard (difference s k v) (shift A (cellNeg v))) := by
  rw [run_perturbed hA]
  have hp := hfit.position
  have hh := hfit.heading
  simp only [moveFrame, adjust, shift_xor, hp, hh, cellAdd_neg, cellSub_add_cancel]
  congr 1
  funext q
  simp [difference, xorBoard]

/-- The same update, expressed in the physical rather than aligned frame. -/
theorem run_block {s : State} {k : Nat} {v : Cell} {A : Board}
    (hfit : FitsBlock s k v) (hA : Avoids A s k) :
    run (adjust s A) k =
      moveFrame (adjust s (xorBoard (difference s k v) (shift A (cellNeg v)))) v := by
  have he := congrArg (fun a => moveFrame a v) (align_after_block hfit hA)
  rw [moveFrame_add, cellAdd_comm (cellNeg v), cellAdd_neg_self, moveFrame_zero] at he
  exact he

/-- The surviving base layer after inserting copies of this block. -/
def outgoing (s : State) (k : Nat) (v : Cell) (A : Board) : Board :=
  xorBoard (difference s k v) (shift A (cellNeg v))

private theorem layers_update (s : State) (k : Nat) (v : Cell) (A : Board) (n m : Nat) :
    xorBoard (difference s k v)
        (shift (xorBoard (layers A v (n + 1))
          (layers (outgoing s k v A) (cellNeg v) m)) (cellNeg v)) =
      xorBoard (layers A v n) (layers (outgoing s k v A) (cellNeg v) (m + 1)) := by
  rw [shift_xor, shift_layers_succ, layers]
  funext q
  simp only [outgoing, xorBoard, Bool.xor_assoc]
  rw [Bool.xor_left_comm (shift A (cellNeg v) q) (layers A v n q),
    Bool.xor_left_comm (difference s k v q) (layers A v n q)]

/-- Insert r copies, consuming r incoming layers and creating r outgoing layers. -/
private theorem insert_copies_aux {s : State} {k : Nat} {v : Cell} {A : Board}
    (hfit : FitsBlock s k v)
    (hA : ∀ j : Nat, Avoids (shift A (scale j v)) s k)
    (hOut : ∀ j : Nat, Avoids (shift (outgoing s k v A) (scale j (cellNeg v))) s k)
    (n m r : Nat) :
    run (adjust s (xorBoard (layers A v (n + r))
        (layers (outgoing s k v A) (cellNeg v) m))) (k * r) =
      moveFrame (adjust s (xorBoard (layers A v n)
        (layers (outgoing s k v A) (cellNeg v) (m + r)))) (scale r v) := by
  induction r generalizing n m with
  | zero => simp [run]
  | succ r ih =>
    have he : n + (r + 1) = n + 1 + r := by omega
    rw [he, Nat.mul_succ, run_add, ih (n + 1) m, run_translated]
    rw [run_block hfit (avoids_xor (layers_avoids hA (n + 1)) (layers_avoids hOut (m + r)))]
    rw [layers_update, moveFrame_add, cellAdd_comm v, ← scale_succ]
    rfl

/-- After r extra copies, n − r incoming layers and r outgoing layers remain. -/
theorem insert_prefix {s : State} {k : Nat} {v : Cell} {A : Board}
    (hfit : FitsBlock s k v)
    (hA : ∀ j : Nat, Avoids (shift A (scale j v)) s k)
    (hOut : ∀ j : Nat, Avoids (shift (outgoing s k v A) (scale j (cellNeg v))) s k)
    {n r : Nat} (hr : r ≤ n) :
    run (adjust s (layers A v n)) (k * r) =
      moveFrame (adjust s (xorBoard (layers A v (n - r))
        (layers (outgoing s k v A) (cellNeg v) r))) (scale r v) := by
  have hnr : n - r + r = n := by omega
  simpa [hnr, layers] using insert_copies_aux hfit hA hOut (n - r) 0 r

/-- The endpoint after inserting n extra copies has only the outgoing layers. -/
theorem insert_copies {s : State} {k : Nat} {v : Cell} {A : Board}
    (hfit : FitsBlock s k v)
    (hA : ∀ j : Nat, Avoids (shift A (scale j v)) s k)
    (hOut : ∀ j : Nat, Avoids (shift (outgoing s k v A) (scale j (cellNeg v))) s k)
    (n : Nat) :
    run (adjust s (layers A v n)) (k * n) =
      moveFrame (adjust s (layers (outgoing s k v A) (cellNeg v) n)) (scale n v) := by
  simpa [layers] using insert_prefix hfit hA hOut (Nat.le_refl n)

/-- Infinite block repetition, with the full aligned board at each block boundary. -/
theorem repeat_blocks {s : State} {k : Nat} {v : Cell}
    (hfit : FitsBlock s k v)
    (hD : ∀ j : Nat, Avoids (shift (difference s k v) (scale j (cellNeg v))) s k)
    (n : Nat) :
    run s (k * n) =
      moveFrame (adjust s (layers (difference s k v) (cellNeg v) n)) (scale n v) := by
  have ho : outgoing s k v emptyBoard = difference s k v := by simp [outgoing]
  simpa [ho] using insert_copies (A := emptyBoard) hfit (fun _ _ _ => rfl)
    (by simpa [ho] using hD) n

/-- State at any phase of a repeated block, including its complete board. -/
theorem repeat_at {s : State} {k : Nat} {v : Cell}
    (hfit : FitsBlock s k v)
    (hD : ∀ j : Nat, Avoids (shift (difference s k v) (scale j (cellNeg v))) s k)
    (n : Nat) {i : Nat} (hi : i ≤ k) :
    run s (k * n + i) =
      moveFrame (adjust (run s i) (layers (difference s k v) (cellNeg v) n)) (scale n v) := by
  rw [run_add, repeat_blocks hfit hD, run_translated,
    run_perturbed (fun j hj => layers_avoids hD n j (by omega))]

/-- A repeated block reads the same colour at its corresponding phases. -/
theorem repeat_read {s : State} {k : Nat} {v : Cell}
    (hfit : FitsBlock s k v)
    (hD : ∀ j : Nat, Avoids (shift (difference s k v) (scale j (cellNeg v))) s k)
    (n : Nat) {i : Nat} (hi : i < k) : read (run s (k * n + i)) = read (run s i) := by
  rw [repeat_at hfit hD n (by omega), read_moveFrame, read_adjust (layers_avoids hD n i hi)]

/-- Guard agreement on all translated block reads covers the full repeated walk. -/
theorem layers_avoid_repetition {s : State} {k : Nat} {v w : Cell} {A : Board}
    (hk : 0 < k) (hfit : FitsBlock s k v)
    (hD : ∀ j : Nat, Avoids (shift (difference s k v) (scale j (cellNeg v))) s k)
    (hSep : ∀ j n i : Nat, i < k →
      shift A (scale j w) (cellAdd (run s i).pos (scale n v)) = false)
    (m t : Nat) : layers A w m (run s t).pos = false := by
  have ht := Nat.div_add_mod t k
  have hi := Nat.mod_lt t hk
  rw [← ht, repeat_at hfit hD (t / k) (by omega), moveFrame_pos, adjust_pos]
  exact layers_false (fun j => hSep j (t / k) (t % k) hi) m

/-- The sequence of colours is k-periodic from time t onwards. -/
def PeriodicFrom (s : State) (k t : Nat) : Prop :=
  ∀ i, t ≤ i → read (run s (i + k)) = read (run s i)

/-- Time t is the first time with a k-periodic suffix. -/
def FirstPeriodicTime (s : State) (k t : Nat) : Prop :=
  PeriodicFrom s k t ∧ ∀ u < t, ¬ PeriodicFrom s k u

/-- A mismatch one move before a periodic suffix excludes every earlier start. -/
theorem exact_from_mismatch {s : State} {k t : Nat} (h : PeriodicFrom s k t)
    (hm : t = 0 ∨ read (run s (t - 1)) ≠ read (run s (t - 1 + k))) :
    FirstPeriodicTime s k t := by
  refine ⟨h, fun u hu h' => ?_⟩
  rcases hm with h0 | hne
  · omega
  · exact hne (h' (t - 1) (by omega)).symm

/-- A copied suffix preserves an exact onset if it includes the predecessor read. -/
theorem exact_from_copied_suffix {s t : State} {k origin copied onset : Nat}
    (h : ∀ i, read (run t (copied + i)) = read (run s (origin + i)))
    (hp : PeriodicFrom s k onset) (hfrom : origin < onset)
    (hm : read (run s (onset - 1)) ≠ read (run s (onset - 1 + k))) :
    FirstPeriodicTime t k (copied + (onset - origin)) := by
  apply exact_from_mismatch
  · intro j hj
    have hleft : copied + (j - copied + k) = j + k := by omega
    have hright : copied + (j - copied) = j := by omega
    have hl := h (j - copied + k)
    have hr := h (j - copied)
    rw [hleft, ← Nat.add_assoc] at hl
    rw [hright] at hr
    rw [hl, hr]
    exact hp _ (by omega)
  · right
    have hleft : copied + (onset - 1 - origin) = copied + (onset - origin) - 1 := by omega
    have hright : copied + (onset - 1 - origin + k) =
        copied + (onset - origin) - 1 + k := by omega
    have hidx : origin + (onset - 1 - origin) = onset - 1 := by omega
    have hl := h (onset - 1 - origin)
    have hr := h (onset - 1 - origin + k)
    rw [hleft, hidx] at hl
    rw [hright, ← Nat.add_assoc, hidx] at hr
    rw [hl, hr]
    exact hm

end Langton
