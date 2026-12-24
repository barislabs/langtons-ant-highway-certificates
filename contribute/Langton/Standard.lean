import Langton.Physical

/-!
# What counts as a standard highway

The bits are the observed blank-board word from move 9977, in time order.
We use this literal as the definition, independently of that numerical observation.
A witness records every future read and the position and heading at every block boundary.
-/

namespace Langton

/-- The 104 observed colours, white = 0, black = 1. -/
def word : List Bool :=
  ("1011000011011000011000011010000101111000010010000111" ++
   "1010000100001111010000101100111100110000110010110110").toList.map (· == '1')

theorem word_length : word.length = 104 := by decide

def standard (i : Nat) : Bool := word[i % 104]?.getD false

def Diagonal (d : Cell) : Prop :=
  (d.1 = 2 ∨ d.1 = -2) ∧ (d.2 = 2 ∨ d.2 = -2)

/-- The whole infinite suffix, from a given physical state and cyclic phase. -/
structure StandardAt (s : State) (phase : Nat) (d : Cell) : Prop where
  diagonal : Diagonal d
  colours : ∀ n i : Nat, i < 104 → read (run s (104 * n + i)) = standard (phase + i)
  positions : ∀ n, (run s (104 * n)).pos = cellAdd s.pos (scale n d)
  headings : ∀ n, (run s (104 * n)).heading = s.heading

def StandardHighway (s : State) : Prop := ∃ t phase d, StandardAt (run s t) phase d

/-- A finite prefix does not affect eventual highway formation. -/
theorem standardHighway_of_run {s : State} {t : Nat}
    (h : StandardHighway (run s t)) : StandardHighway s := by
  obtain ⟨u, phase, d, H⟩ := h
  exact ⟨t + u, phase, d, by rw [run_add]; exact H⟩

/-- Translate the whole suffix, without changing the period or its drift. -/
theorem standardHighway_moveFrame {s : State} (v : Cell) (h : StandardHighway s) :
    StandardHighway (moveFrame s v) := by
  obtain ⟨t, phase, d, H⟩ := h
  refine ⟨t, phase, d, H.diagonal, ?_, ?_, ?_⟩
  · intro n i hi
    rw [run_translated, run_translated, read_moveFrame]
    exact H.colours n i hi
  · intro n
    rw [run_translated, run_translated, moveFrame_pos, moveFrame_pos, H.positions,
        cellAdd_assoc, cellAdd_assoc, cellAdd_comm v]
  · intro n
    rw [run_translated, run_translated, moveFrame_heading, moveFrame_heading, H.headings]

/-- A difference never read preserves an existing highway. -/
theorem standardHighway_adjust {s : State} {A : Board}
    (ha : ∀ k, Avoids A s k) (h : StandardHighway s) :
    StandardHighway (adjust s A) := by
  obtain ⟨t, phase, d, H⟩ := h
  refine ⟨t, phase, d, H.diagonal, ?_, ?_, ?_⟩
  · intro n i hi
    rw [← run_add, read_perturbed (ha _), run_add]
    exact H.colours n i hi
  · intro n
    rw [← run_add, run_perturbed (ha _), adjust_pos, run_add, run_perturbed (ha t),
        adjust_pos, H.positions]
  · intro n
    rw [← run_add, run_perturbed (ha _), adjust_heading, run_add, run_perturbed (ha t),
        adjust_heading, H.headings]

/-- Peiyuan Cai's seed, in the order of row one of the pinned atlas file. -/
def cai : List Cell :=
  [(-2, 1), (1, 9), (1, 11), (2, -11), (2, -3), (2, 0),
   (2, 11), (3, -10), (4, 10), (9, -2), (9, 4), (11, -1)]

theorem cai_nodup : cai.Nodup := by decide

private def choices : List Cell → List (List Cell)
  | [] => [[]]
  | a :: xs => let rest := choices xs; rest ++ rest.map (a :: ·)

private theorem choices_complete {xs ys : List Cell} (h : xs.Sublist ys) :
    xs ∈ choices ys := by
  induction h with
  | slnil => simp [choices]
  | cons a _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

/-- All bases, indexed by the subsequence of the fixed seed. -/
def bases : List (List Cell) :=
  (choices cai).filter fun b => b.length == 3 || b.length == 10

theorem in_bases {B : List Cell} (h : B.Sublist cai) (k : B.length = 3 ∨ B.length = 10) :
    B ∈ bases :=
  List.mem_filter.mpr ⟨choices_complete h, by simpa using k⟩

/-- Ordering a distinct subset as in the atlas does not change the board. -/
theorem base_of_subset {B : List Cell} (hn : B.Nodup) (hs : B ⊆ cai)
    (hk : B.length = 3 ∨ B.length = 10) :
    ∃ b ∈ bases, ofCells b = ofCells B := by
  let b := cai.filter fun x => decide (x ∈ B)
  have sub : b.Sublist cai := List.filter_sublist
  have eq : ∀ x, x ∈ b ↔ x ∈ B := by
    intro x
    simp [b]
    exact fun hx => hs hx
  have perm := (List.perm_ext_iff_of_nodup (sub.nodup cai_nodup) hn).mpr eq
  refine ⟨b, in_bases sub (by rw [perm.length_eq]; exact hk), ?_⟩
  funext x
  simp [ofCells, eq]

end Langton
