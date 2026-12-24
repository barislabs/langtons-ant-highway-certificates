import Langton.Standard
import Langton.Insertion

namespace Langton

/-- The aligned difference must miss the block's entire future translated footprint. -/
structure BlockCert (s : State) (phase : Nat) (d : Cell) : Prop where
  diagonal : Diagonal d
  word : ∀ i, i < 104 → read (run s i) = standard (phase + i)
  fits : FitsBlock s 104 d
  clear : ∀ j, Avoids (shift (difference s 104 d) (scale j (cellNeg d))) s 104

/-- One checked block controls every future block, including poses and colours. -/
theorem BlockCert.standardAt {s phase d} (h : BlockCert s phase d) : StandardAt s phase d := by
  refine ⟨h.diagonal, ?_, ?_, ?_⟩
  · intro n i hi
    rw [repeat_read h.fits h.clear n hi, h.word i hi]
  · intro n
    rw [repeat_blocks h.fits h.clear, moveFrame_pos, adjust_pos]
  · intro n
    rw [repeat_blocks h.fits h.clear, moveFrame_heading, adjust_heading]

/-- Begin from the time at which the finite certificate is supplied. -/
theorem BlockCert.highway {s : State} {t phase : Nat} {d : Cell}
    (h : BlockCert (run s t) phase d) : StandardHighway s :=
  ⟨t, phase, d, h.standardAt⟩

/-- Every future position belongs to a ray through a finite block read. -/
theorem BlockCert.pos {s phase d} (h : BlockCert s phase d) (n i : Nat) (hi : i < 104) :
    (run s (104 * n + i)).pos = cellAdd (run s i).pos (scale n d) := by
  rw [repeat_at h.fits h.clear n (Nat.le_of_lt hi), moveFrame_pos, adjust_pos]

/-- A guard checked against the 104 output rays suffices for infinite propagation. -/
theorem BlockCert.avoids {s phase d} (h : BlockCert s phase d) {A : Board}
    (guard : ∀ n i, i < 104 → A (cellAdd (run s i).pos (scale n d)) = false) :
    ∀ k, Avoids A s k := by
  intro _ j _
  rw [← Nat.div_add_mod j 104, h.pos _ _ (Nat.mod_lt j (by decide))]
  exact guard _ _ (Nat.mod_lt j (by decide))

end Langton
