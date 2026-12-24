import Langton.Coverage
import Langton.Highway

namespace Langton

/-! Combine the first-read partition, extra block insertions and output certificates. -/

/-- An initially white added cell changes no move until it is read. -/
theorem run_added_until {B : Board} {q : Cell} {t : Nat} (white : B q = false)
    (missed : ∀ i < t, (run (init B) i).pos ≠ q) :
    run (init (addCell B q)) t = adjust (run (init B) t) (singleton q) := by
  rw [addCell_eq_xor white]
  change run (adjust (init B) (singleton q)) t = _
  apply run_perturbed
  intro i hi
  simp [singleton, missed i hi]

/-- The data needed at an anchor to repeat its output highway after zero or more insertions. -/
inductive ScatterPlan : State → Board → Cell → Prop where
  | finish {s A v} (t phase : Nat) (d : Cell)
      (block : BlockCert (run s t) phase d)
      (segment : ∀ j, Avoids (shift A (scale j v)) s t)
      (tail : ∀ j m i, i < 104 →
        shift A (scale j v) (rayPoint (run (run s t) i).pos d m) = false) :
      ScatterPlan s A v
  | insert {s A v} (t : Nat) (fits : FitsBlock (run s t) 104 v)
      (segment : ∀ j, Avoids (shift A (scale j v)) s (t + 104))
      (outBlock : ∀ j, Avoids (shift (outgoing (run s t) 104 v A) (scale j (cellNeg v)))
        (run s t) 104)
      (rest : ScatterPlan (run s t) (outgoing (run s t) 104 v A) (cellNeg v)) :
      ScatterPlan s A v

/-- A finite plan for an anchor works for every number of translated difference layers. -/
theorem ScatterPlan.highway {s A v} (plan : ScatterPlan s A v) (n : Nat) :
    StandardHighway (adjust s (layers A v n)) := by
  induction plan with
  | finish t phase d block segment tail =>
    apply standardHighway_of_run (t := t)
    rw [run_perturbed (layers_avoids segment n)]
    apply standardHighway_adjust (block.avoids fun m i hi =>
      layers_false (fun j => tail j m i hi) n)
    exact ⟨0, phase, d, block.standardAt⟩
  | @insert anchor archive step t fits segment outBlock _ ih =>
    have before : Avoids (layers archive step n) anchor t :=
      layers_avoids (fun j i hi => segment j i (by omega)) n
    have inside : ∀ j, Avoids (shift archive (scale j step)) (run anchor t) 104 := by
      intro j i hi
      rw [← run_add]
      exact segment j (t + i) (by omega)
    apply standardHighway_of_run (t := t + 104 * n)
    rw [run_add, run_perturbed before, insert_copies fits inside outBlock]
    exact standardHighway_moveFrame _ ih

/-- These certificate obligations concern a finite base, its prefix, and its ray heads. -/
structure OneAdditionCert (initial : List Cell) where
  cutoff : Nat
  heads : List Cell
  phase : Nat
  drift : Cell
  baseBlock : BlockCert (run (init (ofCells initial)) cutoff) phase drift
  geometry : checkChannels (fun t => (run (init (ofCells initial)) t).pos)
    cutoff drift heads initial = true
  early : ∀ q i, i < cutoff → q ∉ initial →
    FirstRead (fun t => (run (init (ofCells initial)) t).pos) q i →
    ∃ t phase d, BlockCert
      (run (adjust (run (init (ofCells initial)) i) (singleton q)) t) phase d
  late : ∀ h ∈ heads,
    ScatterPlan (adjust (run (init (ofCells initial)) cutoff) (singleton h))
      (difference (run (init (ofCells initial)) cutoff) 104 drift) (cellNeg drift)

private theorem align_late_addition {B : Board} {t n : Nat} {h d : Cell} {A : Board}
    (white : B (rayPoint h d n) = false)
    (missed : ∀ i < t + 104 * n, (run (init B) i).pos ≠ rayPoint h d n)
    (aligned : run (init B) (t + 104 * n) = moveFrame (adjust (run (init B) t) A) (scale n d)) :
    run (init (addCell B (rayPoint h d n))) (t + 104 * n) =
      moveFrame (adjust (adjust (run (init B) t) (singleton h)) A) (scale n d) := by
  rw [run_added_until white missed, aligned]
  simp only [moveFrame_adjust, shift_singleton]
  simp [adjust, rayPoint, xorBoard_assoc, xorBoard_comm (shift A (scale n d))]

/-- A checked finite base covers every location of a single added black square. -/
theorem OneAdditionCert.highway {initial : List Cell} (cert : OneAdditionCert initial) (q : Cell) :
    StandardHighway (init (addCell (ofCells initial) q)) := by
  let s := init (ofCells initial)
  by_cases black : q ∈ initial
  · rw [addCell_eq_self (by simp [ofCells, black])]
    exact cert.baseBlock.highway
  have white : ofCells initial q = false := by simp [ofCells, black]
  have translated : ∀ n i, i < 104 →
      (run s (cert.cutoff + n * 104 + i)).pos =
        rayPoint (run s (cert.cutoff + i)).pos cert.drift n := by
    intro n i hi
    rw [Nat.mul_comm n 104, Nat.add_assoc, run_add s cert.cutoff, run_add s cert.cutoff,
      cert.baseBlock.pos n i hi]
  obtain ⟨coverage, _⟩ := checkChannels_sound cert.baseBlock.diagonal.1
    cert.baseBlock.diagonal.2 translated cert.geometry
  rcases coverage.cases_cell q with never | ⟨i, hi, first⟩ | ⟨h, hh, n, rfl⟩
  · rw [addCell_eq_xor white]
    change StandardHighway (adjust s (singleton q))
    exact standardHighway_adjust (fun _ i _ => by simp [singleton, s, never i])
      cert.baseBlock.highway
  · apply standardHighway_of_run (t := i)
    rw [run_added_until white first.2]
    obtain ⟨t, phase, d, block⟩ := cert.early q i hi black first
    exact block.highway
  · obtain ⟨i, hi, first⟩ := coverage.ray_first_read (n := n) hh
    have missed : ∀ j < cert.cutoff + 104 * n, (run s j).pos ≠ rayPoint h cert.drift n := by
      intro j hj
      exact first.2 j (by rw [Nat.mul_comm]; omega)
    apply standardHighway_of_run (t := cert.cutoff + 104 * n)
    rw [align_late_addition white missed (by
      rw [run_add, repeat_blocks cert.baseBlock.fits cert.baseBlock.clear])]
    exact standardHighway_moveFrame _ ((cert.late h hh).highway n)

/-- Conditional family theorem for the pinned Cai triples and ten-cell subsets. -/
theorem cai_one_addition (certs : ∀ b ∈ bases, Nonempty (OneAdditionCert b))
    {B : List Cell} (unique : B.Nodup) (subset : B ⊆ cai) (size : B.length = 3 ∨ B.length = 10)
    (q : Cell) : StandardHighway (init (addCell (ofCells B) q)) := by
  obtain ⟨b, hb, eq⟩ := base_of_subset unique subset size
  obtain ⟨cert⟩ := certs b hb
  rw [← eq]
  exact cert.highway q

#print axioms ScatterPlan.highway
#print axioms OneAdditionCert.highway
#print axioms cai_one_addition

end Langton
