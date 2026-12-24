import Langton.Shared

namespace Langton.Scheduled

/-- The exact result type of `interval` in a generated early job's final module. -/
def EarlyInterval (seed : List Cell) (lo hi : Nat) : Prop :=
  ∀ q i, lo ≤ i → i < hi → q ∉ seed →
    FirstRead (fun j => (run (init (ofCells seed)) j).pos) q i →
    Shared.Branch (run (init (ofCells seed)) i) q

/-- The early field of a certificate cut off at `hi`. -/
def EarlyPrefix (seed : List Cell) (hi : Nat) : Prop :=
  ∀ q i, i < hi → q ∉ seed →
    FirstRead (fun j => (run (init (ofCells seed)) j).pos) q i →
    Shared.Branch (run (init (ofCells seed)) i) q

/-- Two adjacent half-open intervals cover the joined interval. -/
theorem EarlyInterval.join {seed : List Cell} {lo mid hi : Nat}
    (left : EarlyInterval seed lo mid) (right : EarlyInterval seed mid hi) :
    EarlyInterval seed lo hi := by
  intro q i hlo hhi white first
  by_cases cut : i < mid
  · exact left q i hlo cut white first
  · exact right q i (Nat.le_of_not_gt cut) hhi white first

/-- An interval starting at zero supplies every branch before its upper endpoint. -/
theorem EarlyInterval.asPrefix {seed : List Cell} {hi : Nat}
    (interval : EarlyInterval seed 0 hi) : EarlyPrefix seed hi :=
  fun q i upper white first => interval q i (Nat.zero_le i) upper white first

#print axioms EarlyInterval.join
#print axioms EarlyInterval.asPrefix

end Langton.Scheduled
