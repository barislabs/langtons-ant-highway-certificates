import Langton.Guards
import Langton.Family

namespace Langton

/-- Times are relative to the previous insertion, then to the final suffix. -/
inductive Plan where
  | finish (wait phase : Nat) (drift : Cell)
  | insert (wait : Nat) (rest : Plan)
  deriving Repr

/-- Check a finite list of insertions and the eventual outgoing block. -/
def checkPlan (s : State) (ps : List Cell) (A : Board) (qs : List Cell) (v : Cell) :
    Plan → Bool
  | .finish t phase d =>
    checkBlock (run s t) (ps ++ foot s t) phase d &&
    clearSegment A qs v s t && clearFuture A qs v (run s t) d
  | .insert t rest =>
    let b := run s t
    let bs := ps ++ foot s t
    let E := outgoing b 104 v A
    let es := diffSupport b bs v ++ qs.map (cellAdd · (cellNeg v))
    decide ((run b 104).pos = cellAdd b.pos v) &&
    decide ((run b 104).heading = b.heading) &&
    clearSegment A qs v s (t + 104) &&
    clearSegment E es (cellNeg v) b 104 &&
    checkPlan b bs E es (cellNeg v) rest

/-- Each geometric side condition on infinitely many layers follows from finite tests. -/
theorem checkPlan_sound {s : State} {ps A qs v plan} (hs : Covers s.board ps)
    (ha : Covers A qs) (hv : Diagonal v) (hc : checkPlan s ps A qs v plan = true) :
    ScatterPlan s A v := by
  induction plan generalizing s ps A qs v with
  | finish t phase d =>
    simp only [checkPlan, Bool.and_eq_true] at hc
    obtain ⟨⟨block, seg⟩, tail⟩ := hc
    have cert := checkBlock_sound (hs.run t) block
    exact .finish t phase d cert (clearSegment_sound ha hv seg)
      (clearFuture_sound ha hv cert.diagonal tail)
  | insert t rest ih =>
    simp only [checkPlan, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨pos, head⟩, seg⟩, guard⟩, next⟩ := hc
    have he := ((hs.run t).diff v).xor (ha.translate (cellNeg v))
    exact .insert t ⟨pos, head⟩ (clearSegment_sound ha hv seg)
      (clearSegment_sound he hv.neg guard) (ih (hs.run t) he hv.neg next)

end Langton
