import Langton.Shared
import Langton.FastGuard

namespace Langton.Packed.Narrow

/-- Pack the colours into a new square while preserving the original pose. -/
def atPose (w : Nat) (black : List Cell) (pos : Cell) (heading : Heading) : Option Walk :=
  (Walk.start w black).map fun s => { s with pos, heading }

private theorem atPose_board {w black pos heading s}
    (h : atPose w black pos heading = some s) : s.state = ⟨ofCells black, pos, heading⟩ := by
  obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.mp h
  subst s
  exact congrArg (fun t : State => {t with pos, heading}) (Walk.start_sound hu)

/-- Two complete encodings of the same colour list describe the same physical state. -/
theorem sameState {w v black pos heading wide narrow}
    (hw : atPose w black pos heading = some wide)
    (hv : atPose v black pos heading = some narrow) : wide.state = narrow.state :=
  (atPose_board hw).trans (atPose_board hv).symm

/-- Replay from the narrowed representation at a checked physical contact. -/
theorem branch {checkpoint contact toggle narrow last : Walk} {k t phase : Nat} {q d : Cell}
    (reached : Flat.replay checkpoint k = some contact)
    (mask : Walk.start contact.width [q] = some toggle)
    (same : (Shared.flip contact toggle).state = narrow.state)
    (suffix : narrow.run t = some last)
    (block : BlockCert last.state phase d) : Shared.Branch (run checkpoint.state k) q := by
  have adjusted : (Shared.flip contact toggle).state = adjust contact.state (singleton q) := by
    have packed : board contact.width toggle.bits = singleton q := by
      rw [start_board mask]
      funext p
      simp [ofCells, singleton]
    simp only [Shared.flip, Walk.state, adjust]
    congr 1
    funext p
    rw [xorBoard, ← packed]
    cases hp : index contact.width p <;> simp [board, hp]
  refine ⟨t, phase, d, ?_⟩
  rw [← Flat.replay_sound reached, ← adjusted, same, ← Walk.run_sound suffix]
  exact block

#print axioms sameState
#print axioms branch

end Langton.Packed.Narrow
