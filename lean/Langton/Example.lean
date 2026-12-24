import Langton.Guards

/-!
The literal seed comes from replaying the blank board for 9977 moves.
Its ant was at (-15, 10), facing west, with 715 black cells.
Keep the black cells on the forward rays through the next 104 reads with
step (-2, -2). Subtract the ant position and rotate (x,y) to (y,-x).

The proof checks this derived board directly using the physical model.
-/

namespace Langton

/-- A finite board prepared from the observed blank-board highway frame. -/
def exampleSeed : List Cell :=
  [(-6, 0), (-5, 0), (-5, 1), (-4, 0), (-4, 2), (-3, -1), (-3, 2),
   (-2, -1), (-2, 1), (-1, 1), (0, 0), (0, 1), (0, 2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The given 13-cell start begins immediately on the standard highway. -/
theorem example_highway : StandardAt (init (ofCells exampleSeed)) 0 (-2, 2) := by
  have cert : checkBlock (init (ofCells exampleSeed)) exampleSeed 0 (-2, 2) = true := by
    decide +kernel
  exact (checkBlock_sound (covers_ofCells exampleSeed) cert).standardAt

#print axioms example_highway

end Langton
