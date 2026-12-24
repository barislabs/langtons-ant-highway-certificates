import Langton

open Langton

private def drift : Cell := (-2, 2)
private def start : State := init (ofCells exampleSeed)
private def altered : List Cell := (-2000000, 2000000) :: exampleSeed

#guard bases.length == 286
#guard (bases.filter (·.length == 3)).length == 220
#guard (bases.filter (·.length == 10)).length == 66
#guard (run (init emptyBoard) 1).pos == (1,0)
#guard (run start 1).pos == (-1,0)
#guard (run start 1).board (0,0) == false
#guard (run (init emptyBoard) 1).board (0,0) == true
#guard checkBlock start exampleSeed 0 drift
#guard !(checkBlock start exampleSeed 1 drift)
#guard !(checkBlock start exampleSeed 0 (2,2))
#guard (List.range 104).all (fun k =>
  read (run start k) == read (run (init (ofCells altered)) k))
#guard !(checkBlock (init (ofCells altered)) altered 0 drift)
#guard (checkPlan start exampleSeed emptyBoard [] drift (.finish 0 0 drift))
#guard (checkPlan start exampleSeed emptyBoard [] drift (.insert 0 (.finish 0 0 drift)))
#guard !(checkPlan start exampleSeed (singleton (-2000000,2000000)) [(-2000000,2000000)]
  drift (.finish 0 0 drift))
#guard !(checkPlan start exampleSeed (singleton (0,0)) [(0,0)]
  drift (.insert 0 (.finish 0 0 drift)))
#guard !(checkCai [])
#guard !(checkAddition exampleSeed ⟨⟨0,0,drift⟩, #[], []⟩)

private def path (n : Nat) : Cell := rayPoint (0,0) drift (n / 104)
#guard checkChannels path 0 drift [(0,0)] []
#guard !(checkChannels path 0 drift [(0,0)] [(-2000000,2000000)])
#guard !(checkChannels path 0 drift [(-2,2)] [])
#guard checkChannels path 104 drift [(-2,2)] []
#guard !(checkChannels path 104 drift [(0,0)] [])

#guard meet (0,0) (2,2) (4,0) (-2,2)
#guard !(meet (0,0) (2,2) (2,0) (-2,2))
#guard !(meet (0,0) (2,2) (2,4) (-2,2))
#guard meet (0,0) (2,2) (400000,400000) (-2,-2)
#guard !(meet (0,0) (2,2) (-4,-4) (-2,-2))
#guard !(meet (0,0) (2,2) (1,1) (2,2))
#guard meet (0,0) (2,2) (-4,-4) (2,2)

#print axioms Langton.checkAddition_highway
#print axioms Langton.exact_from_mismatch
#print axioms Langton.BlockCert.standardAt
#print axioms Langton.BlockCert.pos
#print axioms Langton.layers_avoid_repetition
#print axioms Langton.cai_one_addition
