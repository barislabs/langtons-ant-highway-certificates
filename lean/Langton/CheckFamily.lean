import Langton.CheckPlan

namespace Langton

/-! A finite checker for Cai subsets. Paths and guards are checked by the physical model. -/

/-- A candidate block at a given time, with its expected phase and displacement. -/
structure BlockInput where
  time : Nat
  phase : Nat
  drift : Cell

/-- A prefix read requires a block certificate unless it cannot be a new contact. -/
inductive EarlyInput where
  | initiallyBlack
  | previous (time : Nat)
  | highway (block : BlockInput)

/-- Candidate finite data for one base, indexed by prefix time and ray head. -/
structure AdditionInput where
  base : BlockInput
  early : Array EarlyInput
  heads : List (Cell × Plan)

private def checkAt (s : State) (ps : List Cell) (input : BlockInput) : Bool :=
  checkBlock (run s input.time) (ps ++ foot s input.time) input.phase input.drift

private theorem checkAt_sound {s : State} {ps : List Cell} {input : BlockInput}
    (hps : Covers s.board ps) (checked : checkAt s ps input = true) :
    BlockCert (run s input.time) input.phase input.drift :=
  checkBlock_sound (hps.run input.time) checked

private def checkEarly (initial : List Cell) (i : Nat) (input : EarlyInput) : Bool :=
  let s := init (ofCells initial)
  let contact := run s i
  let q := contact.pos
  match input with
  | .initiallyBlack => decide (q ∈ initial)
  | .previous j => decide (j < i ∧ (run s j).pos = q)
  | .highway block => checkAt (adjust contact (singleton q)) ((initial ++ foot s i) ++ [q]) block

private theorem checkEarly_sound {initial : List Cell} {i : Nat} {q : Cell} {input : EarlyInput}
    (checked : checkEarly initial i input = true) (white : q ∉ initial)
    (first : FirstRead (fun j => (run (init (ofCells initial)) j).pos) q i) :
    ∃ t phase d, BlockCert
      (run (adjust (run (init (ofCells initial)) i) (singleton q)) t) phase d := by
  cases input with
  | initiallyBlack => exact (white (first.1 ▸ of_decide_eq_true checked)).elim
  | previous j =>
    have h : j < i ∧ (run (init (ofCells initial)) j).pos =
        (run (init (ofCells initial)) i).pos := of_decide_eq_true checked
    exact (first.2 j h.1 (h.2.trans first.1)).elim
  | highway block =>
    have base : Covers (init (ofCells initial)).board initial := covers_ofCells initial
    have covers := (base.run i).xor (covers_singleton (run (init (ofCells initial)) i).pos)
    exact ⟨block.time, block.phase, block.drift, first.1 ▸ checkAt_sound covers checked⟩

/-- Test a base, each prefix read and every ray head in that base's certificate. -/
def checkAddition (initial : List Cell) (data : AdditionInput) : Bool :=
  let s := init (ofCells initial)
  let base := run s data.base.time
  let ps := initial ++ foot s data.base.time
  let d := data.base.drift
  checkAt s initial data.base &&
  checkChannels (fun i => (run s i).pos) data.base.time d (data.heads.map Prod.fst) initial &&
  (List.range data.base.time).all (fun i =>
    match data.early[i]? with
    | none => false
    | some input => checkEarly initial i input) &&
  data.heads.all (fun (h, plan) =>
    checkPlan (adjust base (singleton h)) (ps ++ [h]) (difference base 104 d)
      (diffSupport base ps d) (cellNeg d) plan)

/-- Finite checks for one base construct exactly the hypotheses of the family theorem. -/
theorem checkAddition_sound {initial : List Cell} {data : AdditionInput}
    (checked : checkAddition initial data = true) : Nonempty (OneAdditionCert initial) := by
  simp only [checkAddition, Bool.and_eq_true, List.all_eq_true, List.mem_range] at checked
  obtain ⟨⟨⟨hbase, hgeometry⟩, hearly⟩, hlate⟩ := checked
  have covers : Covers (init (ofCells initial)).board initial := covers_ofCells initial
  have block := checkAt_sound covers hbase
  refine ⟨⟨data.base.time, data.heads.map Prod.fst, data.base.phase, data.base.drift,
    block, hgeometry, ?_, ?_⟩⟩
  · intro q i hi white first
    specialize hearly i hi
    split at hearly
    · contradiction
    · exact checkEarly_sound hearly white first
  · intro h hh
    obtain ⟨⟨g, plan⟩, hpair, eq⟩ := List.mem_map.mp hh
    change g = h at eq
    subst g
    have baseCovers := covers.run data.base.time
    exact checkPlan_sound (baseCovers.xor (covers_singleton h)) (baseCovers.diff _)
      block.diagonal.neg (hlate (h, plan) hpair)

/-- A single successful certificate covers an arbitrary added cell for its base. -/
theorem checkAddition_highway {initial : List Cell} {data : AdditionInput}
    (checked : checkAddition initial data = true) (q : Cell) :
    StandardHighway (init (addCell (ofCells initial) q)) := by
  obtain ⟨cert⟩ := checkAddition_sound checked
  exact cert.highway q

/-- Keep one addition fixed in the certificate and let the second range over the grid. -/
theorem check_fixed_and_arbitrary_addition {retained : List Cell} {fixed : Cell}
    {data : AdditionInput} (checked : checkAddition (fixed :: retained) data = true) (q : Cell) :
    StandardHighway (init (addCell (addCell (ofCells retained) fixed) q)) := by
  have eq : addCell (ofCells retained) fixed = ofCells (fixed :: retained) := by
    funext p
    simp [addCell, ofCells, singleton, Bool.or_comm]
  rw [eq]
  exact checkAddition_highway checked q

/-- The input may be in any order, but every pinned base needs a successful certificate. -/
def checkCai (entries : List (List Cell × AdditionInput)) : Bool :=
  bases.all fun b => entries.any fun (initial, data) =>
    decide (initial = b) && checkAddition b data

/-- A successful finite check establishes an eventual highway for every allowed start. -/
theorem checkCai_sound {entries : List (List Cell × AdditionInput)}
    (checked : checkCai entries = true)
    {B : List Cell} (unique : B.Nodup) (subset : B ⊆ cai) (size : B.length = 3 ∨ B.length = 10)
    (q : Cell) : StandardHighway (init (addCell (ofCells B) q)) := by
  apply cai_one_addition _ unique subset size q
  intro b hb
  unfold checkCai at checked
  obtain ⟨⟨_, data⟩, _, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked b hb)
  simp only [Bool.and_eq_true] at h
  exact checkAddition_sound h.2

#print axioms checkAddition_sound
#print axioms check_fixed_and_arbitrary_addition
#print axioms checkCai_sound

end Langton
