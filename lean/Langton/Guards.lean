import Langton.Coverage
import Langton.Highway

/-! Finite witnesses for the two geometric guards in the scattering proof. -/

namespace Langton

/-- A finite overestimate of the black cells. Overlaps and duplicates are harmless. -/
def Covers (A : Board) (ps : List Cell) : Prop := ∀ q, A q = true → q ∈ ps

theorem covers_ofCells (ps : List Cell) : Covers (ofCells ps) ps := by
  simp [Covers, ofCells]

theorem Covers.xor {A B ps qs} (ha : Covers A ps) (hb : Covers B qs) :
    Covers (xorBoard A B) (ps ++ qs) := by
  intro q h
  cases hq : A q
  · exact List.mem_append_right _ (hb q (by simpa [xorBoard, hq] using h))
  · exact List.mem_append_left _ (ha q hq)

theorem Covers.translate {A ps} (ha : Covers A ps) (v : Cell) :
    Covers (shift A v) (ps.map (cellAdd · v)) := by
  intro q h
  exact List.mem_map.mpr ⟨_, ha (cellSub q v) h, cellAdd_sub_cancel q v⟩

theorem covers_singleton (q : Cell) : Covers (singleton q) [q] := by
  simp [Covers, singleton]

def foot (s : State) (k : Nat) : List Cell :=
  (List.range k).map fun i => (run s i).pos

/-- Every new black cell must have been read before this time. -/
theorem Covers.run {s : State} {ps} (h : Covers s.board ps) (k : Nat) :
    Covers (Langton.run s k).board (ps ++ foot s k) := by
  induction k with
  | zero => simpa [foot, Langton.run] using h
  | succ k ih =>
    have hh := ih.xor (covers_singleton (Langton.run s k).pos)
    simpa [foot, List.range_succ, Langton.run, step] using hh

def diffSupport (s : State) (ps : List Cell) (d : Cell) : List Cell :=
  ps ++ (ps ++ foot s 104).map (cellAdd · (cellNeg d))

theorem Covers.diff {s : State} {ps} (h : Covers s.board ps) (d : Cell) :
    Covers (difference s 104 d) (diffSupport s ps d) :=
  h.xor ((h.run 104).translate (cellNeg d))

/-- Distance to the intersection of the two supporting lines for perpendicular
diagonal steps. Only use the candidate after rechecking equality of the two cells. -/
def crossDepth (p d q : Cell) : Nat :=
  let x := if d.1 = 2 then q.1 - p.1 else p.1 - q.1
  let y := if d.2 = 2 then q.2 - p.2 else p.2 - q.2
  ((x + y) / 4).toNat

/-- Parallel rays meet at one of the heads, otherwise there is one candidate. -/
def meet (p d q e : Cell) : Bool :=
  onRay p d q || onRay q e p ||
    decide (rayPoint p d (crossDepth p d q) = rayPoint q e (crossDepth q e p))

private theorem meet_of_eq {p d q e : Cell} (hd : Diagonal d) (he : Diagonal e)
    {n m : Nat} (h : rayPoint p d n = rayPoint q e m) : meet p d q e = true := by
  simp only [meet, Bool.or_eq_true, onRay_iff hd.1, onRay_iff he.1, decide_eq_true_eq]
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  by_cases par : d = e ∨ d = cellNeg e
  · left
    rcases par with rfl | hn
    · by_cases le : m ≤ n
      · left
        refine ⟨n - m, ?_⟩
        rcases hd.1 with a | a <;> rcases hd.2 with b | b <;>
          simp [cellAdd, scale, a, b, Prod.ext_iff] at hx hy ⊢ <;> omega
      · right
        refine ⟨m - n, ?_⟩
        rcases hd.1 with a | a <;> rcases hd.2 with b | b <;>
          simp [cellAdd, scale, a, b, Prod.ext_iff] at hx hy ⊢ <;> omega
    · left
      refine ⟨n + m, ?_⟩
      rcases he.1 with a | a <;> rcases he.2 with b | b <;>
        simp [cellAdd, scale, hn, cellNeg, a, b, Prod.ext_iff] at hx hy ⊢ <;> omega
  right
  suffices hc : crossDepth p d q = n ∧ crossDepth q e p = m by
    rw [hc.1, hc.2, h]
  rcases hd.1 with a | a <;> rcases hd.2 with b | b <;>
    rcases he.1 with c | c <;> rcases he.2 with f | f <;>
    simp [cellAdd, scale, crossDepth, cellNeg, Prod.ext_iff, a, b, c, f] at hx hy par ⊢ <;>
    omega

/-- Test just the support cells where the board difference actually holds. -/
def clearSegment (A : Board) (ps : List Cell) (v : Cell) (s : State) (t : Nat) : Bool :=
  ps.all fun p => !A p || (foot s t).all fun q => !onRay p v q

def clearFuture (A : Board) (ps : List Cell) (v : Cell) (s : State) (d : Cell) : Bool :=
  ps.all fun p => !A p || (foot s 104).all fun q => !meet p v q d

private theorem foot_mem {s : State} {i t : Nat} (hi : i < t) : (run s i).pos ∈ foot s t :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem ray_back (p v : Cell) (j : Nat) :
    p = rayPoint (cellSub p (scale j v)) v j := (cellAdd_sub_cancel _ _).symm

theorem clearSegment_sound {A ps v s t} (hs : Covers A ps) (hv : Diagonal v)
    (hc : clearSegment A ps v s t = true) : ∀ j, Avoids (shift A (scale j v)) s t := by
  intro j i hi
  simp only [clearSegment, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  unfold shift
  cases hit : A (cellSub (run s i).pos (scale j v))
  · rfl
  rcases hc _ (hs _ hit) with h | h
  · simp [hit] at h
  · have hn := h _ (foot_mem hi)
    rw [(onRay_iff hv.1).mpr ⟨j, ray_back _ _ _⟩] at hn
    contradiction

theorem clearFuture_sound {A ps v s d} (hs : Covers A ps) (hv : Diagonal v)
    (hd : Diagonal d) (hc : clearFuture A ps v s d = true) :
    ∀ j m i, i < 104 → shift A (scale j v) (rayPoint (run s i).pos d m) = false := by
  intro j m i hi
  simp only [clearFuture, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  unfold shift
  cases hit : A (cellSub (rayPoint (run s i).pos d m) (scale j v))
  · rfl
  rcases hc _ (hs _ hit) with h | h
  · simp [hit] at h
  · have hn := h _ (foot_mem hi)
    rw [meet_of_eq hv hd (ray_back (rayPoint (run s i).pos d m) v j).symm] at hn
    contradiction

theorem Diagonal.neg {d : Cell} (h : Diagonal d) : Diagonal (cellNeg d) := by
  simp only [Diagonal, cellNeg] at *
  omega

instance (d : Cell) : Decidable (Diagonal d) := by unfold Diagonal; infer_instance

/-- Executable one-block checker with an explicit finite board support. -/
def checkBlock (s : State) (ps : List Cell) (phase : Nat) (d : Cell) : Bool :=
  decide (Diagonal d) &&
  (List.range 104).all (fun i => read (run s i) == standard (phase + i)) &&
  decide ((run s 104).pos = cellAdd s.pos d) && decide ((run s 104).heading = s.heading) &&
  clearSegment (difference s 104 d) (diffSupport s ps d) (cellNeg d) s 104

theorem checkBlock_sound {s : State} {support phase d} (hs : Covers s.board support)
    (h : checkBlock s support phase d = true) : BlockCert s phase d := by
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd, word⟩, pos⟩, heading⟩, clear⟩ := h
  exact ⟨hd, word, ⟨pos, heading⟩, clearSegment_sound (hs.diff d) hd.neg clear⟩

end Langton
