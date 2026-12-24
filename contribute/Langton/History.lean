import Langton.Shared

namespace Langton.History

open Packed Shared

/-! Carry the set of earlier reads between consecutive coverage checks. -/

private def consume (initial : List Cell) (seen i k : Nat) (q : Cell)
    (solved : List (Nat × Cell)) : Option (List (Nat × Cell)) :=
  match solved with
  | [] => if seen.testBit i || initial.contains q then some [] else none
  | case' :: tail =>
    if case' == (k, q) then some tail
    else if seen.testBit i || initial.contains q then some solved else none

private def scanFrom (w : Nat) (initial : List Cell) :
    List Cell → Nat → Nat → List (Nat × Cell) → Option Nat
  | [], _, seen, solved => if solved.isEmpty then some seen else none
  | q :: reads, k, seen, solved => do
    let i ← index w q
    let rest ← consume initial seen i k q solved
    scanFrom w initial reads (k + 1) (seen ||| (1 <<< i)) rest

/-- Check every read against the earlier-read mask, initial seed or next branch. -/
def scan (w seen : Nat) (initial reads : List Cell) (solved : List (Nat × Cell)) : Option Nat :=
  scanFrom w initial reads 0 seen solved

private theorem index_unique {w p q i} (hp : index w p = some i) (hq : index w q = some i) :
    p = q := by
  simp [index] at hp hq
  obtain ⟨⟨px, pl, py, _⟩, pe⟩ := hp
  obtain ⟨⟨qx, ql, qy, _⟩, qe⟩ := hq
  have pl' := (Int.toNat_lt px).mpr pl
  have ql' := (Int.toNat_lt qx).mpr ql
  change (p.1 + (w / 2 : Nat)).toNat < w at pl'
  change (q.1 + (w / 2 : Nat)).toNat < w at ql'
  have same : (p.1 + (w / 2 : Nat)).toNat + w * (p.2 + (w / 2 : Nat)).toNat =
      (q.1 + (w / 2 : Nat)).toNat + w * (q.2 + (w / 2 : Nat)).toNat := pe.trans qe.symm
  have x := congrArg (· % w) same
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt pl', Nat.mod_eq_of_lt ql'] at x
  have yw : w * (p.2 + (w / 2 : Nat)).toNat = w * (q.2 + (w / 2 : Nat)).toNat := by omega
  have y := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt pl') yw
  change 0 ≤ p.1 + (w / 2 : Nat) at px
  change 0 ≤ q.1 + (w / 2 : Nat) at qx
  change 0 ≤ p.2 + (w / 2 : Nat) at py
  change 0 ≤ q.2 + (w / 2 : Nat) at qy
  exact Prod.ext (by omega) (by omega)

private theorem counted {w old i q p}
    (hq : index w q = some i) (hit : board w (old ||| (1 <<< i)) p = true) :
    board w old p = true ∨ p = q := by
  cases hp : index w p with
  | none => simp [board, hp] at hit
  | some j =>
    simp only [board, hp, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with before | now
    · exact Or.inl (by simpa [board, hp] using before)
    · have eq : j = i := by simpa [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm] using now
      exact Or.inr (index_unique (eq ▸ hp) hq)

private theorem consume_sound {initial seen i k q solved rest}
    (checked : consume initial seen i k q solved = some rest) :
    (seen.testBit i = true ∨ q ∈ initial ∨ (k, q) ∈ solved) ∧ rest ⊆ solved := by
  cases solved with
  | nil =>
    simp only [consume] at checked
    split at checked
    next allowed =>
      cases Option.some.inj checked
      exact ⟨by simpa [List.contains_iff_mem] using allowed, List.Subset.refl _⟩
    next => contradiction
  | cons here tail =>
    simp only [consume] at checked
    split at checked
    next same =>
      cases Option.some.inj checked
      have head : here = (k, q) := beq_iff_eq.mp same
      exact ⟨Or.inr (Or.inr (List.mem_cons.mpr (Or.inl head.symm))), List.subset_cons_self _ _⟩
    next =>
      split at checked
      next allowed =>
        cases Option.some.inj checked
        have why : seen.testBit i = true ∨ q ∈ initial := by
          simpa [List.contains_iff_mem] using allowed
        exact ⟨why.elim Or.inl (fun black => Or.inr (Or.inl black)), List.Subset.refl _⟩
      next => contradiction

private theorem scan_sound {w initial reads k old solved new}
    (checked : scanFrom w initial reads k old solved = some new) :
    (∀ q, board w new q = true → board w old q = true ∨ q ∈ reads) ∧
    ∀ i q, reads[i]? = some q →
      q ∈ initial ∨ board w old q = true ∨ q ∈ reads.take i ∨ (k + i, q) ∈ solved := by
  induction reads generalizing k old solved with
  | nil =>
    simp only [scanFrom] at checked
    split at checked
    next =>
      cases Option.some.inj checked
      exact ⟨fun _ hp => Or.inl hp, fun i q h => by simp at h⟩
    next => contradiction
  | cons p reads ih =>
    obtain ⟨j, hp, afterIndex⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rest, used, tail⟩ := Option.bind_eq_some_iff.mp afterIndex
    obtain ⟨headEvidence, kept⟩ := consume_sound used
    obtain ⟨visited, covered⟩ := ih tail
    constructor
    · intro q hit
      rcases visited q hit with oldHit | inTail
      · rcases counted hp oldHit with before | same
        · exact Or.inl before
        · exact Or.inr (List.mem_cons.mpr (Or.inl same))
      · exact Or.inr (List.mem_cons.mpr (Or.inr inTail))
    · intro i q get
      cases i with
      | zero =>
        have same : p = q := by simpa using get
        subst q
        rcases headEvidence with before | black | solvedHere
        · exact Or.inr (Or.inl (by simpa [board, hp] using before))
        · exact Or.inl black
        · exact Or.inr (Or.inr (Or.inr (by simpa using solvedHere)))
      | succ i =>
        rcases covered i q get with black | oldHit | previous | branch
        · exact Or.inl black
        · rcases counted hp oldHit with before | same
          · exact Or.inr (Or.inl before)
          · exact Or.inr (Or.inr (Or.inl (by simp [same])))
        · exact Or.inr (Or.inr (Or.inl (by simp [previous])))
        · refine Or.inr (Or.inr (Or.inr (kept ?_)))
          rwa [show k + (i + 1) = k + 1 + i by omega]

/-- Each set bit marks a cell read before `lo` in the physical base run. -/
def Seen (initial : List Cell) (w lo seen : Nat) : Prop :=
  ∀ q, board w seen q = true → ∃ j < lo, (run (init (ofCells initial)) j).pos = q

/-- At time zero the empty mask records no prior reads. -/
theorem empty (initial : List Cell) (w : Nat) : Seen initial w 0 0 := by
  intro q h
  cases hp : index w q <;> simp [board, hp] at h

private theorem physical_read {initial width lo start checkpoint reads i q}
    (started : Walk.start width initial = some start)
    (reached : start.run lo = some checkpoint)
    (complete : (checkpoint.run reads.length).isSome = true)
    (traceEq : trace checkpoint reads.length = reads)
    (read : reads[i]? = some q) : (run (init (ofCells initial)) (lo + i)).pos = q := by
  have model : foot checkpoint.state reads.length = reads :=
    (trace_eq checkpoint reads.length complete).symm.trans traceEq
  have hi := (List.getElem?_eq_some_iff.mp read).1
  rw [← model, foot, List.getElem?_map, List.getElem?_range hi] at read
  rw [run_add, ← Walk.start_sound started, ← Walk.run_sound reached]
  exact Option.some.inj read

/-- A checked segment extends the earlier-read mask independently of its branch proofs. -/
theorem advance {initial : List Cell} {width lo old new : Nat} {start checkpoint : Walk}
    {reads : List Cell} {solved : List (Nat × Cell)}
    (started : Walk.start width initial = some start)
    (reached : start.run lo = some checkpoint)
    (complete : (checkpoint.run reads.length).isSome = true)
    (traceEq : trace checkpoint reads.length = reads)
    (previous : Seen initial width lo old)
    (checked : scan width old initial reads solved = some new) :
    Seen initial width (lo + reads.length) new := by
  intro q h
  rcases (scan_sound checked).1 q h with before | inside
  · obtain ⟨j, hj, hit⟩ := previous q before
    exact ⟨j, by omega, hit⟩
  · obtain ⟨i, hi, get⟩ := List.mem_iff_getElem.mp inside
    exact ⟨lo + i, by omega, physical_read started reached complete traceEq
      (List.getElem?_eq_some_iff.mpr ⟨hi, get⟩)⟩

/-- A checked segment covers every first read of an initially white cell in it. -/
theorem extend {initial : List Cell} {width lo old new : Nat} {start checkpoint : Walk}
    {reads : List Cell} {solved : List (Nat × Cell)}
    (started : Walk.start width initial = some start)
    (reached : start.run lo = some checkpoint)
    (complete : (checkpoint.run reads.length).isSome = true)
    (traceEq : trace checkpoint reads.length = reads)
    (previous : Seen initial width lo old)
    (checked : scan width old initial reads solved = some new)
    (branches : ∀ k q, (k, q) ∈ solved → Shared.Branch (run checkpoint.state k) q) :
    Seen initial width (lo + reads.length) new ∧
    ∀ q i, lo ≤ i → i < lo + reads.length → q ∉ initial →
      FirstRead (fun j => (run (init (ofCells initial)) j).pos) q i →
      Shared.Branch (run (init (ofCells initial)) i) q := by
  refine ⟨advance started reached complete traceEq previous checked, ?_⟩
  intro q i lower upper fresh first
  let k := i - lo
  have splitTime : lo + k = i := by dsimp [k]; omega
  have hk : k < reads.length := by omega
  let p := reads[k]
  have get : reads[k]? = some p := List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩
  have stateAt {j p} (read : reads[j]? = some p) :=
    physical_read started reached complete traceEq read
  have eq : p = q := by rw [← stateAt get, splitTime]; exact first.1
  have readQ : reads[k]? = some q := eq ▸ get
  rcases (scan_sound checked).2 k q readQ with black | before | earlier | branch
  · exact (fresh black).elim
  · obtain ⟨j, hj, hit⟩ := previous q before
    exact (first.2 j (by omega) hit).elim
  · obtain ⟨j, hj, hit⟩ := List.mem_take_iff_getElem.mp earlier
    exact (first.2 (lo + j) (by omega) (stateAt
      (List.getElem?_eq_some_iff.mpr ⟨_, hit⟩))).elim
  · rw [← splitTime, run_add, ← Walk.start_sound started, ← Walk.run_sound reached]
    exact branches k q (by simpa using branch)

/-- There are no branch obligations for an empty list. -/
theorem branchesNil (s : State) : ∀ i p, (i, p) ∈ ([] : List (Nat × Cell)) →
    Shared.Branch (run s i) p := by
  intro i p impossible
  simp at impossible

/-- A head certificate and the tail certificates cover the whole list. -/
theorem branchesCons {s : State} {k : Nat} {q : Cell} {xs : List (Nat × Cell)}
    (head : Shared.Branch (run s k) q)
    (tail : ∀ i p, (i, p) ∈ xs → Shared.Branch (run s i) p) :
    ∀ i p, (i, p) ∈ ((k, q) :: xs) → Shared.Branch (run s i) p := by
  intro i p h
  rcases List.mem_cons.mp h with eq | next
  · rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
    exact head
  · exact tail i p next

#print axioms empty
#print axioms advance
#print axioms extend
#print axioms branchesNil
#print axioms branchesCons

end Langton.History
