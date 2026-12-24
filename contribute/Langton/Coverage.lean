import Langton.Physical

namespace Langton

/-! First reads for paths that repeat by translation in blocks of 104 moves. -/

/-- The point at depth `n` on the ray from `p` with step `d`. -/
abbrev rayPoint (p d : Cell) (n : Nat) : Cell := cellAdd p (scale n d)

@[simp] theorem rayPoint_zero (p d : Cell) : rayPoint p d 0 = p := by simp [rayPoint]

theorem rayPoint_add (p d : Cell) (n m : Nat) :
    rayPoint (rayPoint p d n) d m = rayPoint p d (n + m) := by
  simp [cellAdd, scale, Int.natCast_add, Int.add_mul, Int.add_assoc]

/-- `t` is the first time the path reaches `q`. -/
def FirstRead (path : Nat → Cell) (q : Cell) (t : Nat) : Prop :=
  path t = q ∧ ∀ i < t, path i ≠ q

private theorem first_read_of_read {path q bound} (read : ∃ i ≤ bound, path i = q) :
    ∃ i ≤ bound, FirstRead path q i := by
  induction bound with
  | zero =>
    obtain ⟨i, hi, eq⟩ := read
    exact ⟨i, hi, eq, fun j hj => (by omega : False).elim⟩
  | succ bound ih =>
    classical
    by_cases earlier : ∃ i ≤ bound, path i = q
    · obtain ⟨i, hi, first⟩ := ih earlier
      exact ⟨i, by omega, first⟩
    · obtain ⟨i, hi, eq⟩ := read
      exact ⟨i, hi, eq, fun j hj hq => earlier ⟨j, by omega, hq⟩⟩

/-- Finite-block geometry for the fresh rays of a repeating path. -/
structure ChannelCoverage (path : Nat → Cell) (cutoff : Nat)
    (d : Cell) (heads : List Cell) : Prop where
  translated : ∀ n i, i < 104 →
    path (cutoff + n * 104 + i) = rayPoint (path (cutoff + i)) d n
  fresh : ∀ h ∈ heads, ∀ n i, i < cutoff → path i ≠ rayPoint h d n
  phase : ∀ h ∈ heads, ∃ i < 104, path (cutoff + i) = h ∧
    ∀ j < i, path (cutoff + j) ≠ h
  independent : ∀ h ∈ heads, ∀ g ∈ heads, ∀ n m,
    rayPoint h d n = rayPoint g d m → h = g ∧ n = m
  gaps : ∀ i < 104, ∃ h ∈ heads, ∃ j,
    rayPoint (path (cutoff + i)) d j = h ∧
    ∀ k < j, ∃ r < cutoff, path r = rayPoint (path (cutoff + i)) d k

/-- Every first read at or after the cutoff lies on one of the fresh rays. -/
theorem ChannelCoverage.late_first_read {path cutoff d heads q t}
    (coverage : ChannelCoverage path cutoff d heads) (first : FirstRead path q t)
    (late : cutoff ≤ t) : ∃ h ∈ heads, ∃ n, q = rayPoint h d n := by
  let n := (t - cutoff) / 104
  let i := (t - cutoff) % 104
  have hi : i < 104 := by dsimp [i]; omega
  have ht : t = cutoff + n * 104 + i := by dsimp [n, i]; omega
  obtain ⟨h, hh, j, hj, gap⟩ := coverage.gaps i hi
  have hq : q = rayPoint (path (cutoff + i)) d n := by
    rw [← coverage.translated n i hi, ← ht, first.1]
  by_cases hnj : j ≤ n
  · refine ⟨h, hh, n - j, ?_⟩
    rw [hq, ← hj, rayPoint_add]
    congr 1
    omega
  · obtain ⟨r, hr, hread⟩ := gap n (by omega)
    exact (first.2 r (by omega) (hread.trans hq.symm)).elim

/-- Each ray point first appears in its own block at the head's phase. -/
theorem ChannelCoverage.ray_first_read {path cutoff d heads h n}
    (coverage : ChannelCoverage path cutoff d heads) (hh : h ∈ heads) :
    ∃ i < 104, FirstRead path (rayPoint h d n) (cutoff + n * 104 + i) := by
  obtain ⟨i, hi, hpos, hphase⟩ := coverage.phase h hh
  refine ⟨i, hi, ?_, ?_⟩
  · rw [coverage.translated n i hi, hpos]
  intro t ht heq
  by_cases hpre : t < cutoff
  · exact coverage.fresh h hh n t hpre heq
  let m := (t - cutoff) / 104
  let r := (t - cutoff) % 104
  have hr : r < 104 := by dsimp [r]; omega
  have htm : t = cutoff + m * 104 + r := by dsimp [m, r]; omega
  have hmn : m ≤ n := by omega
  have hread : rayPoint (path (cutoff + r)) d m = rayPoint h d n := by
    rw [← coverage.translated m r hr, ← htm, heq]
  obtain ⟨g, hg, j, hj, gap⟩ := coverage.gaps r hr
  by_cases hjm : j ≤ m
  · have heq' : rayPoint g d (m - j) = rayPoint h d n := by
      rw [← hj, rayPoint_add, show j + (m - j) = m by omega, hread]
    obtain ⟨hgh, hdepth⟩ := coverage.independent g hg h hh (m - j) n heq'
    have hj0 : j = 0 := by omega
    exact hphase r (by omega) (by simpa [hj0, hgh] using hj)
  · obtain ⟨u, hu, hread'⟩ := gap m (by omega)
    exact coverage.fresh h hh n u hu (hread'.trans hread)

/-- Every cell is either unread, read before the cutoff, or on a certified ray. -/
theorem ChannelCoverage.cases_cell {path cutoff d heads}
    (coverage : ChannelCoverage path cutoff d heads) (q : Cell) :
    (∀ i, path i ≠ q) ∨ (∃ i < cutoff, FirstRead path q i) ∨
    (∃ h ∈ heads, ∃ n, q = rayPoint h d n) := by
  classical
  by_cases existsRead : ∃ i, path i = q
  · obtain ⟨i, hi⟩ := existsRead
    obtain ⟨t, _, first⟩ := first_read_of_read ⟨i, Nat.le_refl i, hi⟩
    by_cases early : t < cutoff
    · exact Or.inr (Or.inl ⟨t, early, first⟩)
    · exact Or.inr (Or.inr (coverage.late_first_read first (by omega)))
  · exact Or.inl (fun i h => existsRead ⟨i, h⟩)

/-- Recover the only possible depth of a point on a ray with horizontal step ±2. -/
def candidateDepth (p d q : Cell) : Nat :=
  (if d.1 = 2 then (q.1 - p.1) / 2 else (p.1 - q.1) / 2).toNat

/-- Exact membership in a ray with horizontal step ±2. -/
def onRay (p d q : Cell) : Bool := decide (q = rayPoint p d (candidateDepth p d q))

private theorem candidateDepth_rayPoint {p d : Cell} (hd : d.1 = 2 ∨ d.1 = -2) (n : Nat) :
    candidateDepth p d (rayPoint p d n) = n := by
  rcases hd with hd | hd <;> simp [candidateDepth, cellAdd, scale, hd] <;> omega

theorem onRay_iff {p d q : Cell} (hd : d.1 = 2 ∨ d.1 = -2) :
    onRay p d q = true ↔ ∃ n, q = rayPoint p d n := by
  simp only [onRay, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨n, rfl⟩
    rw [candidateDepth_rayPoint hd]

/-- The diagonal and x parity determining a translation class for diagonal steps. -/
def channelKey (d p : Cell) : Int × Int :=
  (if d.1 = d.2 then p.1 - p.2 else p.1 + p.2, p.1 % 2)

theorem channelKey_rayPoint {p d : Cell} (hd₁ : d.1 = 2 ∨ d.1 = -2)
    (hd₂ : d.2 = 2 ∨ d.2 = -2) (n : Nat) :
    channelKey d (rayPoint p d n) = channelKey d p := by
  rcases hd₁ with hx | hx <;> rcases hd₂ with hy | hy <;> apply Prod.ext <;>
    simp [channelKey, cellAdd, scale, hx, hy] <;> omega

private theorem rayPoint_depth_inj {p d : Cell} (hd : d.1 = 2 ∨ d.1 = -2) {n m : Nat}
    (h : rayPoint p d n = rayPoint p d m) : n = m := by
  have hx := congrArg Prod.fst h
  rcases hd with hd | hd <;> simp [cellAdd, scale, hd] at hx <;> omega

/-- Check the finite first-read data against the prefix and first block of a path. -/
def checkChannels (path : Nat → Cell) (cutoff : Nat) (d : Cell) (heads initial : List Cell) :
    Bool :=
  let past := (List.range cutoff).map path
  let footprint := (List.range 104).map (fun i => path (cutoff + i))
  heads.all (fun h => decide (h ∈ footprint) &&
    (past ++ initial).all (fun q => !onRay h d q) &&
    heads.all (fun g => decide (channelKey d h = channelKey d g → h = g))) &&
  footprint.all (fun p => heads.any (fun h => onRay p d h &&
    (List.range (candidateDepth p d h)).all (fun k => decide (rayPoint p d k ∈ past))))

/-- A successful finite geometry check supplies the ray partition and initial whiteness. -/
theorem checkChannels_sound {path cutoff d heads initial}
    (hd₁ : d.1 = 2 ∨ d.1 = -2) (hd₂ : d.2 = 2 ∨ d.2 = -2)
    (translated : ∀ n i, i < 104 →
      path (cutoff + n * 104 + i) = rayPoint (path (cutoff + i)) d n)
    (hcheck : checkChannels path cutoff d heads initial = true) :
    ChannelCoverage path cutoff d heads ∧
      ∀ h ∈ heads, ∀ n, rayPoint h d n ∉ initial := by
  simp only [checkChannels, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.mem_append, List.mem_map, List.mem_range] at hcheck
  obtain ⟨headsCheck, gapsCheck⟩ := hcheck
  have clears : ∀ h ∈ heads, ∀ n q, (∃ i < cutoff, path i = q) ∨ q ∈ initial →
      q ≠ rayPoint h d n := by
    intro h hh n q hq eq
    have absent := (headsCheck h hh).1.2 q hq
    have present := (onRay_iff hd₁).2 ⟨n, eq⟩
    simp [present] at absent
  refine ⟨⟨translated, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h hh n i hi
    exact clears h hh n _ (Or.inl ⟨i, hi, rfl⟩)
  · intro h hh
    obtain ⟨i, hi, eq⟩ := (headsCheck h hh).1.1
    obtain ⟨j, hj, first⟩ := first_read_of_read (path := fun k => path (cutoff + k))
      ⟨i, Nat.le_refl i, eq⟩
    exact ⟨j, by omega, first⟩
  · intro h hh g hg n m eq
    have keyEq : channelKey d h = channelKey d g := by
      simpa [channelKey_rayPoint hd₁ hd₂] using congrArg (channelKey d) eq
    have headEq := (headsCheck h hh).2 g hg keyEq
    exact ⟨headEq, rayPoint_depth_inj hd₁ (headEq ▸ eq)⟩
  · intro i hi
    obtain ⟨h, hh, hit, gap⟩ := gapsCheck _ ⟨i, hi, rfl⟩
    refine ⟨h, hh, candidateDepth (path (cutoff + i)) d h, ?_, gap⟩
    exact (of_decide_eq_true hit).symm
  · intro h hh n hi
    exact clears h hh n _ (Or.inr hi) rfl

#print axioms ChannelCoverage.late_first_read
#print axioms ChannelCoverage.ray_first_read
#print axioms ChannelCoverage.cases_cell
#print axioms checkChannels_sound

end Langton
