module

public import KM.ScalingOccupationCompact

/-! The adjacent-row interlacing inequalities at the wall are closed
conditions on the occupation product. The prefix formulation allows a
limiting row to be finite or infinite and retains the strict inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KM.ScalingLimit

/-- Number of occupied sites in `[0,b)` on the selected level. -/
def occupationCount (ω : Configuration) (l : Level) (b : ℕ) : ℕ :=
  ((Finset.range b).filter fun x => ω (l, x) = true).card

/-- At most one particle of the first row can precede a matching particle of
the second. The use of `b` versus `b+1` in the second inequality encodes
`second_i < first_(i+1)`, including coincident sites on adjacent levels. -/
def interlacesAt (ω : Configuration) (first second : Level) (b : ℕ) : Prop :=
  occupationCount ω second (b + 1) ≤ occupationCount ω first (b + 1) ∧
  occupationCount ω first (b + 1) ≤ occupationCount ω second b + 1

/-- Both types of adjacent rows, with the weak inequality in the source
orientation and the strict inequality toward the next particle. -/
def InterlacingConfiguration (ω : Configuration) : Prop :=
  ∀ n b, interlacesAt ω (.original n) (.dual n) b ∧
    interlacesAt ω (.original (n+1)) (.dual n) b

private def indicesBelow (a : ℕ → ℕ) (n b : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => a i < b

private theorem mem_indicesBelow {a : ℕ → ℕ} {n b i : ℕ} :
    i ∈ indicesBelow a n b ↔ i < n ∧ a i < b := by
  simp [indicesBelow]

private theorem occupationCount_eq_indicesBelow (a : InfiniteState) (ha : InfiniteAdmissible a)
    (k : ℕ) (l : Level) (b : ℕ) :
    occupationCount (occupationMap k a) l b =
      (indicesBelow (a (shiftLevel k l).height) (shiftLevel k l).second b).card := by
  let L := shiftLevel k l
  let d := L.height + L.second + 1
  have hrow : rowSize L.height = L.second := by
    cases L <;> dsimp [Level.height, Level.second, rowSize] <;> omega
  have hstrict (i j : ℕ) (hij : i < j) (hj : j < L.second) :
      a L.height i < a L.height j := by
    have H := (ha d).2.1 ⟨L.height, by dsimp [d]; omega⟩ i j hij (by simpa [hrow] using hj)
    have hld : L.height < d := by dsimp [d]; omega
    have hid : i < d := by dsimp [d]; omega
    have hjd : j < d := by dsimp [d]; omega
    simpa only [entry, restrictArray, dite_eq_left hld, dite_eq_left hid, dite_eq_left hjd] using H
  have himage : ((Finset.range b).filter fun x => occupationMap k a (l, x) = true) =
      (indicesBelow (a L.height) L.second b).image (a L.height) := by
    apply Finset.ext
    intro x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    have ho : occupationMap k a (l, x) = true ↔ Occupied a (shiftPoint k (l, x)) := by
      simp [occupationMap]
    rw [ho]
    simp only [Occupied, shiftPoint, mem_indicesBelow, L]
    constructor
    · rintro ⟨hx, i, hi, rfl⟩
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hx⟩, rfl⟩
      exact ⟨hx, i, hi, rfl⟩
  rw [occupationCount, himage, Finset.card_image_of_injOn]
  intro i hi j hj hij
  have hi' := (mem_indicesBelow.1 (Finset.mem_coe.1 hi)).1
  have hj' := (mem_indicesBelow.1 (Finset.mem_coe.1 hj)).1
  rcases lt_trichotomy i j with h | h | h
  · exact ((hstrict i j h hj').ne hij).elim
  · exact h
  · exact ((hstrict j i h hi').ne hij.symm).elim

private theorem indicesBelow_interlace (x y : ℕ → ℕ) (m n b : ℕ)
    (hnm : n ≤ m) (hmn : m ≤ n + 1)
    (hweak : ∀ i < n, x i ≤ y i)
    (hstrict : ∀ i, i + 1 < m → y i < x (i + 1)) :
    (indicesBelow y n (b + 1)).card ≤ (indicesBelow x m (b + 1)).card ∧
    (indicesBelow x m (b + 1)).card ≤ (indicesBelow y n b).card + 1 := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    rcases mem_indicesBelow.1 hi with ⟨hn, hy⟩
    exact mem_indicesBelow.2 ⟨hn.trans_le hnm, (hweak i hn).trans_lt hy⟩
  · let A := indicesBelow x m (b + 1)
    have hle : (A.erase 0).card ≤ (indicesBelow y n b).card := by
      apply Finset.card_le_card_of_injOn (fun i => i - 1)
      · intro i hi
        change i - 1 ∈ (indicesBelow y n b : Set ℕ)
        have hi' := Finset.mem_erase.1 (Finset.mem_coe.1 hi)
        obtain ⟨hm, hx⟩ := mem_indicesBelow.1 hi'.2
        have hpos : 0 < i := Nat.pos_of_ne_zero hi'.1
        have he : i - 1 + 1 = i := by omega
        exact Finset.mem_coe.2 (mem_indicesBelow.2 ⟨by omega, by
          have hy := hstrict (i-1) (by omega)
          rw [he] at hy
          omega⟩)
      · intro i hi j hj he
        change i - 1 = j - 1 at he
        have hi' := (Finset.mem_erase.1 (Finset.mem_coe.1 hi)).1
        have hj' := (Finset.mem_erase.1 (Finset.mem_coe.1 hj)).1
        omega
    change A.card ≤ _
    by_cases h0 : 0 ∈ A
    · rw [← Finset.card_erase_add_one h0]
      exact Nat.add_le_add_right hle 1
    · rw [Finset.erase_eq_of_notMem h0] at hle
      exact hle.trans (Nat.le_succ _)

private theorem adjacent_of_infinite (a : InfiniteState) (ha : InfiniteAdmissible a)
    (l : ℕ) (hl : 0 < l) : Adjacent l (a (l - 1)) (a l) := by
  let d := l + rowSize l + rowSize (l - 1) + 2
  have hld : l < d := by dsimp [d]; omega
  have hpd : l - 1 < d := by omega
  have H := (ha d).2.2 l hl hld
  have hu (i : ℕ) (hi : i < rowSize l + rowSize (l-1) + 1) :
      entry (restrictArray d a) l i = a l i := by
    rw [entry, dite_eq_left hld, dite_eq_left (show i < d by dsimp [d]; omega)]
    rfl
  have hp (i : ℕ) (hi : i < rowSize l + rowSize (l-1) + 1) :
      entry (restrictArray d a) (l-1) i = a (l-1) i := by
    rw [entry, dite_eq_left hpd, dite_eq_left (show i < d by dsimp [d]; omega)]
    rfl
  by_cases ho : l % 2 = 1
  · rw [Adjacent, ite_eq_left ho] at H ⊢
    intro i hi
    obtain ⟨h, h'⟩ := H i hi
    refine ⟨?_, fun hj => ?_⟩
    · simpa only [hu i (by omega), hp i (by omega)] using h
    · simpa only [hu i (by omega), hp (i+1) (by omega)] using h' hj
  · rw [Adjacent, ite_eq_right ho] at H ⊢
    intro i hi
    obtain ⟨h, h'⟩ := H i hi
    exact ⟨by simpa only [hu i (by omega), hp i (by omega)] using h,
      by simpa only [hu (i+1) (by omega), hp i (by omega)] using h'⟩

/-- Every displaced finite-time configuration from an interlacing array
satisfies the local wall inequalities in both level orientations. -/
theorem interlacingConfiguration_occupationMap (a : InfiniteState)
    (ha : InfiniteAdmissible a) (k : ℕ) : InterlacingConfiguration (occupationMap k a) := by
  intro n b
  constructor
  · have H := adjacent_of_infinite a ha (2 * (k+n) + 1) (by omega)
    have hodd : (2 * (k+n) + 1) % 2 = 1 := by omega
    rw [Adjacent, ite_eq_left hodd, show 2*(k+n)+1-1 = 2*(k+n) by omega] at H
    have hsize : rowSize (2*(k+n)+1) = k+n+1 := by unfold rowSize; omega
    rw [hsize] at H
    unfold interlacesAt
    simp only [occupationCount_eq_indicesBelow a ha, shiftLevel, Level.height, Level.second]
    apply indicesBelow_interlace _ _ _ _ _ le_rfl (Nat.le_succ _)
    · exact fun i hi => (H i hi).1
    · intro i hi
      exact (H i (by omega)).2 hi
  · have H := adjacent_of_infinite a ha (2 * (k+n+1)) (by omega)
    have heven : ¬ (2 * (k+n+1)) % 2 = 1 := by omega
    rw [Adjacent, ite_eq_right heven, show 2*(k+n+1)-1 = 2*(k+n)+1 by omega] at H
    have hsize : rowSize (2*(k+n)+1) = k+n+1 := by unfold rowSize; omega
    rw [hsize] at H
    unfold interlacesAt
    simp only [occupationCount_eq_indicesBelow a ha, shiftLevel, Level.height, Level.second]
    rw [← Nat.add_assoc k n 1]
    apply indicesBelow_interlace _ _ _ _ _ (Nat.le_succ _) le_rfl
    · exact fun i hi => (H i hi).1
    · intro i hi
      exact (H i (by omega)).2

/-- Each prefix count depends continuously on finitely many occupations. -/
theorem occupationCount_continuous (l : Level) (b : ℕ) :
    Continuous (fun ω : Configuration => occupationCount ω l b) := by
  have he (ω : Configuration) : occupationCount ω l b =
      ∑ x ∈ Finset.range b, if ω (l,x) = true then 1 else 0 := by
    simp only [occupationCount, Finset.card_filter]
  simp_rw [he]
  apply continuous_finsetSum
  intro i _
  exact (continuous_of_discreteTopology : Continuous (fun q : Bool => if q = true then (1 : ℕ) else 0)).comp
    (continuous_apply (l, i))

/-- The local interlacing tests are clopen in the occupation product. -/
theorem interlacesAt_isClopen (first second : Level) (b : ℕ) :
    IsClopen {ω : Configuration | interlacesAt ω first second b} := by
  let f (ω : Configuration) :=
    (occupationCount ω first (b+1), occupationCount ω second (b+1), occupationCount ω second b)
  let S : Set (ℕ × ℕ × ℕ) := {p | p.2.1 ≤ p.1 ∧ p.1 ≤ p.2.2 + 1}
  change IsClopen (f ⁻¹' S)
  exact (isClopen_discrete S).preimage ((occupationCount_continuous first _).prodMk
    ((occupationCount_continuous second _).prodMk (occupationCount_continuous second _)))

private theorem scaledOccupationLaw_fail_eq_zero (E : BoundedPaths.Environment)
    (τ η : ℝ) (N n b : ℕ) (first : Level)
    (hfirst : first = .original n ∨ first = .original (n+1)) :
    (scaledOccupationLaw E τ η N : Measure Configuration)
      {ω | ¬ interlacesAt ω first (.dual n) b} = 0 := by
  have hB : MeasurableSet {ω : Configuration | ¬ interlacesAt ω first (.dual n) b} :=
    (interlacesAt_isClopen _ _ _).compl.isOpen.measurableSet
  rw [scaledOccupationLaw, ProbabilityMeasure.coe_mk,
    Measure.map_apply (occupationMap_measurable _) hB]
  apply measure_mono_null _ (InfiniteAlternating.fixedTimeLaw_admissible E ((N:ℝ)*τ))
  intro a ha hgood
  have h := interlacingConfiguration_occupationMap a hgood (displacement η N) n b
  rcases hfirst with rfl | rfl
  · exact ha h.1
  · exact ha h.2

private theorem ae_interlacesAt_limitingOccupationLaw (E : BoundedPaths.Environment)
    {r τ η : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    (hτ : 0 < τ) (hη : 0 < η) (n b : ℕ) (first : Level)
    (hfirst : first = .original n ∨ first = .original (n+1)) :
    ∀ᵐ ω ∂(limitingOccupationLaw E τ η : Measure Configuration),
      interlacesAt ω first (.dual n) b := by
  let A : Set Configuration := {ω | ¬ interlacesAt ω first (.dual n) b}
  have hA : IsClopen A := (interlacesAt_isClopen _ _ _).compl
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (scaledOccupationLaw_tendsto E hr hτ hη) (E := A) (by rw [hA.frontier_eq]; simp)
  have h0 (N : ℕ) : (scaledOccupationLaw E τ η N : Measure Configuration) A = 0 :=
    scaledOccupationLaw_fail_eq_zero E τ η N n b first hfirst
  rw [show (fun i => (scaledOccupationLaw E τ η i : Measure Configuration) A) = fun _ => 0
    from funext h0] at ht
  exact ae_iff.mpr (tendsto_nhds_unique ht tendsto_const_nhds)

/-- The limiting determinantal probability is supported on interlacing
configurations on all adjacent levels at once. -/
theorem ae_interlacingConfiguration_limitingOccupationLaw (E : BoundedPaths.Environment)
    {r τ η : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    (hτ : 0 < τ) (hη : 0 < η) :
    ∀ᵐ ω ∂(limitingOccupationLaw E τ η : Measure Configuration), InterlacingConfiguration ω := by
  exact ae_all_iff.2 fun n => ae_all_iff.2 fun b =>
    (ae_interlacesAt_limitingOccupationLaw E hr hτ hη n b _ (Or.inl rfl)).and
      (ae_interlacesAt_limitingOccupationLaw E hr hτ hη n b _ (Or.inr rfl))

theorem ae_interlacingConfiguration_compactOccupationLaw {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    ∀ᵐ ω ∂(compactOccupationLaw hR hL hw hc τ η : Measure Configuration),
      InterlacingConfiguration ω := by
  let E := CompactPaths.environment hR hL hw hc
  exact ae_interlacingConfiguration_limitingOccupationLaw E (bounded_goodRadius E) hτ hη

end KM.ScalingLimit
