module

public import KM.CoherentFactorLawArray
public import KM.SpectralBounds

/-! The exact weak parameter range (91) in terms of the two suprema of
active total rates. On compact spectral support this is equivalent to
the sitewise condition in the coherent-law construction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace KM.CoherentFactorLaw

/-- The active supremum in (91), with both rates on the live origin
counted in the dual diagonal. -/
def exitBound (R : Rates) (dual : Bool) : ℝ :=
  sSup (Set.range (exitRate R dual))

theorem exitRate_pos {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (i : ℕ) : 0 < exitRate R dual i :=
  add_pos_of_pos_of_nonneg (SpectralLinearFactor.active_birth_pos hR dual i)
    (SpectralLinearFactor.active_death_nonneg hR hL dual i)

theorem bddAbove_exitRate {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support) (dual : Bool) :
    BddAbove (Set.range (exitRate R dual)) := by
  obtain ⟨M,hM⟩ := hc.bddAbove
  cases dual
  · refine ⟨M,?_⟩
    rintro _ ⟨i,rfl⟩
    exact rate_sum_le_of_support_le hR hL hw (fun z hz => hM hz) i
  · refine ⟨2*M,?_⟩
    rintro _ ⟨i,rfl⟩
    exact dual_rate_sum_le_of_support_le hR hL hw (fun z hz => hM hz) i

theorem exitRate_le_exitBound {R : Rates} (dual : Bool)
    (hb : BddAbove (Set.range (exitRate R dual))) (i : ℕ) :
    exitRate R dual i ≤ exitBound R dual :=
  le_csSup hb (Set.mem_range_self i)

theorem exitBound_pos {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (hb : BddAbove (Set.range (exitRate R dual))) :
    0 < exitBound R dual :=
  (exitRate_pos hR hL dual 0).trans_le (exitRate_le_exitBound dual hb 0)

/-- For nonnegative factors and a bounded exit array, the sitewise
inequality and the weak source upper bound are equivalent. -/
theorem factor_dominance_iff_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool)
    (hb : BddAbove (Set.range (exitRate R dual))) {a : ℝ} (ha : 0 ≤ a) :
    (∀ i : ℕ, 2*a*exitRate R dual i ≤ 1) ↔ a ≤ 1/(2*exitBound R dual) := by
  have hC : 0 < exitBound R dual := exitBound_pos hR hL dual hb
  have h2C : 0 < 2 * exitBound R dual := by positivity
  rcases ha.eq_or_lt with rfl | ha'
  · constructor
    · intro _
      exact div_nonneg zero_le_one h2C.le
    · intro _ i
      simp
  · constructor
    · intro h
      have h2a : 0 < 2*a := by positivity
      have hsup : exitBound R dual ≤ 1/(2*a) := by
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨i,rfl⟩
        exact (le_div_iff₀ h2a).mpr (by linarith only [h i])
      exact (le_div_iff₀ h2C).mpr (by
        linarith only [(le_div_iff₀ h2a).mp hsup])
    · intro h i
      have hi := mul_le_mul_of_nonneg_left (exitRate_le_exitBound dual hb i)
        (show 0 ≤ 2*a by positivity)
      apply hi.trans
      linarith only [(le_div_iff₀ h2C).mp h]

/-- The literal weak upper restriction on the decreasing factor array
of equation (91). -/
def SourceRange (R : Rates) {m : ℕ} (α : Fin m → ℝ) : Prop :=
  Antitone α ∧ ∀ j, 0 ≤ α j ∧
    α j ≤ (1/2 : ℝ) * min (exitBound R false)⁻¹ (exitBound R true)⁻¹

private theorem half_mul_inv (c : ℝ) : (1/2 : ℝ) * c⁻¹ = 1/(2*c) := by
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- Under the original compact spectral hypothesis, (91) gives exactly the
pointwise weak bounds for the two active arrays. -/
theorem sourceRange_iff_sitewise {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) {m : ℕ} (α : Fin m → ℝ) :
    SourceRange R α ↔ Antitone α ∧ ∀ j, 0 ≤ α j ∧
      ∀ dual : Bool, ∀ i : ℕ, 2*α j*exitRate R dual i ≤ 1 := by
  have hEquiv (j : Fin m) (hα : 0 ≤ α j) :
      (∀ dual : Bool, ∀ i : ℕ, 2*α j*exitRate R dual i ≤ 1) ↔
        α j ≤ (1/2 : ℝ) * min (exitBound R false)⁻¹ (exitBound R true)⁻¹ := by
    have hsplit : (1/2 : ℝ) * min (exitBound R false)⁻¹ (exitBound R true)⁻¹ =
        min (1/(2*exitBound R false)) (1/(2*exitBound R true)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ)), half_mul_inv, half_mul_inv]
    rw [hsplit, le_min_iff]
    constructor
    · intro h
      exact ⟨(factor_dominance_iff_bound hR hL false (bddAbove_exitRate hR hL hw hc false) hα).mp
          (h false),
        (factor_dominance_iff_bound hR hL true (bddAbove_exitRate hR hL hw hc true) hα).mp
          (h true)⟩
    · rintro ⟨h0,h1⟩ dual
      apply (factor_dominance_iff_bound hR hL dual (bddAbove_exitRate hR hL hw hc dual) hα).mpr
      cases dual
      · exact h0
      · exact h1
  constructor
  · rintro ⟨hsort,h⟩
    exact ⟨hsort,fun j => ⟨(h j).1,(hEquiv j (h j).1).mpr (h j).2⟩⟩
  · rintro ⟨hsort,h⟩
    exact ⟨hsort,fun j => ⟨(h j).1,(hEquiv j (h j).1).mp (h j).2⟩⟩

/-- The literal source data yield the parameters of the constructed
probability law, with no strict separation at the endpoint required. -/
def ofSourceRange {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {m : ℕ} (α : Fin m → ℝ) (hα : SourceRange R α) :
    Parameters R where
  time := t
  time_nonneg := ht
  factors := List.ofFn α
  factor_nonneg := by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact (hα.2 j).1
  factor_dominates := by
    intro a ha dual i
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact ((sourceRange_iff_sitewise hR hL hw hc α).mp hα).2 j |>.2 dual i

theorem multiplier_ofSourceRange {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {m : ℕ} (α : Fin m → ℝ) (hα : SourceRange R α) (x : ℝ) :
    multiplier (ofSourceRange hR hL hw hc t ht α hα) x =
      (∏ j : Fin m, (1-α j*x)) * Real.exp (-t*x) := by
  rw [multiplier_apply]
  change Real.exp (-t*x) * ((List.ofFn α).map fun a => 1-a*x).prod = _
  rw [List.map_ofFn, List.prod_ofFn, mul_comm]
  rfl

/-- Existence and uniqueness at every weak parameter in (91), with the
actual top masses and normalized-link cylinders in the specification. -/
theorem source_law_existsUnique {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (t : ℝ) (ht : 0 ≤ t) {m : ℕ}
    (α : Fin m → ℝ) (hα : SourceRange R α) :
    ∃! ν : Measure InfiniteState,
      LawSpec hL (w := w) (ofSourceRange hA.1 hL hw hc t ht α hα) ν :=
  law_existsUnique hL hA hw (ofSourceRange hA.1 hL hw hc t ht α hα)

#print axioms bddAbove_exitRate
#print axioms factor_dominance_iff_bound
#print axioms sourceRange_iff_sitewise
#print axioms multiplier_ofSourceRange
#print axioms source_law_existsUnique
end KM.CoherentFactorLaw
