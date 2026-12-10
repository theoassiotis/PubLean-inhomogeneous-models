module

public import InhomogeneousModels.ScalarDiscrete
public import InhomogeneousModels.RowDeterminant
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

   
                                                                         
                                                                             
                                                   
                                                                           
                                                                           
                                                           
  
@[expose] public section

open Set MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels
namespace KilledDiscrete

abbrev Config (n : ℕ) := Fin n → ℕ

/-- All-pairs form of the old-to-new same-size geometric interlacing rule. -/
def GeometricInterlaces {n : ℕ} (x y : Config n) : Prop :=
  (∀ i, x i ≤ y i) ∧ ∀ i j, i < j → y i < x j

/-- The geometric paths use closed spatial jump intervals, so sharing a
horizontal endpoint is a collision. -/
def StaircaseSurvives {n : ℕ} (x y : Config n) : Prop :=
  (∀ i, x i ≤ y i) ∧ ∀ i j, i < j →
    Disjoint (Set.Icc (x i) (y i)) (Set.Icc (x j) (y j))

theorem staircase_survives_iff_interlaces {n : ℕ} (x y : Config n) (hx : StrictMono x) :
    StaircaseSurvives x y ↔ GeometricInterlaces x y := by
  constructor
  · rintro ⟨hdiag, hdisj⟩
    refine ⟨hdiag, ?_⟩
    intro i j hij
    by_contra h
    have hmem : x j ∈ Set.Icc (x i) (y i) := ⟨(hx hij).le, le_of_not_gt h⟩
    have hmem' : x j ∈ Set.Icc (x j) (y j) := ⟨le_rfl, hdiag j⟩
    exact Set.disjoint_left.mp (hdisj i j hij) hmem hmem'
  · intro h
    refine ⟨h.1, ?_⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact (not_le_of_gt (h.2 i j hij)) (hzj.1.trans hzi.2)

theorem sameSizeInterlaces_iff {n : ℕ} (x y : Config (n + 1)) :
    SameSizeInterlaces x y ↔ GeometricInterlaces x y := by
  constructor
  · rintro ⟨hwithin, hbetween⟩
    have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr
      (fun i => lt_of_le_of_lt (hwithin i.castSucc) (hbetween i))
    refine ⟨hwithin, ?_⟩
    intro i j hij
    let k : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hkj : k.succ ≤ j := by change i.val + 1 ≤ j.val; exact hij
    exact lt_of_lt_of_le (hbetween k) (hx.monotone hkj)
  · rintro ⟨hwithin, hbetween⟩
    exact ⟨hwithin, fun i => hbetween _ _ (Nat.lt_succ_self i.val)⟩

theorem staircase_survives_iff_sameSizeInterlaces {n : ℕ} (x y : Config (n + 1))
    (hx : StrictMono x) : StaircaseSurvives x y ↔ SameSizeInterlaces x y :=
  (staircase_survives_iff_interlaces x y hx).trans (sameSizeInterlaces_iff x y).symm

/-- If nonzero entries in increasing columns must have increasing row indices,
only the identity permutation can contribute to the determinant. -/
theorem det_eq_prod_of_ordered_support {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hsupport : ∀ i j k l, j < l → A i j ≠ 0 → A k l ≠ 0 → i < k) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hp : (∏ i, A (σ i) i) = 0 := by
      by_contra hp
      have hnz : ∀ i, A (σ i) i ≠ 0 :=
        fun i => (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
      have hm : StrictMono σ := fun i j hij => hsupport _ _ _ _ hij (hnz i) (hnz j)
      exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
    rw [hp, mul_zero]
  · simp

/-- The unweighted upward-path incidence matrix. -/
noncomputable def indicatorMatrix {N : ℕ} (x y : Config N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if x i ≤ y j then 1 else 0

/-- Successive column differences of the incidence matrix. -/
noncomputable def intervalMatrix {n : ℕ} (x y : Config (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (if x i ≤ y 0 then 1 else 0)
    (fun k => if y k.castSucc < x i ∧ x i ≤ y k.succ then 1 else 0) j

theorem intervalMatrix_values {n : ℕ} (x y : Config (n + 1)) (i j : Fin (n + 1)) :
    intervalMatrix x y i j = 0 ∨ intervalMatrix x y i j = 1 := by
  refine Fin.cases ?_ (fun k => ?_) j <;> simp only [intervalMatrix, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ] <;> split_ifs <;> simp

theorem intervalMatrix_support {n : ℕ} (x y : Config (n + 1)) (hy : StrictMono y)
    (i j : Fin (n + 1)) :
    intervalMatrix x y i j ≠ 0 ↔ x i ≤ y j ∧ ∀ k, k < j → y k < x i := by
  refine Fin.cases ?_ (fun j => ?_) j
  · by_cases h : x i ≤ y 0 <;> simp [intervalMatrix, h]
  · simp only [intervalMatrix, Matrix.of_apply, Fin.cases_succ]
    constructor
    · intro h
      have hp : y j.castSucc < x i ∧ x i ≤ y j.succ := by
        by_contra hn
        simp [hn] at h
      refine ⟨hp.2, ?_⟩
      intro k hk
      have hkj : k ≤ j.castSucc := by change k.val ≤ j.val; exact Nat.le_of_lt_succ hk
      exact (hy.monotone hkj).trans_lt hp.1
    · intro h
      have hp : y j.castSucc < x i ∧ x i ≤ y j.succ :=
        ⟨h.2 j.castSucc Fin.castSucc_lt_succ, h.1⟩
      simp [hp]

theorem det_indicator_eq_det_interval {n : ℕ} (x y : Config (n + 1))
    (hy : StrictMono y) : (indicatorMatrix x y).det = (intervalMatrix x y).det := by
  apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (1 : ℝ))
  · intro i
    rfl
  · intro i j
    have hj : y j.castSucc < y j.succ := hy Fin.castSucc_lt_succ
    simp only [indicatorMatrix, intervalMatrix, Matrix.of_apply, Fin.cases_succ, one_mul]
    by_cases hprev : x i ≤ y j.castSucc
    · have hnext : x i ≤ y j.succ := hprev.trans hj.le
      have hnot : ¬ y j.castSucc < x i := not_lt.mpr hprev
      simp [hprev, hnext, hnot]
    · have hlt : y j.castSucc < x i := lt_of_not_ge hprev
      by_cases hnext : x i ≤ y j.succ <;> simp [hprev, hnext, hlt]

/-- The incidence determinant detects precisely the staircase interlacing rule. -/
theorem det_indicator {N : ℕ} (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    (indicatorMatrix x y).det = if GeometricInterlaces x y then 1 else 0 := by
  classical
  cases N with
  | zero => simp [indicatorMatrix, GeometricInterlaces]
  | succ n =>
    rw [det_indicator_eq_det_interval x y hy]
    rw [det_eq_prod_of_ordered_support (intervalMatrix x y) ?_]
    · by_cases h : GeometricInterlaces x y
      · rw [ite_eq_left h]
        apply Finset.prod_eq_one
        intro i _
        have hnz : intervalMatrix x y i i ≠ 0 :=
          (intervalMatrix_support x y hy i i).mpr ⟨h.1 i, fun j hj => h.2 j i hj⟩
        exact (intervalMatrix_values x y i i).resolve_left (fun h => hnz h)
      · rw [ite_eq_right h]
        by_cases hall : ∀ i, intervalMatrix x y i i ≠ 0
        · apply (h ?_).elim
          exact ⟨fun i => ((intervalMatrix_support x y hy i i).mp (hall i)).1,
            fun i j hij => ((intervalMatrix_support x y hy j j).mp (hall j)).2 i hij⟩
        · obtain ⟨i, hi⟩ := not_forall.mp hall
          exact Finset.prod_eq_zero (Finset.mem_univ i) (not_not.mp hi)
    · intro i j k l hjl hij hkl
      have hi := (intervalMatrix_support x y hy i j).mp hij
      have hk := (intervalMatrix_support x y hy k l).mp hkl
      exact hx.lt_iff_lt.mp (hi.1.trans_lt (hk.2 j hjl))



/-- Independent single-particle endpoint weights of the selected update. -/
def mass (a : Rates) : DiscreteStep → ℕ → ℕ → ℝ
  | .bernoulli α => bernoulliMass a α
  | .geometric β => geometricMass a β

def independentMass (a : Rates) (step : DiscreteStep) {n : ℕ} (x y : Config n) : ℝ :=
  ∏ i, mass a step (x i) (y i)

/-- Bernoulli paths are tested at the two integer-time rows. Geometric paths
are tested along their closed staircase intervals. -/
def SurvivesStep {n : ℕ} (step : DiscreteStep) (x y : Config n) : Prop :=
  StrictMono x ∧ match step with
  | .bernoulli _ => StrictMono y
  | .geometric _ => StaircaseSurvives x y

/-- Independent weights with the nonintersection event imposed. -/
def killedMass (a : Rates) (step : DiscreteStep) {n : ℕ} (x y : Config n) : ℝ :=
  if SurvivesStep step x y then independentMass a step x y else 0

theorem geometric_denominator_pos (a : Rates) {β : ℝ} (hβ : 0 ≤ β) (x : ℕ) :
    0 < 1 + β * a.atSite x := by
  have hp := a.atSite_pos x
  positivity

theorem geometric_pass_nonneg (a : Rates) {β : ℝ} (hβ : 0 ≤ β) (x : ℕ) :
    0 ≤ β * a.atSite x / (1 + β * a.atSite x) :=
  div_nonneg (mul_nonneg hβ (a.atSite_pos x).le) (geometric_denominator_pos a hβ x).le

theorem geometricMass_nonneg (a : Rates) {β : ℝ} (hβ : 0 ≤ β) (x y : ℕ) :
    0 ≤ geometricMass a β x y := by
  unfold geometricMass geometricTail
  split_ifs
  · exact div_nonneg (Finset.prod_nonneg (fun k _ => geometric_pass_nonneg a hβ k))
      (geometric_denominator_pos a hβ y).le
  · exact le_rfl

theorem bernoulli_rate_bound (a : Rates) {α : ℝ} (hα : BernoulliBound a α) (x : ℕ) :
    α * a.atSite x ≤ 1 := by
  have hu : 0 < a.upper := (a.atSite_pos 0).trans_le (a.le_upper 0)
  calc
    _ ≤ a.upper⁻¹ * a.upper :=
      mul_le_mul hα.2 (a.le_upper x) (a.atSite_pos x).le (inv_nonneg.mpr hu.le)
    _ = 1 := inv_mul_cancel₀ hu.ne'

theorem bernoulliMass_nonneg (a : Rates) {α : ℝ} (hα : BernoulliBound a α) (x y : ℕ) :
    0 ≤ bernoulliMass a α x y := by
  unfold bernoulliMass
  split_ifs
  · exact mul_nonneg hα.1 (a.atSite_pos x).le
  · exact sub_nonneg.mpr (bernoulli_rate_bound a hα x)
  · exact le_rfl

theorem mass_nonneg (a : Rates) (step : DiscreteStep) (hstep : step.admissible a) (x y : ℕ) :
    0 ≤ mass a step x y := by
  cases step with
  | bernoulli α => exact bernoulliMass_nonneg a hstep x y
  | geometric β => exact geometricMass_nonneg a hstep.1 x y

theorem bernoulliMass_hasSum (a : Rates) (α : ℝ) (x : ℕ) :
    HasSum (bernoulliMass a α x) 1 := by
  have hs := (hasSum_ite_eq (x + 1) (α * a.atSite x)).add
    (hasSum_ite_eq x (1 - α * a.atSite x))
  have heq : (fun y => (if y = x + 1 then α * a.atSite x else 0) +
      (if y = x then 1 - α * a.atSite x else 0)) = bernoulliMass a α x := by
    funext y
    by_cases hy : y = x + 1
    · subst y; simp [bernoulliMass]
    · simp [bernoulliMass, hy]
  rw [heq] at hs
  convert hs using 1; ring

theorem geometricTail_succ (a : Rates) (β : ℝ) (x n : ℕ) :
    geometricTail a β x (x + (n + 1)) = geometricTail a β x (x + n) *
      (β * a.atSite (x+n) / (1 + β * a.atSite (x+n))) := by
  unfold geometricTail
  simpa only [Nat.add_assoc] using
    Finset.prod_Ico_succ_top (show x ≤ x+n by omega)
      (fun k => β * a.atSite k / (1 + β * a.atSite k))

theorem geometric_partial_sum (a : Rates) {β : ℝ} (hβ : 0 ≤ β) (x n : ℕ) :
    (∑ k ∈ Finset.range n, geometricMass a β x (x+k)) =
      1 - geometricTail a β x (x+n) := by
  induction n with
  | zero => simp [geometricTail]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, geometricTail_succ]
    simp only [geometricMass, show x ≤ x+n by omega, ite_eq_left]
    field_simp [(geometric_denominator_pos a hβ (x+n)).ne']
    ring

theorem geometricTail_tendsto_zero (a : Rates) {β : ℝ} (hβ : 0 ≤ β) (x : ℕ) :
    Tendsto (fun n => geometricTail a β x (x+n)) atTop (𝓝 0) := by
  let q := β * a.upper / (1 + β * a.upper)
  have hu : 0 < a.upper := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have hden : 0 < 1 + β * a.upper := by positivity
  have hq₀ : 0 ≤ q := div_nonneg (mul_nonneg hβ hu.le) hden.le
  have hq₁ : q < 1 := (div_lt_one hden).mpr (by linarith)
  have hpass (k : ℕ) : β * a.atSite k / (1 + β * a.atSite k) ≤ q := by
    apply (div_le_div_iff₀ (geometric_denominator_pos a hβ k) hden).mpr
    have hr := mul_le_mul_of_nonneg_left (a.le_upper k) hβ
    nlinarith
  have hnonneg (n : ℕ) : 0 ≤ geometricTail a β x (x+n) :=
    Finset.prod_nonneg (fun k _ => geometric_pass_nonneg a hβ k)
  have hbound (n : ℕ) : geometricTail a β x (x+n) ≤ q ^ n := by
    induction n with
    | zero => simp [geometricTail]
    | succ n ih =>
      rw [geometricTail_succ, pow_succ]
      exact mul_le_mul ih (hpass (x+n)) (geometric_pass_nonneg a hβ _) (pow_nonneg hq₀ _)
  exact squeeze_zero hnonneg hbound (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁)

theorem geometricMass_hasSum (a : Rates) {β : ℝ} (hβ : 0 ≤ β) (x : ℕ) :
    HasSum (geometricMass a β x) 1 := by
  have hs : HasSum (fun k => geometricMass a β x (x+k)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => geometricMass_nonneg a hβ x _) 1]
    simp_rw [geometric_partial_sum a hβ]
    simpa only [sub_zero] using tendsto_const_nhds.sub (geometricTail_tendsto_zero a hβ x)
  have hz : (∑ y ∈ Finset.range x, geometricMass a β x y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [geometricMass, show ¬x ≤ y by have := Finset.mem_range.mp hy; omega]
  have hs' : HasSum (fun k => geometricMass a β x (k+x)) 1 := by simpa [Nat.add_comm] using hs
  simpa [hz] using (hasSum_nat_add_iff x).mp hs'

theorem mass_hasSum (a : Rates) (step : DiscreteStep) (hstep : step.admissible a) (x : ℕ) :
    HasSum (mass a step x) 1 := by
  cases step with
  | bernoulli α => exact bernoulliMass_hasSum a α x
  | geometric β => exact geometricMass_hasSum a hstep.1 x


/-- The support of a Bernoulli edge is a stay or a unit jump. -/
theorem bernoulliMass_support (a : Rates) (α : ℝ) (x y : ℕ)
    (h : bernoulliMass a α x y ≠ 0) : x ≤ y ∧ y ≤ x + 1 := by
  by_cases h₁ : y = x + 1
  · omega
  · by_cases h₀ : y = x
    · omega
    · simp [bernoulliMass, h₁, h₀] at h

/-- LGV for one Bernoulli strip: a nonidentity endpoint permutation would
force two unit-jump paths to cross at the terminal integer-time row. -/
theorem det_bernoulliMass (a : Rates) (α : ℝ) {n : ℕ} (x y : W n) :
    Matrix.det (Matrix.of fun i j => bernoulliMass a α (x.val i) (y.val j)) =
      ∏ i, bernoulliMass a α (x.val i) (y.val i) := by
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hp : (∏ i, bernoulliMass a α (x.val (σ i)) (y.val i)) = 0 := by
      by_contra hp
      have hs (i : Fin n) := bernoulliMass_support a α (x.val (σ i)) (y.val i)
        ((Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i))
      have hm : StrictMono σ := by
        intro i j hij
        by_contra hn
        have hne : σ j ≠ σ i := σ.injective.ne (ne_of_lt hij).symm
        have hrev : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hn) hne
        have hx' := x.property hrev
        have hy' := y.property hij
        have hi := hs i
        have hj := hs j
        omega
      exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
    simp only [Matrix.of_apply, hp, mul_zero]
  · simp

/-- The product of pass probabilities along the unique path to a site. -/
def passProduct (a : Rates) (β : ℝ) (x : ℕ) : ℝ := geometricTail a β 0 x

theorem passProduct_pos (a : Rates) {β : ℝ} (hβ : 0 < β) (x : ℕ) :
    0 < passProduct a β x := by
  unfold passProduct geometricTail
  apply Finset.prod_pos
  intro k hk
  exact div_pos (mul_pos hβ (a.atSite_pos k)) (geometric_denominator_pos a hβ.le k)

theorem passProduct_mul_mass (a : Rates) (β : ℝ) (x y : ℕ) (hxy : x ≤ y) :
    passProduct a β x * geometricMass a β x y =
      passProduct a β y / (1 + β * a.atSite y) := by
  unfold geometricMass passProduct geometricTail
  rw [ite_eq_left hxy, ← mul_div_assoc,
    Finset.prod_Ico_consecutive _ (Nat.zero_le x) hxy]

theorem geometricMass_factorization (a : Rates) {β : ℝ} (hβ : 0 < β) (x y : ℕ) :
    geometricMass a β x y = (passProduct a β x)⁻¹ *
      (passProduct a β y / (1 + β * a.atSite y)) * (if x ≤ y then 1 else 0) := by
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy, mul_one]
    calc
      _ = (passProduct a β x)⁻¹ * (passProduct a β x * geometricMass a β x y) := by
        rw [← mul_assoc, inv_mul_cancel₀ (passProduct_pos a hβ x).ne', one_mul]
      _ = _ := by rw [passProduct_mul_mass a β x y hxy]
  · simp [geometricMass, hxy]

/-- LGV for a geometric strip: factoring the independent path weights leaves
the staircase incidence determinant, which enforces disjoint closed intervals. -/
theorem det_geometricMass_pos (a : Rates) {β : ℝ} (hβ : 0 < β) {n : ℕ} (x y : W n) :
    Matrix.det (Matrix.of fun i j => geometricMass a β (x.val i) (y.val j)) =
      killedMass a (.geometric β) x.val y.val := by
  let r : Fin n → ℝ := fun i => (passProduct a β (x.val i))⁻¹
  let c : Fin n → ℝ := fun j => passProduct a β (y.val j) / (1 + β * a.atSite (y.val j))
  have hm : (Matrix.of fun i j => geometricMass a β (x.val i) (y.val j)) =
      (Matrix.of fun i j => r i * (c j * indicatorMatrix x.val y.val i j)) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [geometricMass_factorization a hβ]
    simp only [r, c, indicatorMatrix, Matrix.of_apply]
    ring
  have hrow : (Matrix.of fun i j => r i * (c j * indicatorMatrix x.val y.val i j)).det =
      (∏ i, r i) * (Matrix.of fun i j => c j * indicatorMatrix x.val y.val i j).det := by
    simpa only [Matrix.of_apply] using
      Matrix.det_mul_column r (Matrix.of fun i j => c j * indicatorMatrix x.val y.val i j)
  have hcol : (Matrix.of fun i j => c j * indicatorMatrix x.val y.val i j).det =
      (∏ j, c j) * (indicatorMatrix x.val y.val).det :=
    Matrix.det_mul_row c (indicatorMatrix x.val y.val)
  rw [hm, hrow, hcol, det_indicator x.val y.val x.property y.property]
  unfold killedMass SurvivesStep
  rw [and_iff_right x.property, staircase_survives_iff_interlaces x.val y.val x.property]
  by_cases h : GeometricInterlaces x.val y.val
  · simp only [ite_eq_left h, mul_one]
    have hdiag : ∀ i, geometricMass a β (x.val i) (y.val i) = r i * c i := by
      intro i
      rw [geometricMass_factorization a hβ, ite_eq_left (h.1 i), mul_one]
    simp only [independentMass, mass, hdiag, Finset.prod_mul_distrib]
  · simp [h]

theorem geometricMass_zero (a : Rates) (x y : ℕ) :
    geometricMass a 0 x y = if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y
    simp [geometricMass, geometricTail]
  · by_cases hxy : x ≤ y
    · have hlt : x < y := lt_of_le_of_ne hxy he
      have hz : (∏ k ∈ Finset.Ico x y, (0 : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) rfl
      simp [geometricMass, geometricTail, he, hxy, hz]
    · simp [geometricMass, he, hxy]

theorem prod_delta {n : ℕ} (x y : Config n) :
    (∏ i, if x i = y i then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! heq
      exact h (funext heq)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem det_geometricMass (a : Rates) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (x y : W n) :
    Matrix.det (Matrix.of fun i j => geometricMass a β (x.val i) (y.val j)) =
      killedMass a (.geometric β) x.val y.val := by
  rcases hβ.eq_or_lt with hzero | hpos
  · subst β
    have hmass (i j : Fin n) : geometricMass a 0 (x.val i) (y.val j) =
        bernoulliMass a 0 (x.val i) (y.val j) := by
      rw [geometricMass_zero]
      by_cases he : x.val i = y.val j
      · simp [he, bernoulliMass]
      · simp [bernoulliMass, he, Ne.symm he]
    simp_rw [hmass]
    rw [det_bernoulliMass]
    simp_rw [← hmass, geometricMass_zero]
    unfold killedMass independentMass
    simp only [mass, geometricMass_zero, prod_delta, SurvivesStep, and_iff_right x.property]
    by_cases he : x.val = y.val
    · rw [he]
      have hs : StaircaseSurvives y.val y.val :=
        (staircase_survives_iff_interlaces y.val y.val y.property).mpr
          ⟨fun _ => le_rfl, fun _ _ hij => y.property hij⟩
      simp [hs]
    · simp [he]
  · exact det_geometricMass_pos a hpos x y


/-- The scalar probability law is constructed from its elementary path weights. -/
def scalarLaw (a : Rates) (step : DiscreteStep) (x : ℕ) : Measure ℕ :=
  Measure.sum (fun y => ENNReal.ofReal (mass a step x y) • Measure.dirac y)

theorem scalarLaw_isProbabilityMeasure (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : ℕ) : IsProbabilityMeasure (scalarLaw a step x) :=
  (mass_hasSum a step hstep x).isProbabilityMeasure_sum_dirac (mass_nonneg a step hstep x)

@[simp] theorem scalarLaw_singleton (a : Rates) (step : DiscreteStep) (x y : ℕ) :
    scalarLaw a step x {y} = ENNReal.ofReal (mass a step x y) :=
  Measure.sum_smul_dirac_singleton

/-- The actual product law of the independent particle endpoints. -/
def independentLaw (a : Rates) (step : DiscreteStep) {n : ℕ} (x : Config n) :
    Measure (Config n) := Measure.pi (fun i => scalarLaw a step (x i))

theorem independentLaw_isProbabilityMeasure (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {n : ℕ} (x : Config n) :
    IsProbabilityMeasure (independentLaw a step x) := by
  let : ∀ i : Fin n, IsProbabilityMeasure (scalarLaw a step (x i)) :=
    fun i => scalarLaw_isProbabilityMeasure a step hstep (x i)
  unfold independentLaw
  infer_instance

theorem independentLaw_singleton (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {n : ℕ} (x y : Config n) :
    independentLaw a step x {y} = ENNReal.ofReal (independentMass a step x y) := by
  let : ∀ i : Fin n, IsProbabilityMeasure (scalarLaw a step (x i)) :=
    fun i => scalarLaw_isProbabilityMeasure a step hstep (x i)
  rw [independentLaw, Measure.pi_singleton]
  simp only [scalarLaw_singleton, independentMass,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => mass_nonneg a step hstep (x i) (y i))]

/-- Killing is restriction by the independently specified path survival event. -/
def killedLaw (a : Rates) (step : DiscreteStep) {n : ℕ} (x : Config n) :
    Measure (Config n) := (independentLaw a step x).restrict {y | SurvivesStep step x y}

theorem killedLaw_singleton (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} (x y : Config n) :
    killedLaw a step x {y} = ENNReal.ofReal (killedMass a step x y) := by
  rw [killedLaw, Measure.restrict_apply (measurableSet_singleton y)]
  by_cases h : SurvivesStep step x y
  · have hs : y ∈ {z | SurvivesStep step x z} := h
    rw [Set.singleton_inter_of_mem hs, independentLaw_singleton a step hstep]
    simp only [killedMass, ite_eq_left h]
  · have hs : y ∉ {z | SurvivesStep step x z} := h
    rw [Set.singleton_inter_of_notMem hs]
    simp [killedMass, h]

theorem killedMass_nonneg (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} (x y : Config n) : 0 ≤ killedMass a step x y := by
  unfold killedMass
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => mass_nonneg a step hstep (x i) (y i))
  · exact le_rfl

theorem killedLaw_real_singleton (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} (x y : Config n) :
    (killedLaw a step x).real {y} = killedMass a step x y := by
  rw [measureReal_def, killedLaw_singleton a step hstep,
    ENNReal.toReal_ofReal (killedMass_nonneg a step hstep x y)]

theorem killedLaw_total_le_one (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} (x : Config n) : killedLaw a step x Set.univ ≤ 1 := by
  let := independentLaw_isProbabilityMeasure a step hstep x
  rw [killedLaw, Measure.restrict_apply_univ]
  exact prob_le_one

/-- The finite one-step Karlin--McGregor identity derived from the two LGV
strip geometries, before introducing any contour representation. -/
theorem det_mass (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} (x y : W n) :
    (Matrix.of fun i j => mass a step (x.val i) (y.val j)).det =
      killedMass a step x.val y.val := by
  cases step with
  | bernoulli α =>
    simpa only [mass, killedMass, SurvivesStep, x.property, y.property,
      and_self, ite_true, independentMass] using det_bernoulliMass a α x y
  | geometric β => exact det_geometricMass a hstep.1 x y

/-- Figure 10 and Proposition 4.5 for one Bernoulli strip: the determinant is
the mass of independent paths surviving the strict integer-time row test. -/
theorem rowMinor_bernoulli {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (α : ℝ) {n : ℕ} (x y : W n) :
    rowMinor a C (bernoulliSymbol α) x y =
      (killedMass a (.bernoulli α) x.val y.val : ℂ) := by
  have hm : (fun i j : Fin n => toeplitz a C (bernoulliSymbol α) (x.val i) (y.val j)) =
      Complex.ofRealHom.mapMatrix (Matrix.of fun i j => bernoulliMass a α (x.val i) (y.val j)) := by
    ext i j
    exact lemma312 a R C hR hC α (x.val i) (y.val j)
  unfold rowMinor
  rw [hm, ← Complex.ofRealHom.map_det, det_bernoulliMass]
  simp [killedMass, SurvivesStep, x.property, y.property, independentMass, mass]

/-- Figure 10 and Proposition 4.5 for one geometric strip: the determinant is
the mass of independent staircase paths with no shared horizontal endpoint. -/
theorem rowMinor_geometric {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {β : ℝ} (hβ : 0 ≤ β) (hβR : β * R ≤ 1)
    {n : ℕ} (x y : W n) :
    rowMinor a C (geometricSymbol β) x y =
      (killedMass a (.geometric β) x.val y.val : ℂ) := by
  have hm : (fun i j : Fin n => toeplitz a C (geometricSymbol β) (x.val i) (y.val j)) =
      Complex.ofRealHom.mapMatrix (Matrix.of fun i j => geometricMass a β (x.val i) (y.val j)) := by
    ext i j
    exact lemma313 a R C hR hC β hβ hβR (x.val i) (y.val j)
  unfold rowMinor
  rw [hm, ← Complex.ofRealHom.map_det, det_geometricMass a hβ]
  rfl

theorem rowMinor_bernoulli_probability {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {α : ℝ} (hα : BernoulliBound a α)
    {n : ℕ} (x y : W n) :
    rowMinor a C (bernoulliSymbol α) x y =
      ((killedLaw a (.bernoulli α) x.val).real {y.val} : ℂ) := by
  rw [rowMinor_bernoulli hR hC α, killedLaw_real_singleton a (.bernoulli α) hα]

theorem rowMinor_geometric_probability {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {β : ℝ} (hβ : GeometricBound a β)
    (hβR : β * R ≤ 1) {n : ℕ} (x y : W n) :
    rowMinor a C (geometricSymbol β) x y =
      ((killedLaw a (.geometric β) x.val).real {y.val} : ℂ) := by
  rw [rowMinor_geometric hR hC hβ.1 hβR, killedLaw_real_singleton a (.geometric β) hβ]

/-- A simultaneous unit shift survives a Bernoulli strip, including adjacent
particles such as (0,1) to (1,2). -/
theorem bernoulli_shift_survives {n : ℕ} (α : ℝ) (x : W n) :
    SurvivesStep (.bernoulli α) x.val (fun i => x.val i + 1) :=
  ⟨x.property, fun _ _ hij => Nat.add_lt_add_right (x.property hij) 1⟩

/-- Geometric staircase paths sharing an old/new horizontal endpoint collide. -/
theorem geometric_shared_endpoint_collision {n : ℕ} (β : ℝ) (x : W n) (y : Config n)
    {i j : Fin n} (hij : i < j) (he : y i = x.val j) :
    ¬ SurvivesStep (.geometric β) x.val y := by
  rintro ⟨_, hs⟩
  have h := (staircase_survives_iff_interlaces x.val y x.property).mp hs
  exact (ne_of_lt (h.2 i j hij)) he


/-- Survival of either strip ends in the strict chamber. -/
theorem survivesStep_strictMono {n : ℕ} (step : DiscreteStep) (x y : Config n)
    (h : SurvivesStep step x y) : StrictMono y := by
  cases step with
  | bernoulli α => exact h.2
  | geometric β =>
    have hi := (staircase_survives_iff_interlaces x y h.1).mp h.2
    exact fun i j hij => (hi.2 i j hij).trans_le (hi.1 j)

/-- The cemetery map applies the geometric or Bernoulli collision test to an
independent update, keeping the full surviving row. -/
def killEndpoint {n : ℕ} (step : DiscreteStep) (x : W n) (y : Config n) : Option (W n) :=
  if h : SurvivesStep step x.val y then some ⟨y, survivesStep_strictMono step x.val y h⟩ else none

/-- A normalized independent row update followed by the pathwise killing test. -/
def stepPMF (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} (x : W n) : PMF (Option (W n)) := by
  let := independentLaw_isProbabilityMeasure a step hstep x.val
  exact (independentLaw a step x.val).toPMF.map (killEndpoint step x)

theorem stepPMF_some (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} (x y : W n) :
    stepPMF a step hstep x (some y) = ENNReal.ofReal (killedMass a step x.val y.val) := by
  unfold stepPMF
  rw [PMF.map_apply, tsum_eq_single y.val]
  · by_cases hs : SurvivesStep step x.val y.val
    · have he : some y = killEndpoint step x y.val := by
        simp only [killEndpoint, dite_eq_left hs]
      rw [ite_eq_left he]
      change independentLaw a step x.val {y.val} = _
      rw [independentLaw_singleton a step hstep]
      simp only [killedMass, ite_eq_left hs]
    · simp [killEndpoint, hs, killedMass]
  · intro z hz
    have he : some y ≠ killEndpoint step x z := by
      intro he
      unfold killEndpoint at he
      split_ifs at he with hs
      · exact hz (congrArg Subtype.val (Option.some.inj he.symm))
    simp only [ite_eq_right he]

/-- The cemetery is absorbing. -/
def optionStep (a : Rates) (step : DiscreteStep) (hstep : step.admissible a)
    {n : ℕ} : Option (W n) → PMF (Option (W n))
  | none => PMF.pure none
  | some x => stepPMF a step hstep x

/-- The actual finite independent-path process with collision killing. Absolute
time is `r`, and the recursion performs the first strip before the tail. -/
def evolution (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} :
    ℕ → ℕ → Option (W n) → PMF (Option (W n))
  | _, 0, x => PMF.pure x
  | r, k + 1, x => (optionStep a (steps r) (hsteps r) x).bind
      (fun z => evolution a steps hsteps (r + 1) k z)

theorem evolution_none (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ) :
    evolution a steps hsteps r k (none : Option (W n)) = PMF.pure none := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [evolution, optionStep, PMF.pure_bind, ih]

/-- The independently killed row weights composed over the same finite schedule. -/
def advance (a : Rates) (steps : ℕ → DiscreteStep) {n : ℕ} :
    ℕ → ℕ → W n → W n → ℝ
  | _, 0 => delta
  | r, k + 1 => compose (fun x y => killedMass a (steps r) x.val y.val)
      (advance a steps (r + 1) k)

theorem advance_nonneg (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ) (x y : W n) :
    0 ≤ advance a steps r k x y := by
  induction k generalizing r x with
  | zero => simp only [advance, delta]; split_ifs <;> norm_num
  | succ k ih =>
    exact tsum_nonneg (fun z => mul_nonneg (killedMass_nonneg a (steps r) (hsteps r) x.val z.val)
      (ih (r+1) z))


/-- The surviving singleton probabilities of the actual cemetery process equal
the independently composed killed path weights. Summability follows from the
normalized PMF, before any determinant identity is used. -/
theorem evolution_some (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ) (x y : W n) :
    evolution a steps hsteps r k (some x) (some y) =
      ENNReal.ofReal (advance a steps r k x y) := by
  induction k generalizing r x with
  | zero =>
    simp only [evolution, PMF.pure_apply, advance, delta, Option.some.injEq]
    by_cases h : x = y <;> simp [h, Ne.symm]
  | succ k ih =>
    have hsum : evolution a steps hsteps r (k+1) (some x) (some y) =
        ∑' z : W n, ENNReal.ofReal (killedMass a (steps r) x.val z.val) *
          evolution a steps hsteps (r+1) k (some z) (some y) := by
      rw [evolution, PMF.bind_apply]
      rw [← (Option.some_injective (W n)).tsum_eq (by
        intro z hz
        cases z with
        | none =>
          exfalso
          apply hz
          dsimp only
          rw [evolution_none]
          simp [PMF.pure_apply]
        | some z => exact ⟨z, rfl⟩)]
      apply tsum_congr
      intro z
      rw [optionStep, stepPMF_some]
    simp_rw [ih] at hsum
    have hnonneg (z : W n) : 0 ≤ killedMass a (steps r) x.val z.val *
        advance a steps (r+1) k z y :=
      mul_nonneg (killedMass_nonneg a (steps r) (hsteps r) x.val z.val)
        (advance_nonneg a steps hsteps (r+1) k z y)
    have hsum' : evolution a steps hsteps r (k+1) (some x) (some y) =
        ∑' z : W n, ENNReal.ofReal (killedMass a (steps r) x.val z.val *
          advance a steps (r+1) k z y) := by
      simpa only [ENNReal.ofReal_mul (killedMass_nonneg a (steps r) (hsteps r) x.val _)] using hsum
    have hs : Summable (fun z : W n => killedMass a (steps r) x.val z.val *
        advance a steps (r+1) k z y) := by
      have hh := ENNReal.summable_toReal (hsum' ▸
        (evolution a steps hsteps r (k+1) (some x)).apply_ne_top (some y))
      simpa only [ENNReal.toReal_ofReal (hnonneg _)] using hh
    simpa only [advance, compose, ENNReal.ofReal_tsum_of_nonneg hnonneg hs] using hsum'

/-- The survival probability is sub-Markov, including all finite mixed schedules. -/
theorem advance_le_one (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ) (x y : W n) :
    advance a steps r k x y ≤ 1 := by
  have h := (evolution a steps hsteps r k (some x)).coe_le_one (some y)
  rw [evolution_some a steps hsteps] at h
  exact (ENNReal.ofReal_le_one).mp h


/-- The contour of a finite mixed schedule must avoid each geometric pole. -/
def HolomorphicSchedule (R : ℝ) (steps : ℕ → DiscreteStep) : Prop :=
  ∀ r β, steps r = .geometric β → β * R ≤ 1

theorem symbol_differentiable {a : Rates} {R : ℝ} (step : DiscreteStep)
    (hstep : step.admissible a) (hgeom : ∀ β, step = .geometric β → β * R ≤ 1) :
    DifferentiableOn ℂ step.symbol (halfPlane R) := by
  cases step with
  | bernoulli α => exact (differentiable_bernoulliSymbol α).differentiableOn
  | geometric β => exact differentiableOn_geometricSymbol hstep.1 (hgeom β rfl)

theorem discreteSymbol_differentiable (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {R : ℝ} (hgeom : HolomorphicSchedule R steps)
    (r t : ℕ) : DifferentiableOn ℂ (discreteSymbol steps r t) (halfPlane R) := by
  apply DifferentiableOn.fun_finsetProd
  intro k hk
  exact symbol_differentiable (steps k) (hsteps k) (hgeom k)

theorem rowMinor_step {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (step : DiscreteStep) (hstep : step.admissible a)
    (hgeom : ∀ β, step = .geometric β → β * R ≤ 1) {n : ℕ} (x y : W n) :
    rowMinor a C step.symbol x y = (killedMass a step x.val y.val : ℂ) := by
  cases step with
  | bernoulli α => exact rowMinor_bernoulli hR hC α x y
  | geometric β => exact rowMinor_geometric hR hC hstep.1 (hgeom β rfl) x y

theorem bernoulliMass_zero (a : Rates) (x y : ℕ) :
    bernoulliMass a 0 x y = if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y; simp [bernoulliMass]
  · simp [bernoulliMass, he, Ne.symm he]

theorem rowMinor_one {a : Rates} {R : ℝ} {C : Contour} (hR : 0 < R)
    (hC : RateContour a R C) {n : ℕ} (x y : W n) :
    rowMinor a C (fun _ => 1) x y = (delta x y : ℂ) := by
  have hs : (fun _ : ℂ => (1 : ℂ)) = bernoulliSymbol 0 := by
    funext z; simp [bernoulliSymbol]
  rw [hs, rowMinor_bernoulli hR hC 0]
  unfold killedMass independentMass
  simp only [SurvivesStep, x.property, y.property, and_self, ite_true, mass,
    bernoulliMass_zero, prod_delta]
  by_cases he : x = y
  · subst y; simp [delta]
  · have hv : x.val ≠ y.val := fun h => he (Subtype.ext h)
    simp [delta, he, hv]


/-- Holomorphy is required only for the factors present in the finite window. -/
def HolomorphicWindow (R : ℝ) (steps : ℕ → DiscreteStep) (r k : ℕ) : Prop :=
  ∀ t ∈ Finset.Ico r (r+k), ∀ β, steps t = .geometric β → β * R ≤ 1

theorem discreteSymbol_differentiable_window (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {R : ℝ} (r k : ℕ)
    (hgeom : HolomorphicWindow R steps r k) :
    DifferentiableOn ℂ (discreteSymbol steps r (r+k)) (halfPlane R) := by
  apply DifferentiableOn.fun_finsetProd
  intro t ht
  exact symbol_differentiable (steps t) (hsteps t) (hgeom t ht)

/-- Each finite admissible schedule has its own half-plane margin, even when
the full sequence of geometric parameters is unbounded at zero spread. -/
theorem exists_holomorphicWindow (a : Rates) (steps : ℕ → DiscreteStep) (r k : ℕ)
    (hsteps : ∀ t ∈ Finset.Ico r (r+k), (steps t).admissible a) :
    ∃ R : ℝ, a.spread < R ∧ HolomorphicWindow R steps r k := by
  let good (R : ℝ) (t : ℕ) : Prop :=
    match steps t with
    | .bernoulli _ => True
    | .geometric β => β * R < 1
  have hev : ∀ᶠ R in 𝓝 a.spread, ∀ t ∈ Finset.Ico r (r+k), good R t := by
    rw [Filter.eventually_all_finset]
    intro t ht
    change {R : ℝ | good R t} ∈ 𝓝 a.spread
    cases hs : steps t with
    | bernoulli α => simp [good, hs]
    | geometric β =>
      have hb : β * a.spread < 1 := by
        have hh := hsteps t ht
        rw [hs] at hh
        exact hh.2
      have hc : ContinuousAt (fun R : ℝ => β * R) a.spread :=
        continuous_const.continuousAt.mul continuous_id.continuousAt
      have hh := hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hb)
      change {R : ℝ | β * R < 1} ∈ 𝓝 a.spread at hh
      simpa only [good, hs] using hh
  have hright : ∀ᶠ R in 𝓝[>] a.spread, a.spread < R := self_mem_nhdsWithin
  have hev' : ∀ᶠ R in 𝓝[>] a.spread, a.spread < R ∧
      ∀ t ∈ Finset.Ico r (r+k), good R t :=
    hright.and (hev.filter_mono nhdsWithin_le_nhds)
  obtain ⟨R, hR, hgood⟩ := hev'.exists
  refine ⟨R, hR, ?_⟩
  intro t ht β hs
  have hh := hgood t ht
  change (match steps t with | .bernoulli _ => True | .geometric b => b * R < 1) at hh
  rw [hs] at hh
  exact hh.le

/-- Finite-window form of Proposition 4.5; no bound on unused future
geometric parameters is imposed. -/
theorem rowMinor_discreteSymbol_window {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ)
    (hgeom : HolomorphicWindow R steps r k) (x y : W n) :
    rowMinor a C (discreteSymbol steps r (r+k)) x y = (advance a steps r k x y : ℂ) := by
  have hRpos : 0 < R := lt_of_le_of_lt a.spread_nonneg hR
  induction k generalizing r x with
  | zero =>
    simp only [Nat.add_zero, advance]
    have hs : discreteSymbol steps r r = fun _ => (1 : ℂ) := by
      funext z; simp [discreteSymbol]
    rw [hs, rowMinor_one hRpos hC]
    by_cases he : x = y <;> simp [delta, he]
  | succ k ih =>
    have hfirst : ∀ β, steps r = .geometric β → β * R ≤ 1 :=
      hgeom r (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have htail : HolomorphicWindow R steps (r+1) k := by
      intro t ht β hs
      exact hgeom t (Finset.mem_Ico.mpr (by
        have hh := Finset.mem_Ico.mp ht
        constructor <;> omega)) β hs
    have hs : discreteSymbol steps r (r+(k+1)) =
        fun z => (steps r).symbol z * discreteSymbol steps (r+1) ((r+1)+k) z := by
      funext z
      unfold discreteSymbol
      rw [Finset.prod_eq_prod_Ico_succ_bot (show r < r+(k+1) by omega)]
      rw [show r+(k+1) = (r+1)+k by omega]
    rw [hs, ← proposition44 hR hC
      (symbol_differentiable (steps r) (hsteps r) hfirst)
      (discreteSymbol_differentiable_window a steps hsteps (r+1) k htail)]
    unfold compose
    simp_rw [rowMinor_step hRpos hC (steps r) (hsteps r) hfirst, ih (r+1) htail,
      ← Complex.ofReal_mul]
    rw [← Complex.ofReal_tsum]
    rfl

/-- The finite-window row minor is the actual surviving endpoint probability. -/
theorem proposition45_discrete_probability_window {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ)
    (hgeom : HolomorphicWindow R steps r k) (x y : W n) :
    rowMinor a C (discreteSymbol steps r (r+k)) x y =
      (((evolution a steps hsteps r k (some x) (some y)).toReal : ℝ) : ℂ) := by
  rw [rowMinor_discreteSymbol_window hR hC steps hsteps r k hgeom x y,
    evolution_some a steps hsteps, ENNReal.toReal_ofReal (advance_nonneg a steps hsteps r k x y)]

/-- Proposition 4.5 for a finite mixed Bernoulli/geometric schedule. The proof
propagates the one-strip LGV identities using finite Cauchy--Binet through
Proposition 4.4, retaining the independently defined killed path weights. -/
theorem rowMinor_discreteSymbol {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) (hgeom : HolomorphicSchedule R steps)
    {n : ℕ} (r k : ℕ) (x y : W n) :
    rowMinor a C (discreteSymbol steps r (r+k)) x y = (advance a steps r k x y : ℂ) := by
  have hRpos : 0 < R := lt_of_le_of_lt a.spread_nonneg hR
  induction k generalizing r x with
  | zero =>
    simp only [Nat.add_zero, advance]
    have hs : discreteSymbol steps r r = fun _ => (1 : ℂ) := by
      funext z; simp [discreteSymbol]
    rw [hs, rowMinor_one hRpos hC]
    by_cases he : x = y <;> simp [delta, he]
  | succ k ih =>
    have hs : discreteSymbol steps r (r+(k+1)) =
        fun z => (steps r).symbol z * discreteSymbol steps (r+1) ((r+1)+k) z := by
      funext z
      unfold discreteSymbol
      rw [Finset.prod_eq_prod_Ico_succ_bot (show r < r+(k+1) by omega)]
      rw [show r+(k+1) = (r+1)+k by omega]
    rw [hs, ← proposition44 hR hC
      (symbol_differentiable (steps r) (hsteps r) (hgeom r))
      (discreteSymbol_differentiable a steps hsteps hgeom (r+1) ((r+1)+k))]
    unfold compose
    simp_rw [rowMinor_step hRpos hC (steps r) (hsteps r) (hgeom r), ih,
      ← Complex.ofReal_mul]
    rw [← Complex.ofReal_tsum]
    rfl

/-- The row minor is the actual surviving endpoint probability for the finite
mixed independent-path process with an absorbing collision cemetery. -/
theorem proposition45_discrete_probability {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) (hgeom : HolomorphicSchedule R steps)
    {n : ℕ} (r k : ℕ) (x y : W n) :
    rowMinor a C (discreteSymbol steps r (r+k)) x y =
      (((evolution a steps hsteps r k (some x) (some y)).toReal : ℝ) : ℂ) := by
  rw [rowMinor_discreteSymbol hR hC steps hsteps hgeom r k x y,
    evolution_some a steps hsteps, ENNReal.toReal_ofReal (advance_nonneg a steps hsteps r k x y)]

theorem rowMinor_discreteSymbol_re_nonneg {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) (hgeom : HolomorphicSchedule R steps)
    {n : ℕ} (r k : ℕ) (x y : W n) :
    0 ≤ (rowMinor a C (discreteSymbol steps r (r+k)) x y).re := by
  rw [rowMinor_discreteSymbol hR hC steps hsteps hgeom]
  exact advance_nonneg a steps hsteps r k x y


/-- Summability and the total surviving mass bound come from the actual
normalized path law, rather than from the determinant representation. -/
theorem advance_summable_and_total_le_one (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ r, (steps r).admissible a) {n : ℕ} (r k : ℕ) (x : W n) :
    Summable (advance a steps r k x) ∧ (∑' y, advance a steps r k x y) ≤ 1 := by
  have hsum : (∑' y : W n, ENNReal.ofReal (advance a steps r k x y)) ≤ 1 := by
    simp_rw [← evolution_some a steps hsteps]
    exact (ENNReal.tsum_comp_le_tsum_of_injective (Option.some_injective (W n))
      (evolution a steps hsteps r k (some x))).trans_eq (PMF.tsum_coe _)
  have hs : Summable (advance a steps r k x) := by
    have hh := ENNReal.summable_toReal (ne_of_lt (hsum.trans_lt ENNReal.one_lt_top))
    simpa only [ENNReal.toReal_ofReal (advance_nonneg a steps hsteps r k x _)] using hh
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (advance_nonneg a steps hsteps r k x) hs] at hsum
  exact ENNReal.ofReal_le_one.mp hsum

end KilledDiscrete
end InhomogeneousModels
