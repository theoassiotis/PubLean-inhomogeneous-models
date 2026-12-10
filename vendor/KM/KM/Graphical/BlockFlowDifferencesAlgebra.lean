module

public import KM.Graphical.CoalescingCDFMoments

/-! Finite double difference calculus for the two-level graphical kernel
representations. The row and column switches of a determinant expand by its
multilinearity. On a joint CDF event the corresponding product expansion
takes the same switches on the diagonal. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators

namespace KM.Graphical.BlockFlowDifferencesAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real indicator of a proposition. -/
def truth (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

omit [DecidableEq ι] in
theorem truth_all (p : ι → Prop) : truth (∀ i, p i) = ∏ i, truth (p i) := by
  classical
  by_cases h : ∀ i, p i
  · simp [truth, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [truth, hi])]
    simp [truth, h]

/-- A finite signed choice weights the shifted profile by minus one when
the coordinate is differenced and by zero when it is not. -/
def shiftWeight (switch : Bool) (choice : Bool) : ℝ :=
  if choice then (if switch then -1 else 0) else 1

theorem det_sum_rows (weight : ι → Bool → ℝ) (entry : ι → ι → Bool → ℝ) :
    (Matrix.of fun i j => ∑ b : Bool, weight i b * entry i j b).det =
      ∑ f : ι → Bool, (∏ i, weight i (f i)) *
        (Matrix.of fun i j => entry i j (f i)).det := by
  classical
  let F : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  let g (i : ι) (b : Bool) : ι → ℝ := weight i b • fun j => entry i j b
  calc
    _ = F (fun i => ∑ b : Bool, g i b) := by
      change (Matrix.of fun i j => ∑ b : Bool, weight i b * entry i j b).det =
        (Matrix.of fun i j => (∑ b : Bool, g i b) j).det
      rfl
    _ = ∑ f : ι → Bool, F (fun i => g i (f i)) := F.toMultilinearMap.map_sum g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      exact F.map_smul_univ (fun i => weight i (f i)) (fun i j => entry i j (f i))

theorem det_sum_columns (weight : ι → Bool → ℝ) (entry : ι → ι → Bool → ℝ) :
    (Matrix.of fun i j => ∑ b : Bool, weight j b * entry i j b).det =
      ∑ f : ι → Bool, (∏ j, weight j (f j)) *
        (Matrix.of fun i j => entry i j (f j)).det := by
  classical
  have he := det_sum_rows weight (fun i j b => entry j i b)
  change ((Matrix.of fun i j => ∑ b : Bool, weight j b * entry i j b).transpose).det =
      (∑ f : ι → Bool, (∏ j, weight j (f j)) *
        ((Matrix.of fun i j => entry i j (f j)).transpose).det) at he
  simpa only [Matrix.det_transpose] using he

/-- Row and column finite differences applied to the entire determinant. -/
theorem det_double_sum (r c : ι → Bool → ℝ) (entry : ι → ι → Bool → Bool → ℝ) :
    (Matrix.of fun i j => ∑ b : Bool, ∑ d : Bool, r i b * c j d * entry i j b d).det =
      ∑ f : ι → Bool, ∑ g : ι → Bool,
        (∏ i, r i (f i)) * (∏ j, c j (g j)) *
        (Matrix.of fun i j => entry i j (f i) (g j)).det := by
  classical
  have he : (Matrix.of fun i j => ∑ b : Bool, ∑ d : Bool, r i b * c j d * entry i j b d) =
      (Matrix.of fun i j => ∑ b : Bool, r i b * (∑ d : Bool, c j d * entry i j b d)) := by
    ext i j
    simp only [Matrix.of_apply, Finset.mul_sum, mul_assoc]
  rw [he, det_sum_rows]
  apply Finset.sum_congr rfl
  intro f _
  rw [det_sum_columns, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- The same double switch expansion for a product of one-coordinate tests. -/
theorem prod_double_sum (r c : ι → Bool → ℝ) (z : ι → Bool → Bool → ℝ) :
    (∏ i, ∑ b : Bool, ∑ d : Bool, r i b * c i d * z i b d) =
      ∑ f : ι → Bool, ∑ g : ι → Bool,
        (∏ i, r i (f i)) * (∏ j, c j (g j)) * ∏ i, z i (f i) (g i) := by
  classical
  have hsum (z : ι → Bool → ℝ) :
      (∏ i, ∑ b : Bool, z i b) = ∑ f : ι → Bool, ∏ i, z i (f i) := by
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool)) z)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib, hsum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.prod_mul_distrib]

theorem real_eq_integral_truth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : Ω → Prop} (hm : MeasurableSet {ω | p ω}) :
    μ.real {ω | p ω} = ∫ ω, truth (p ω) ∂μ := by
  classical
  have he (ω : Ω) : truth (p ω) = ({ω | p ω} : Set Ω).indicator (fun _ => (1 : ℝ)) ω :=
    rfl
  simp_rw [he]
  exact (integral_indicator_one hm).symm

theorem integrable_truth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {p : Ω → Prop} (hm : MeasurableSet {ω | p ω}) :
    Integrable (fun ω => truth (p ω)) μ := by
  classical
  exact Integrable.of_bound (measurable_const.indicator hm).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      change ‖truth (p ω)‖ ≤ 1
      unfold truth
      split_ifs <;> simp)

/-- A difference of joint CDFs has the determinant of the entrywise
differences once each diagonal test difference is the local event indicator. -/
theorem real_event_eq_det_double_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (r c : ι → Bool → ℝ) (entry : ι → ι → Bool → Bool → ℝ)
    (test : ι → Bool → Bool → Ω → Prop) (event : ι → Ω → Prop)
    (htest : ∀ i b d, MeasurableSet {ω | test i b d ω})
    (hevent : ∀ i, MeasurableSet {ω | event i ω})
    (hlocal : ∀ᵐ ω ∂μ, ∀ i, (∑ b : Bool, ∑ d : Bool, r i b * c i d * truth (test i b d ω)) =
      truth (event i ω))
    (hcdf : ∀ f g : ι → Bool,
      μ.real {ω | ∀ i, test i (f i) (g i) ω} =
        (Matrix.of fun i j => entry i j (f i) (g j)).det) :
    μ.real {ω | ∀ i, event i ω} =
      (Matrix.of fun i j => ∑ b : Bool, ∑ d : Bool, r i b * c j d * entry i j b d).det := by
  classical
  let w (f g : ι → Bool) := (∏ i, r i (f i)) * (∏ i, c i (g i))
  have hm1 : MeasurableSet {ω | ∀ i, event i ω} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter hevent
  have hm2 (f g : ι → Bool) : MeasurableSet {ω | ∀ i, test i (f i) (g i) ω} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => htest i _ _
  have hpoint : ∀ᵐ ω ∂μ, truth (∀ i, event i ω) =
        ∑ f : ι → Bool, ∑ g : ι → Bool, w f g * truth (∀ i, test i (f i) (g i) ω) := by
    filter_upwards [hlocal] with ω hω
    rw [truth_all]
    simp_rw [← hω, prod_double_sum, ← truth_all]
    rfl
  rw [det_double_sum]
  simp_rw [← hcdf]
  rw [real_eq_integral_truth μ hm1, integral_congr_ae hpoint]
  simp_rw [real_eq_integral_truth μ (hm2 _ _)]
  rw [integral_finsetSum _ (fun f _ =>
    integrable_finsetSum _ (fun g _ => (integrable_truth μ (hm2 f g)).const_mul _))]
  apply Finset.sum_congr rfl
  intro f _
  rw [integral_finsetSum _ (fun g _ => (integrable_truth μ (hm2 f g)).const_mul _)]
  simp only [integral_const_mul, w]

/-- Determinant row and column scaling, keeping both rate products explicit. -/
theorem det_scale_both (r c : ι → ℝ) (A : Matrix ι ι ℝ) :
    (Matrix.of fun i j => r i * c j * A i j).det = (∏ i, r i) * (∏ j, c j) * A.det := by
  classical
  have hrow (r : ι → ℝ) (M : Matrix ι ι ℝ) :
      (Matrix.of fun i j => r i * M i j).det = (∏ i, r i) * M.det :=
    Matrix.detRowAlternating.map_smul_univ r M
  have hcol : (Matrix.of fun i j => c j * A i j).det = (∏ j, c j) * A.det := by
    have he := hrow c A.transpose
    change ((Matrix.of fun i j => c j * A i j).transpose).det = _ at he
    simpa only [Matrix.det_transpose] using he
  have he : (Matrix.of fun i j => r i * c j * A i j) =
      (Matrix.of fun i j => r i * (Matrix.of fun k l => c l * A k l) i j) := by
    ext i j
    simp only [Matrix.of_apply, mul_assoc]
  rw [he, hrow, hcol]
  ring

#print axioms real_event_eq_det_double_sum
#print axioms det_scale_both

end KM.Graphical.BlockFlowDifferencesAlgebra
