module

public import InhomogeneousModels.ConditionedDiscreteProbability

/-! The determinant sum in §8, between the finite-time change of density
and the limit (102). The one-particle kernels and their order limit enter
as explicit inputs, so the same calculation serves all three dynamics. -/
@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.ConditionedSurvival

/-- The product eigenfunction on the independent particle configuration. -/
def potential {n : ℕ} (h : Fin n → ℕ → ℝ) (x : Fin n → ℕ) : ℝ :=
  ∏ i, h i (x i)

/-- The determinant in the numerator of (102). -/
def eigenDet {n : ℕ} (h : Fin n → ℕ → ℝ) (x : Fin n → ℕ) : ℝ :=
  (Matrix.of (fun i j : Fin n => h i (x j))).det

def survivalRatio {n : ℕ} (h : Fin n → ℕ → ℝ) (x : Fin n → ℕ) : ℝ :=
  eigenDet h x / potential h x

/-- After expanding the determinant, the initial positions, and only
the initial positions, are permuted among the particle laws. -/
def permutationWeight {n : ℕ} (h : Fin n → ℕ → ℝ) (x : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, h i (x (σ i)) / h i (x i)

def permutedMass {n : ℕ} (P : Fin n → ℕ → ℕ → ℝ) (x : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → ℕ) : ℝ :=
  ∏ i, P i (x (σ i)) (y i)

def orderedProbability {n : ℕ} (P : Fin n → ℕ → ℕ → ℝ) (x : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑' y : W n, permutedMass P x σ y.val

theorem permutationWeight_sum {n : ℕ} (h : Fin n → ℕ → ℝ) (x : Fin n → ℕ) :
    (∑ σ : Equiv.Perm (Fin n), permutationWeight h x σ) = survivalRatio h x := by
  unfold survivalRatio eigenDet potential
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [permutationWeight, Matrix.transpose_apply, Matrix.of_apply, Finset.prod_div_distrib]
  ring

/-- The exact finite-time signed permutation expansion. Each scalar Doob
factor is applied to its own starting and ending positions. -/
theorem determinant_gauge_expansion {n : ℕ} (h : Fin n → ℕ → ℝ)
    (hh : ∀ i x, h i x ≠ 0) (c : Fin n → ℝ) (T : ℕ → ℕ → ℝ)
    (P : Fin n → ℕ → ℕ → ℝ)
    (hP : ∀ i x y, P i x y = c i * (h i y / h i x) * T x y)
    (x y : Fin n → ℕ) :
    (∏ i, c i) * (potential h y / potential h x) *
        (Matrix.of (fun i j : Fin n => T (x i) (y j))).det =
      ∑ σ : Equiv.Perm (Fin n), permutationWeight h x σ * permutedMass P x σ y := by
  rw [Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hprod :
      (∏ i, h i (x (σ i)) / h i (x i)) * (∏ i, P i (x (σ i)) (y i)) =
        (∏ i, c i) * (∏ i, h i (y i) / h i (x i)) *
          (∏ i, T (x (σ i)) (y i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hP]
    field_simp [hh]
  simp only [permutationWeight, permutedMass, potential, ← Finset.prod_div_distrib, Matrix.of_apply]
  rw [mul_assoc _ (∏ i, h i (x (σ i)) / h i (x i)), hprod]
  ring

/-- The product law on endpoints, including arbitrary permuted starts. -/
def endpointLaw {n : ℕ} (P : Fin n → ℕ → ℕ → ℝ)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x))
    (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Measure (Fin n → ℕ) :=
  Measure.pi (fun i => (DetStructures.Path.rowPMF (P i) (hp i) (x (σ i))).toMeasure)

instance endpointLaw_probability {n : ℕ} (P : Fin n → ℕ → ℕ → ℝ)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x))
    (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (endpointLaw P hp x σ) := by
  unfold endpointLaw
  infer_instance

theorem endpointLaw_singleton {n : ℕ} (P : Fin n → ℕ → ℕ → ℝ)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x))
    (x y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    endpointLaw P hp x σ {y} = ENNReal.ofReal (permutedMass P x σ y) := by
  rw [endpointLaw, Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    DetStructures.Path.rowPMF, permutedMass,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i (x (σ i))).1 (y i))]
  rfl

theorem permutedMass_probability {n : ℕ} (P : Fin n → ℕ → ℕ → ℝ)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x))
    (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    DetStructures.CountingProbability (permutedMass P x σ) := by
  have he : (fun y => ((endpointLaw P hp x σ).toPMF y).toReal) = permutedMass P x σ := by
    funext y
    change (endpointLaw P hp x σ {y}).toReal = _
    rw [endpointLaw_singleton, ENNReal.toReal_ofReal]
    exact Finset.prod_nonneg (fun i _ => (hp i (x (σ i))).1 (y i))
  rw [← he]
  exact DetStructures.pmf_toReal_countingProbability _

theorem ordered_sum_eq_permutations {n : ℕ} (h : Fin n → ℕ → ℝ)
    (hh : ∀ i x, h i x ≠ 0) (c : Fin n → ℝ) (T : ℕ → ℕ → ℝ)
    (P : Fin n → ℕ → ℕ → ℝ)
    (hP : ∀ i x y, P i x y = c i * (h i y / h i x) * T x y)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x))
    (x : Fin n → ℕ) :
    (∑' y : W n, (∏ i, c i) * (potential h y.val / potential h x) *
        (Matrix.of (fun i j : Fin n => T (x i) (y.val j))).det) =
      ∑ σ : Equiv.Perm (Fin n), permutationWeight h x σ * orderedProbability P x σ := by
  simp_rw [determinant_gauge_expansion h hh c T P hP]
  rw [Summable.tsum_finsetSum]
  · simp_rw [orderedProbability, tsum_mul_left]
  · intro σ _
    exact ((permutedMass_probability P hp x σ).2.1.comp_injective Subtype.val_injective).mul_left _

/-- The ordered-probability limit (103), applied after the finite signed
permutation expansion, yields precisely the survival ratio (102). -/
theorem survival_tendsto_ratio {τ : Type*} {l : Filter τ} {n : ℕ}
    (h : Fin n → ℕ → ℝ) (hh : ∀ i x, h i x ≠ 0)
    (c : τ → Fin n → ℝ) (T : τ → ℕ → ℕ → ℝ)
    (P : τ → Fin n → ℕ → ℕ → ℝ)
    (hP : ∀ t i x y, P t i x y = c t i * (h i y / h i x) * T t x y)
    (hp : ∀ t i x, DetStructures.CountingProbability (P t i x))
    (x : Fin n → ℕ)
    (horder : ∀ σ, Tendsto (fun t => orderedProbability (P t) x σ) l (𝓝 1)) :
    Tendsto (fun t => ∑' y : W n, (∏ i, c t i) * (potential h y.val / potential h x) *
      (Matrix.of (fun i j : Fin n => T t (x i) (y.val j))).det) l (𝓝 (survivalRatio h x)) := by
  simp_rw [ordered_sum_eq_permutations h hh _ _ _ (hP _) (hp _)]
  rw [← permutationWeight_sum h x]
  apply tendsto_finsetSum
  intro σ _
  simpa only [mul_one] using (horder σ).const_mul (permutationWeight h x σ)

end InhomogeneousModels.ConditionedSurvival
