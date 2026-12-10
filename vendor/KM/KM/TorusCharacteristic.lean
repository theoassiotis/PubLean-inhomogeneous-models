module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Fourier transforms of integer-valued random vectors on the torus. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace

namespace KM.TorusCharacteristic

variable {ι κ : Type*} [Fintype ι]

/-- The Laurent monomial with exponent vector x. -/
def monomial (z : ι → Circle) (x : ι → ℤ) : ℂ :=
  ∏ i, (z i : ℂ) ^ x i

@[simp] theorem norm_monomial (z : ι → Circle) (x : ι → ℤ) :
    ‖monomial z x‖ = 1 := by
  simp [monomial, norm_prod, norm_zpow]

theorem integrable_monomial (μ : Measure (ι → ℤ)) [IsFiniteMeasure μ]
    (z : ι → Circle) : Integrable (monomial z) μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_monomial z x).le)

/-- A finite-dimensional characteristic function in the paper's torus convention. -/
def transform (μ : Measure (ι → ℤ)) (z : ι → Circle) : ℂ :=
  ∫ x, monomial z x ∂μ

theorem transform_pmf (p : PMF (ι → ℤ)) (z : ι → Circle) :
    transform p.toMeasure z = ∑' x, (p x).toReal • monomial z x :=
  p.integral_eq_tsum _ (integrable_monomial _ _)

theorem norm_transform_le_one (μ : Measure (ι → ℤ)) [IsProbabilityMeasure μ]
    (z : ι → Circle) : ‖transform μ z‖ ≤ 1 := by
  exact (norm_integral_le_integral_norm _).trans (by simp)

private theorem transform_map_integerEmbedding (μ : Measure (ι → ℤ))
    (t : EuclideanSpace ℝ ι) :
    charFun (μ.map (fun x => WithLp.toLp 2 (fun i => (x i : ℝ)))) t =
      transform μ (fun i => Circle.exp (t i)) := by
  rw [charFun, integral_map (measurable_of_countable _).aemeasurable
     (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι =>
       Complex.exp (↑(⟪x, t⟫_ℝ) * Complex.I)) _)]
  unfold transform
  congr 1
  funext x
  simp only [monomial, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Torus characteristic functions determine finite measures on integer vectors. -/
theorem transform_injective {μ ν : Measure (ι → ℤ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : transform μ = transform ν) : μ = ν := by
  let f (x : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (x i : ℝ))
  have hf : MeasurableEmbedding f := by
    refine ⟨?_, measurable_of_countable _, fun s _ => (s.to_countable.image f).measurableSet⟩
    intro x y hxy
    funext i
    have e := congrArg (fun z : EuclideanSpace ℝ ι => z i) hxy
    change (x i : ℝ) = (y i : ℝ) at e
    exact_mod_cast e
  apply hf.map_injective
  apply Measure.ext_of_charFun
  funext t
  have hμ : charFun (μ.map f) t = transform μ (fun i => Circle.exp (t i)) :=
    transform_map_integerEmbedding μ t
  have hν : charFun (ν.map f) t = transform ν (fun i => Circle.exp (t i)) :=
    transform_map_integerEmbedding ν t
  rw [hμ, hν, h]

/-- Inserting units on the coordinates omitted by an embedding. -/
def pad (e : ι ↪ κ) (z : ι → Circle) : κ → Circle :=
  Function.extend e z (fun _ => 1)

omit [Fintype ι] in
@[simp] theorem pad_apply (e : ι ↪ κ) (z : ι → Circle) (i : ι) :
    pad e z (e i) = z i :=
  e.injective.extend_apply z _ i

omit [Fintype ι] in
@[simp] theorem pad_apply_of_not_mem (e : ι ↪ κ) (z : ι → Circle) {j : κ}
    (hj : j ∉ Set.range e) : pad e z j = 1 :=
  Function.extend_apply' _ _ _ hj

theorem transform_map_embedding [Fintype κ] (μ : Measure (κ → ℤ))
    (e : ι ↪ κ) (z : ι → Circle) :
    transform (μ.map (fun x i => x (e i))) z = transform μ (pad e z) := by
  classical
  unfold transform
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  congr 1
  funext x
  unfold monomial
  symm
  calc
    ∏ j, (pad e z j : ℂ) ^ x j =
        ∏ j ∈ Finset.univ.map e, (pad e z j : ℂ) ^ x j := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have : j ∉ Set.range e := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp [this]
    _ = ∏ i, (z i : ℂ) ^ x (e i) := by simp [Finset.prod_map]

theorem transform_add (μ ν : Measure (ι → ℤ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (z : ι → Circle) : transform (μ + ν) z = transform μ z + transform ν z :=
  integral_add_measure (integrable_monomial _ _) (integrable_monomial _ _)

theorem transform_smul (c : ℝ≥0∞) (μ : Measure (ι → ℤ)) (z : ι → Circle) :
    transform (c • μ) z = c.toReal • transform μ z :=
  integral_smul_measure _ _

/-- The transform of a product measure is a product of one-dimensional transforms. -/
theorem transform_pi (μ : Measure ℤ) [IsProbabilityMeasure μ] (z : ι → Circle) :
    transform (Measure.pi (fun _ : ι => μ)) z = ∏ i, ∫ x : ℤ, (z i : ℂ) ^ x ∂μ := by
  exact integral_fintype_prod_eq_prod _

end KM.TorusCharacteristic
