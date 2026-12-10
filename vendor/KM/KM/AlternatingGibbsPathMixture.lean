module

public import KM.GibbsMarkovProjection
public import Mathlib.MeasureTheory.Measure.Sum

/-! Actual mixtures of the bounded alternating paths with arbitrary
Gibbs top-row initial distributions. The top-path laws are identified by
the checked Gibbs intertwining and the actual fixed-start FDDs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace KM.AlternatingGibbsPathMixture
open GibbsState GibbsMarkovProjection MultilevelGibbsTransfer

/-- Mix actual path probabilities using an explicit initial PMF. -/
def mix {α Ω : Type*} [MeasurableSpace Ω] (p : PMF α) (path : α → Measure Ω) : Measure Ω :=
  Measure.sum (fun a => p a • path a)

theorem mix_apply {α Ω : Type*} [MeasurableSpace Ω] (p : PMF α)
    (path : α → Measure Ω) {S : Set Ω} (hS : MeasurableSet S) :
    mix p path S = ∑' a, p a * path a S := by
  rw [mix, Measure.sum_apply _ hS]
  simp only [Measure.smul_apply, smul_eq_mul]

instance mix_probability {α Ω : Type*} [MeasurableSpace Ω] (p : PMF α)
    (path : α → Measure Ω) [∀ a, IsProbabilityMeasure (path a)] :
    IsProbabilityMeasure (mix p path) where
  measure_univ := by
    rw [mix_apply p path MeasurableSet.univ]
    simpa only [measure_univ,mul_one] using p.tsum_coe

theorem mix_pure {α Ω : Type*} [MeasurableSpace Ω] (a : α)
    (path : α → Measure Ω) : mix (PMF.pure a) path = path a := by
  ext S hS
  rw [mix_apply _ _ hS]
  simp [PMF.pure_apply, ite_mul]

theorem mix_ae {α Ω : Type*} [Countable α] [MeasurableSpace Ω] (p : PMF α)
    (path : α → Measure Ω) (P : Ω → Prop)
    (hP : ∀ a, p a ≠ 0 → ∀ᵐ ω ∂path a, P ω) :
    ∀ᵐ ω ∂mix p path, P ω := by
  rw [mix, Measure.ae_sum_iff]
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · exact Measure.ae_smul_measure (hP a ha) _

/-- The initial-law mixture lifts fixed-start process FDDs to the actual
path measure, with the same initial sum appearing in the source FDD. -/
theorem mix_fdd_mass {α Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (path : α → Measure Ω)
    (P : ℝ → α → α → ℝ) {m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (hmono : Monotone times) (v : Fin (m+1) → α) (eval : ℝ → Ω → α)
    (hm : ∀ t, Measurable (eval t))
    (hP : ∀ t, 0 ≤ t → ∀ a b, 0 ≤ P t a b ∧ P t a b ≤ 1)
    (hfdd : ∀ a, path a {ω | (fun j => eval (times j) ω) = v} =
      ENNReal.ofReal (DetStructures.fdd P (DetStructures.delta a)
        (fun j => (times j : ℝ)) v)) :
    mix p path {ω | (fun j => eval (times j) ω) = v} =
      ENNReal.ofReal (DetStructures.fdd P (fun a => (p a).toReal)
        (fun j => (times j : ℝ)) v) := by
  let C := ∏ j : Fin m, P ((times j.succ : ℝ) - times j.castSucc) (v j.castSucc) (v j.succ)
  have hC : 0 ≤ C := Finset.prod_nonneg fun j _ =>
    (hP _ (sub_nonneg.mpr (by exact_mod_cast hmono j.castSucc_le_succ)) _ _).1
  have ht (a : α) := hP (times 0) (times 0).2 a (v 0)
  have hnonneg (a : α) : 0 ≤ (p a).toReal * P (times 0) a (v 0) :=
    mul_nonneg ENNReal.toReal_nonneg (ht a).1
  have hs : Summable (fun a => (p a).toReal * P (times 0) a (v 0)) :=
    Summable.of_nonneg_of_le hnonneg
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (ht a).2)
      (pmf_real_hasSum p).summable
  have hobs : MeasurableSet {ω | (fun j => eval (times j) ω) = v} := by
    simp only [funext_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hm (times j) (measurableSet_singleton (v j))
  rw [mix_apply p path hobs]
  simp_rw [hfdd, DetStructures.Path.fdd_delta]
  change (∑' a, p a * ENNReal.ofReal (P (times 0) a (v 0) * C)) =
    ENNReal.ofReal ((∑' a, (p a).toReal * P (times 0) a (v 0)) * C)
  calc
    _ = ∑' a, ENNReal.ofReal ((p a).toReal * P (times 0) a (v 0)) *
          ENNReal.ofReal C := by
      apply tsum_congr
      intro a
      simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top a), ENNReal.ofReal_mul (ht a).1, mul_assoc]
    _ = _ := by rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hs,
      ← ENNReal.ofReal_mul (tsum_nonneg hnonneg)]

/-- Actual bounded two-direction alternating process below a top row drawn
from the specified original Gibbs distribution. -/
def originalLaw (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) :
    Measure (BoundedAlternating.Sample (2*n+1)) :=
  mix (originalStateLaw E.positive E.halfLine n top) (BoundedAlternating.pathLaw E)

/-- Actual bounded alternating paths below the dual Gibbs top row. -/
def dualLaw (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) :
    Measure (BoundedAlternating.Sample (2*n+2)) :=
  mix (dualStateLaw E.positive E.halfLine n top) (BoundedAlternating.pathLaw E)

def topLaw (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) : Measure (DoobPaths.Sample E n) :=
  mix top (DoobPaths.pathLaw E dual n)

instance originalLaw_probability (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) : IsProbabilityMeasure (originalLaw E n top) :=
  mix_probability _ _

instance dualLaw_probability (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) : IsProbabilityMeasure (dualLaw E n top) :=
  mix_probability _ _

instance topLaw_probability (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) : IsProbabilityMeasure (topLaw E dual n top) :=
  mix_probability _ _

theorem originalLaw_ae_admissible (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) :
    ∀ᵐ ω ∂originalLaw E n top, ∀ t : ℝ, Admissible (BoundedAlternating.process t ω) := by
  apply mix_ae
  intro a ha
  exact BoundedAlternating.pathLaw_ae_admissible E a
    (originalStateLaw_support_admissible E.positive E.halfLine n top a ha)

theorem dualLaw_ae_admissible (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) :
    ∀ᵐ ω ∂dualLaw E n top, ∀ t : ℝ, Admissible (BoundedAlternating.process t ω) := by
  apply mix_ae
  intro a ha
  exact BoundedAlternating.pathLaw_ae_admissible E a
    (dualStateLaw_support_admissible E.positive E.halfLine n top a ha)

theorem alternating_mix_fdd (E : BoundedPaths.Environment) {d m : ℕ}
    (p : PMF (State d)) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (v : Fin (m+1) → State d) :
    mix p (BoundedAlternating.pathLaw E) {ω | (fun j => BoundedAlternating.process (times j) ω) = v} =
      ENNReal.ofReal (DetStructures.fdd (BoundedAlternating.kernel E d)
        (fun a => (p a).toReal) (fun j => (times j : ℝ)) v) := by
  apply mix_fdd_mass p _ _ times hmono v _ BoundedAlternating.process_measurable
  · intro t ht a b
    let S := BoundedAlternating.kernel_stochasticSemigroup E d
    have hp : DetStructures.CountingProbability (BoundedAlternating.kernel E d t a) :=
      ⟨S.1 t ht a, S.2.1 t ht a⟩
    exact ⟨hp.1 b, DetStructures.countingProbability_le_one hp b⟩
  · intro a
    exact BoundedAlternating.pathLaw_fdd E a times hmono v

private theorem doob_countingProbability (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : Chamber E.rates.lattice (n+1)) :
    DetStructures.CountingProbability (DoobPaths.doobKernel E dual n t a) := by
  cases dual
  · exact ⟨(DoobTransform.original_stochasticSemigroup E n).1 t ht a,
      (DoobTransform.original_stochasticSemigroup E n).2.1 t ht a⟩
  · exact ⟨(DoobTransform.dual_stochasticSemigroup E n).1 t ht a,
      (DoobTransform.dual_stochasticSemigroup E n).2.1 t ht a⟩

theorem topLaw_fdd (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (v : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    topLaw E dual n top {ω | (fun j => DoobPaths.process (times j) ω) = v} =
      ENNReal.ofReal (DetStructures.fdd (DoobPaths.doobKernel E dual n)
        (fun a => (top a).toReal) (fun j => (times j : ℝ)) v) := by
  apply mix_fdd_mass top _ _ times hmono v _ (DoobPaths.process_measurable E n)
  · intro t ht a b
    have h := doob_countingProbability E dual n t ht a
    exact ⟨h.1 b, DetStructures.countingProbability_le_one h b⟩
  · intro a
    exact DoobPaths.pathLaw_fdd E dual n a times hmono v

theorem originalLaw_fdd (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    originalLaw E n top
      {ω | (fun j => originalProjection E n (BoundedAlternating.process (times j) ω)) = x} =
      topLaw E false n top {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  rw [topLaw_fdd E false n top times hmono x]
  apply projected_fdd_mass
    (originalLaw E n top)
    (fun ω j => BoundedAlternating.process (times j) ω)
    (Measurable.of_eval (fun j => BoundedAlternating.process_measurable (times j)))
    (fun a j => originalProjection E n (a j)) x
    (DetStructures.fdd (BoundedAlternating.kernel E (2*n+1))
      (fun a => (originalStateLaw E.positive E.halfLine n top a).toReal)
      (fun j => (times j : ℝ))) _
  · exact (DetStructures.MarkovFunctions.fdd_countingProbability _
      (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
        (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
      ⟨fun _ => ENNReal.toReal_nonneg, (pmf_real_hasSum _).summable, (pmf_real_hasSum _).tsum_eq⟩
      m _ (fun j => (times j).coe_nonneg) (fun i j hij => hmono hij)).1
  · exact fun a => alternating_mix_fdd E _ times hmono a
  · convert original_fdd_hasSum E n top m times hmono x using 1
    funext a
    split_ifs <;> rfl

theorem dualLaw_fdd (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    dualLaw E n top
      {ω | (fun j => dualProjection E n (BoundedAlternating.process (times j) ω)) = x} =
      topLaw E true n top {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  rw [topLaw_fdd E true n top times hmono x]
  apply projected_fdd_mass
    (dualLaw E n top)
    (fun ω j => BoundedAlternating.process (times j) ω)
    (Measurable.of_eval (fun j => BoundedAlternating.process_measurable (times j)))
    (fun a j => dualProjection E n (a j)) x
    (DetStructures.fdd (BoundedAlternating.kernel E (2*n+2))
      (fun a => (dualStateLaw E.positive E.halfLine n top a).toReal)
      (fun j => (times j : ℝ))) _
  · exact (DetStructures.MarkovFunctions.fdd_countingProbability _
      (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
        (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
      ⟨fun _ => ENNReal.toReal_nonneg, (pmf_real_hasSum _).summable, (pmf_real_hasSum _).tsum_eq⟩
      m _ (fun j => (times j).coe_nonneg) (fun i j hij => hmono hij)).1
  · exact fun a => alternating_mix_fdd E _ times hmono a
  · convert dual_fdd_hasSum E n top m times hmono x using 1
    funext a
    split_ifs <;> rfl

theorem topLaw_pure (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x : Chamber E.rates.lattice (n+1)) :
    topLaw E dual n (PMF.pure x) = DoobPaths.pathLaw E dual n x :=
  mix_pure _ _

end KM.AlternatingGibbsPathMixture
