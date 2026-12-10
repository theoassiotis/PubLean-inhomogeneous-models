module

public import InhomogeneousModels.ConditionedDiscreteProbability
public import DetStructures.Path.Continuous.FDD.Algebra

/-! The independent row path law is literally the product of the scalar
particle path laws. This identifies the Markov-row realization with independent
whole trajectories, before any killing or determinant argument. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace InhomogeneousModels.ConditionedDiscrete

private theorem matrixPower_ofReal_succ {S : Type*} (p : S → S → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (t : ℕ) (x y : S) :
    ENNReal.ofReal (DetStructures.matrixPower p (t+1) x y)=
      ∑' z, ENNReal.ofReal (p x z) * ENNReal.ofReal (DetStructures.matrixPower p t z y) := by
  have hpow (z : S) := DetStructures.matrixPower_countingProbability hp t z
  have hn (z : S) : 0≤p x z * DetStructures.matrixPower p t z y := mul_nonneg ((hp x).1 z) ((hpow z).1 y)
  have hs : Summable (fun z => p x z * DetStructures.matrixPower p t z y) :=
    Summable.of_nonneg_of_le hn (fun z => mul_le_of_le_one_right ((hp x).1 z)
      (DetStructures.countingProbability_le_one (hpow z) y)) (hp x).2.1
  simp only [DetStructures.matrixPower]
  rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact tsum_congr (fun z => ENNReal.ofReal_mul ((hp x).1 z))

/-- Powers of the genuine independent row law factor into the scalar powers. -/
theorem independentPower_ofReal (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : KilledDiscrete.Config n) :
    ENNReal.ofReal (DetStructures.matrixPower (independentMass a kind γ hγ) t x y)=
      ∏ i, ENNReal.ofReal (DetStructures.matrixPower (scalar a kind (γ i) (hγ i)) t (x i) (y i)) := by
  induction t generalizing x with
  | zero =>
    by_cases he : x=y
    · subst y
      simp [DetStructures.matrixPower,DetStructures.delta]
    · obtain ⟨i,hi⟩ : ∃ i, x i≠y i := by
        by_contra hn
        exact he (funext (fun i => Classical.not_not.mp (not_exists.mp hn i)))
      simp only [DetStructures.matrixPower,DetStructures.delta,ite_eq_right he,ENNReal.ofReal_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | succ t ih =>
    rw [matrixPower_ofReal_succ _ (independentMass_probability a kind γ hγ hp)]
    simp_rw [ih]
    have he (z : KilledDiscrete.Config n) :
        ENNReal.ofReal (independentMass a kind γ hγ x z) *
          (∏ i, ENNReal.ofReal (DetStructures.matrixPower (scalar a kind (γ i) (hγ i)) t (z i) (y i))) =
        ∏ i, ENNReal.ofReal (scalar a kind (γ i) (hγ i) (x i) (z i)) *
          ENNReal.ofReal (DetStructures.matrixPower (scalar a kind (γ i) (hγ i)) t (z i) (y i)) := by
      rw [independentMass,ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i (x i)).1 (z i)),
        Finset.prod_mul_distrib]
    simp_rw [he]
    calc
      _ = ∏ i, ∑' k, ENNReal.ofReal (scalar a kind (γ i) (hγ i) (x i) k) *
          ENNReal.ofReal (DetStructures.matrixPower (scalar a kind (γ i) (hγ i)) t k (y i)) :=
        DetStructures.Path.ContinuousFDD.tsum_fin_prod _
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        exact (matrixPower_ofReal_succ _ (hp i) t (x i) (y i)).symm

/-- Independent complete particle trajectories. -/
def particlePathProduct (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : KilledDiscrete.Config n) : Measure (Fin n → ℕ → ℕ) :=
  Measure.pi (fun i => DetStructures.Path.trajectoryMeasure (scalar a kind (γ i) (hγ i)) (hp i) (x i))

instance particlePathProduct_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : KilledDiscrete.Config n) : IsProbabilityMeasure (particlePathProduct a kind γ hγ hp x) := by
  unfold particlePathProduct
  infer_instance

/-- Rearrange independent particle paths into successive particle rows. -/
def pathRows {n : ℕ} (ω : Fin n → ℕ → ℕ) : ℕ → KilledDiscrete.Config n := fun t i => ω i t

theorem measurable_pathRows (n : ℕ) : Measurable (@pathRows n) := by
  exact Measurable.of_eval (fun t => Measurable.of_eval (fun i =>
    (measurable_pi_apply t).comp (measurable_pi_apply i)))

/-- Equality of actual path measures, so independence is established at the
whole-path level rather than postulated through one-time marginals. -/
theorem particlePathProduct_map (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : KilledDiscrete.Config n) :
    (particlePathProduct a kind γ hγ hp x).map pathRows =
      DetStructures.Path.trajectoryMeasure (independentMass a kind γ hγ)
        (independentMass_probability a kind γ hγ hp) x := by
  apply DiscreteArrayProcess.pathMeasure_ext
  intro m times htimes states
  have hE : MeasurableSet {ω : ℕ → KilledDiscrete.Config n | (fun j => ω (times j))=states} :=
    measurableSet_eq_fun (Measurable.of_eval fun _ => measurable_pi_apply _) measurable_const
  rw [Measure.map_apply (measurable_pathRows n) hE]
  have he : pathRows ⁻¹' {ω : ℕ → KilledDiscrete.Config n | (fun j => ω (times j))=states} =
      Set.univ.pi (fun i : Fin n => {ω : ℕ → ℕ | (fun j => ω (times j))=fun j => states j i}) := by
    ext ω
    simp only [mem_preimage,mem_ofPred_eq,mem_univ_pi,pathRows,funext_iff]
    exact forall_comm
  rw [he,particlePathProduct,Measure.pi_pi]
  have hs (i : Fin n) : {ω : ℕ → ℕ | (fun j => ω (times j))=fun j => states j i} =
      DetStructures.Path.FDDEvent times (fun j => states j i) := by
    ext ω
    exact funext_iff
  have hr : {ω : ℕ → KilledDiscrete.Config n | (fun j => ω (times j))=states} =
      DetStructures.Path.FDDEvent times states := by
    ext ω
    exact funext_iff
  simp_rw [hs,hr]
  simp_rw [DetStructures.Path.trajectoryMeasure_fdd_ofReal _ _ _ times htimes]
  simp_rw [independentPower_ofReal a kind γ hγ hp]
  rw [Finset.prod_mul_distrib,Finset.prod_comm]

end InhomogeneousModels.ConditionedDiscrete
