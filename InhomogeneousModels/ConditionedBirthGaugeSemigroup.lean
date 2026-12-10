module

public import InhomogeneousModels.ConditionedBirthGauge

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator NNReal
namespace InhomogeneousModels.ConditionedBirth

/-- Diagonal similarity and a scalar killing shift commute with the finite
matrix exponential, at every real time. -/
theorem finite_exp_gauge_shift {S : Type*} [Fintype S] [DecidableEq S]
    (h : S → ℝ) (hh : ∀ x, h x ≠ 0) (M : Matrix S S ℝ) (c t : ℝ) :
    NormedSpace.exp (t • (DetStructures.FiniteIntertwining.gaugeMatrix h M - c • 1)) =
      Real.exp (-t*c) • DetStructures.FiniteIntertwining.gaugeMatrix h (NormedSpace.exp (t • M)) := by
  have hs (v : ℝ) : NormedSpace.exp (v • (1 : Matrix S S ℝ)) =
      Real.exp v • (1 : Matrix S S ℝ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix S S ℝ) v).symm
  have he : t • (DetStructures.FiniteIntertwining.gaugeMatrix h M - c • 1) =
      (-t*c) • (1 : Matrix S S ℝ) + DetStructures.FiniteIntertwining.gaugeMatrix h (t • M) := by
    ext x y
    simp only [DetStructures.FiniteIntertwining.gaugeMatrix, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hc : Commute ((-t*c) • (1 : Matrix S S ℝ))
      (DetStructures.FiniteIntertwining.gaugeMatrix h (t • M)) :=
    (Commute.one_left _).smul_left _
  rw [he, NormedSpace.exp_add_of_commute hc, hs,
    ← DetStructures.FiniteIntertwining.gaugeMatrix_exp h hh,
    smul_mul_assoc, one_mul]

/-- Exponential form of the finite-box tilted generator identity. -/
theorem finiteGenerator_tilt_exp (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (B : ℕ) (t : ℝ) :
    NormedSpace.exp (t • finiteGenerator (tiltedFamily a γ hγ) B) =
      Real.exp (-t * ∑ i, γ i) • DetStructures.FiniteIntertwining.gaugeMatrix
        (fun x : DetStructures.KM.Chamber n B => potential a γ (DetStructures.KM.natConfig x))
        (NormedSpace.exp (t • finiteGenerator (fun _ : Fin n => a) B)) := by
  rw [finiteGenerator_tilt_gauge]
  exact finite_exp_gauge_shift _ (fun x => (potential_pos a hγ _).ne') _ _ _

/-- Exact finite truncation of the frozen independent killed clock series. -/
theorem killedMass_eq_finite_exp {n : ℕ} (b : Fin n → Rates) (B : ℕ) (t : ℝ)
    (x y : DetStructures.KM.Chamber n B) :
    killedMass b t (DetStructures.KM.chamberEmbed x) (DetStructures.KM.chamberEmbed y) =
      NormedSpace.exp (t • finiteGenerator b B) x y := by
  rw [killedMass, DetStructures.poissonEvolution_eq_finitePoissonFlow
    (clock b) (killedStep b) (chamberStep b B) DetStructures.KM.chamberEmbed
      (fun m => killed_power_eq_finite b B m),
    DetStructures.finitePoissonFlow_eq_exp_generator]
  rfl

/-- The finite killed semigroup gauge, with the full diagonal loss retained. -/
theorem killedMass_tilt_gauge_finite (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (B : ℕ) (t : ℝ)
    (x y : DetStructures.KM.Chamber n B) :
    killedMass (tiltedFamily a γ hγ) t (DetStructures.KM.chamberEmbed x) (DetStructures.KM.chamberEmbed y) =
      Real.exp (-t * ∑ i, γ i) *
        (potential a γ (DetStructures.KM.natConfig y) / potential a γ (DetStructures.KM.natConfig x)) *
        killedMass (fun _ : Fin n => a) t (DetStructures.KM.chamberEmbed x) (DetStructures.KM.chamberEmbed y) := by
  rw [killedMass_eq_finite_exp, killedMass_eq_finite_exp, finiteGenerator_tilt_exp]
  simp only [Matrix.smul_apply, smul_eq_mul, DetStructures.FiniteIntertwining.gaugeMatrix]
  ring

/-- The unbounded chamber identity follows from exact finite truncation for
fixed endpoints, rather than a formal passage through a divergent series. -/
theorem killedMass_tilt_gauge (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (t : ℝ) (x y : W n) :
    killedMass (tiltedFamily a γ hγ) t x y = Real.exp (-t * ∑ i, γ i) *
      (potential a γ y.val / potential a γ x.val) * killedMass (fun _ : Fin n => a) t x y := by
  let B := (∑ i, (x.val i + y.val i)) + 1
  have hbound (i : Fin n) : x.val i < B ∧ y.val i < B := by
    have hh := Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j+y.val j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  let X : DetStructures.KM.Chamber n B := ⟨fun i => ⟨x.val i, (hbound i).1⟩, fun _ _ hij => x.property hij⟩
  let Y : DetStructures.KM.Chamber n B := ⟨fun i => ⟨y.val i, (hbound i).2⟩, fun _ _ hij => y.property hij⟩
  exact killedMass_tilt_gauge_finite a γ hγ B t X Y

/-- The finite-time exponential factor is the inverse source eigenvalue
normalization of Lemma 6.2 and Proposition 6.3. -/
theorem multiplier_eq_inverse_c {n : ℕ} (γ : Fin n → ℝ) (t : ℝ≥0) :
    Real.exp (-(t : ℝ) * ∑ i, γ i) =
      ∏ i, (LevelTiltKind.pureBirth.eigenvalue t (γ i))⁻¹ := by
  simp only [LevelTiltKind.eigenvalue, ← Real.exp_neg, ← Real.exp_sum]
  congr 1
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]

/-- Exact probability of the endpoint and survival event under the actual
particle-specific continuous clocks. -/
theorem path_probability_gauge (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (t : ℝ≥0) (x y : W n) :
    (DetStructures.Path.pathMeasure (clock (tiltedFamily a γ hγ)) (scanStep (tiltedFamily a γ hγ))
      (scanStep_countingProbability (tiltedFamily a γ hγ)) x.val).real
        (DetStructures.Path.JointEvent StrictMono t y.val) =
      (∏ i, (LevelTiltKind.pureBirth.eigenvalue t (γ i))⁻¹) *
        (potential a γ y.val / potential a γ x.val) * killedMass (fun _ : Fin n => a) t x y := by
  rw [killedMass_eq_path_probability (tiltedFamily a γ hγ) (t : ℝ) t.property x y,
    killedMass_tilt_gauge, multiplier_eq_inverse_c]

end InhomogeneousModels.ConditionedBirth
