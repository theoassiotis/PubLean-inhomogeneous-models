module

public import InhomogeneousModels.ConditionedBirthGaugeSemigroup

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator NNReal
namespace InhomogeneousModels.ConditionedBirth

                                                                            
                                                                                  
theorem finiteGenerator_base_eq_reference (a : Rates) (n B : ℕ) :
    finiteGenerator (fun _ : Fin n => a) B =
      DetStructures.KM.chamberGenerator a.toDetEnvironment n B := by
  ext x y
  rw [finiteGenerator_apply]
  have hd : (DetStructures.delta (DetStructures.KM.natConfig x) (DetStructures.KM.natConfig y) : ℝ) =
      if x = y then 1 else 0 := by simp only [DetStructures.delta, natConfig_eq_iff]
  change rawGenerator (fun _ : Fin n => a) (DetStructures.KM.natConfig x) (DetStructures.KM.natConfig y) =
    DetStructures.KM.jointClock a.toDetEnvironment n *
      (DetStructures.KM.scanStep a.toDetEnvironment (DetStructures.KM.natConfig x) (DetStructures.KM.natConfig y) -
        (if x = y then 1 else 0))
  rw [← hd, DetStructures.KM.scan_generator]
  simp only [rawGenerator, Rates.toDetEnvironment, delta, DetStructures.delta]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hj : DetStructures.KM.rowJump (DetStructures.KM.natConfig x) i = DetStructures.KM.natConfig y <;>
    by_cases he : DetStructures.KM.natConfig x = DetStructures.KM.natConfig y <;> simp [hj, he]

theorem killedMass_base_eq_reference_finite (a : Rates) (n B : ℕ) (t : ℝ)
    (x y : DetStructures.KM.Chamber n B) :
    killedMass (fun _ : Fin n => a) t (DetStructures.KM.chamberEmbed x) (DetStructures.KM.chamberEmbed y) =
      DetStructures.KM.killedKernel a.toDetEnvironment n t
        (DetStructures.KM.chamberEmbed x) (DetStructures.KM.chamberEmbed y) := by
  rw [killedMass_eq_finite_exp, DetStructures.KM.killed_eq_finitePoissonFlow,
    DetStructures.finitePoissonFlow_eq_exp_generator, finiteGenerator_base_eq_reference]
  rfl

theorem killedMass_base_eq_reference (a : Rates) {n : ℕ} (t : ℝ) (x y : W n) :
    killedMass (fun _ : Fin n => a) t x y =
      DetStructures.KM.killedKernel a.toDetEnvironment n t x y := by
  let B := (∑ i, (x.val i + y.val i)) + 1
  have hbound (i : Fin n) : x.val i < B ∧ y.val i < B := by
    have hh := Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j+y.val j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  let X : DetStructures.KM.Chamber n B := ⟨fun i => ⟨x.val i, (hbound i).1⟩, fun _ _ hij => x.property hij⟩
  let Y : DetStructures.KM.Chamber n B := ⟨fun i => ⟨y.val i, (hbound i).2⟩, fun _ _ hij => y.property hij⟩
  exact killedMass_base_eq_reference_finite a n B t X Y

                                                                           
                                                                                
theorem killedMass_base_eq_birthKilledMinor (a : Rates) {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    killedMass (fun _ : Fin n => a) t x y = birthKilledMinor a t x y := by
  rw [killedMass_base_eq_reference, DetStructures.KM.killed_eq_karlinMcGregor,
    detKarlinMcGregor_eq_birthKilledMinor a t ht]

/-- Section 8's finite-time killed determinant, with the inverse source
normalization required by Proposition 6.3. -/
theorem killedMass_tilt_eq_det (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (t : ℝ≥0) (x y : W n) :
    killedMass (tiltedFamily a γ hγ) t x y =
      (∏ i, (LevelTiltKind.pureBirth.eigenvalue t (γ i))⁻¹) *
        (potential a γ y.val / potential a γ x.val) *
        (Matrix.of (fun i j : Fin n => birthMass a t (x.val i) (y.val j))).det := by
  rw [killedMass_tilt_gauge, multiplier_eq_inverse_c,
    killedMass_base_eq_birthKilledMinor a t t.property]
  rfl

/-- The exact real-time endpoint-and-no-collision probability in Theorem
2.28's pure-birth branch, before the infinite-survival conditioning step. -/
theorem path_probability_eq_det (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (t : ℝ≥0) (x y : W n) :
    (DetStructures.Path.pathMeasure (clock (tiltedFamily a γ hγ)) (scanStep (tiltedFamily a γ hγ))
      (scanStep_countingProbability (tiltedFamily a γ hγ)) x.val).real
        (DetStructures.Path.JointEvent StrictMono t y.val) =
      (∏ i, (LevelTiltKind.pureBirth.eigenvalue t (γ i))⁻¹) *
        (potential a γ y.val / potential a γ x.val) *
        (Matrix.of (fun i j : Fin n => birthMass a t (x.val i) (y.val j))).det := by
  rw [killedMass_eq_path_probability (tiltedFamily a γ hγ) (t : ℝ) t.property x y,
    killedMass_tilt_eq_det]

/-- The potential is the literal product of the source's p-polynomials at
its pure-birth nodes λᵢ=-γᵢ. -/
theorem potential_coe_eq_prod_p (a : Rates) {n : ℕ} (γ : Fin n → ℝ) (x : Fin n → ℕ) :
    (potential a γ x : ℂ) = ∏ i, p a (x i) (-(γ i : ℂ)) := by
  unfold potential
  push_cast
  simp only [levelEigenfunction_coe_eq_p, LevelTiltKind.node, Complex.ofReal_neg]

                                                                          
theorem killedMass_tilt_eq_rowMinor {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (t : ℝ≥0) (x y : W n) :
    (killedMass (tiltedFamily a γ hγ) t x y : ℂ) =
      ((∏ i, (LevelTiltKind.pureBirth.eigenvalue t (γ i))⁻¹) : ℝ) *
        (potential a γ y.val / potential a γ x.val) * rowMinor a C (birthSymbol t) x y := by
  rw [killedMass_tilt_gauge, multiplier_eq_inverse_c, killedMass_base_eq_reference,
    DetStructures.KM.killed_eq_karlinMcGregor]
  push_cast
  rw [detKarlinMcGregor_eq_rowMinor hR hC t x y]

end InhomogeneousModels.ConditionedBirth
