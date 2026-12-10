module

public import InhomogeneousModels.BridgeScalarParametersBounds

/-! Exact nonvanishing and holomorphy windows for the scalar factors of
Proposition13.17. High Bernoulli roots lie inside η; all remaining zeros
and geometric poles lie outside η⁻¹. Zero factors create no poles. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeScalar

variable {A B T : ℕ}

theorem norm_root (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ‖(1-(a : ℂ))/(a : ℂ)‖ = (1-a)/a := by
  rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real]
  simp [Real.norm_eq_abs,abs_of_pos ha,abs_of_pos (sub_pos.mpr ha1)]

theorem linearFactor_zero_iff (a : ℝ) (ha : a ≠ 0) (z : ℂ) :
    linearFactor a z = 0 ↔ z = -((1-(a : ℂ))/(a : ℂ)) := by
  rw [linearFactor_eq a ha,mul_eq_zero]
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp only [hn,false_or,highFactor,add_eq_zero_iff_eq_neg]

theorem highFactor_ne_zero (a η : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hr : (1-a)/a < η) (z : ℂ) (hz : η < ‖z‖) : highFactor a z ≠ 0 := by
  intro h
  have he : z = -((1-(a : ℂ))/(a : ℂ)) := (add_eq_zero_iff_eq_neg).mp h
  rw [he,norm_neg,norm_root a ha ha1] at hz
  linarith

theorem lowFactor_ne_zero (a η : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hη : 0 < η)
    (hr : a/(1-a) < η) (z : ℂ) (hz : ‖z‖ < η⁻¹) : linearFactor a z ≠ 0 := by
  by_cases h0 : a=0
  · simp [h0,linearFactor]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
  have hr' : η⁻¹ < (1-a)/a := by
    rw [inv_eq_one_div]
    apply (div_lt_div_iff₀ hη hap).2
    have hh := (div_lt_iff₀ (sub_pos.mpr ha1)).mp hr
    nlinarith
  intro he
  rw [(linearFactor_zero_iff a h0 z).mp he,norm_neg,norm_root a hap ha1] at hz
  linarith

theorem geometricDenom_ne_zero (b η : ℝ) (hb : 0 ≤ b) (hη : 0 < η)
    (hr : b/(1+b) < η) (z : ℂ) (hz : ‖z‖ < η⁻¹) :
    1+(b : ℂ)-(b : ℂ)*z ≠ 0 := by
  by_cases h0 : b=0
  · simp [h0]
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm h0)
  have hr' : η⁻¹ < (1+b)/b := by
    rw [inv_eq_one_div]
    apply (div_lt_div_iff₀ hη hbp).2
    have hh := (div_lt_iff₀ (by linarith : 0 < 1+b)).mp hr
    nlinarith
  intro he
  have hn : (b : ℂ) ≠ 0 := by exact_mod_cast h0
  have hz' : z = (1+(b : ℂ))/(b : ℂ) := by
    apply (eq_div_iff hn).2
    linear_combination -he
  have hn' : ‖(1+(b : ℂ))/(b : ℂ)‖ = (1+b)/b := by
    rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Complex.norm_real]
    simp [Real.norm_eq_abs,abs_of_pos hbp,abs_of_pos (by linarith : 0 < 1+b)]
  rw [hz',hn'] at hz
  linarith

theorem differentiableOn_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (s : Set ℂ) (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ S, f i z) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (differentiableOn_const (c := (1 : ℂ)) : DifferentiableOn ℂ _ s)
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem differentiable_linearFactor (a : ℝ) : Differentiable ℂ (linearFactor a) := by
  unfold linearFactor
  fun_prop

theorem differentiable_highFactor (a : ℝ) : Differentiable ℂ (highFactor a) := by
  unfold highFactor
  fun_prop

theorem differentiable_exponentialFactor (t : ℝ) : Differentiable ℂ (exponentialFactor t) := by
  unfold exponentialFactor
  fun_prop

/-- The exact source analytic factor conditions, with a stronger explicit
annulus witness. Both S+ and its reciprocal are analytic inside η⁻¹;
both S− and its reciprocal are analytic outside η. -/
theorem factor_holomorphy {c : ℝ} (hc : 0 < c) (hc3 : c < 1/3)
    {α : Fin A → ℝ} {β : Fin B → ℝ} {t : Fin T → ℝ} {H : Finset (Fin A)}
    (h : Bounds c α β t H) :
    ∃ η : ℝ, c < η ∧ η < 1-2*c ∧
      DifferentiableOn ℂ (plusFactor α β t H) {z | ‖z‖ < η⁻¹} ∧
      DifferentiableOn ℂ (fun z => (plusFactor α β t H z)⁻¹) {z | ‖z‖ < η⁻¹} ∧
      DifferentiableOn ℂ (minusFactor α H) {z | η < ‖z‖} ∧
      DifferentiableOn ℂ (fun z => (minusFactor α H z)⁻¹) {z | η < ‖z‖} := by
  obtain ⟨η,hcη,hη,hh,hl,hb⟩ := exists_annulus_radius hc hc3 h
  have hηp : 0 < η := hc.trans hcη
  let inside : Set ℂ := {z | ‖z‖ < η⁻¹}
  let outside : Set ℂ := {z | η < ‖z‖}
  have hdg (i : Fin B) : DifferentiableOn ℂ (geometricFactor (β i)) inside := by
    unfold geometricFactor
    apply DifferentiableOn.inv
    · apply Differentiable.differentiableOn
      fun_prop
    · intro z hz
      exact geometricDenom_ne_zero (β i) η (h.2.1 i) hηp (hb i) z hz
  have hdp : DifferentiableOn ℂ (plusFactor α β t H) inside := by
    unfold plusFactor
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul
      · apply DifferentiableOn.mul
        · exact (differentiableOn_const (c := ∏ i ∈ H, (α i : ℂ)) :
            DifferentiableOn ℂ (fun _ : ℂ => ∏ i ∈ H, (α i : ℂ)) inside)
        · exact differentiableOn_finset_prod _ _ inside
            (fun i _ => (differentiable_linearFactor _).differentiableOn)
      · exact differentiableOn_finset_prod _ _ inside (fun i _ => hdg i)
    · exact differentiableOn_finset_prod _ _ inside
        (fun i _ => (differentiable_exponentialFactor _).differentiableOn)
  have hnp : ∀ z ∈ inside, plusFactor α β t H z ≠ 0 := by
    intro z hz
    unfold plusFactor
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · exact Finset.prod_ne_zero_iff.mpr (fun i hi => by
            exact_mod_cast (high_positive hc hc3 h i hi).ne')
        · exact Finset.prod_ne_zero_iff.mpr (fun i hi =>
            lowFactor_ne_zero (α i) η (h.1 i) (alpha_lt_one hc hc3 h i) hηp
              (hl i (by simpa using hi)) z hz)
      · exact Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero
          (geometricDenom_ne_zero (β i) η (h.2.1 i) hηp (hb i) z hz))
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero _)
  have hdm : DifferentiableOn ℂ (minusFactor α H) outside :=
    differentiableOn_finset_prod _ _ outside (fun i _ => (differentiable_highFactor _).differentiableOn)
  have hnm : ∀ z ∈ outside, minusFactor α H z ≠ 0 := by
    intro z hz
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => highFactor_ne_zero (α i) η
      (high_positive hc hc3 h i hi) (alpha_lt_one hc hc3 h i) (hh i hi) z hz)
  exact ⟨η,hcη,hη,hdp,hdp.inv hnp,hdm,hdm.inv hnm⟩

end InhomogeneousModels.BridgeScalar
