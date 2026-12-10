module

public import InhomogeneousModels.BridgeScalarParametersAnalytic

/-! Every individual scalar factor and reciprocal is analytic on one
common source annulus. Consequently every finite subproduct assigned to
one time step has the same analytic window, not merely the total symbol. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeScalar

variable {A B T : ℕ}

def annulus (η : ℝ) : Set ℂ := {z | η < ‖z‖ ∧ ‖z‖ < η⁻¹}

/-- This statement quantifies over every original factor occurrence;
repeated parameter values are retained as separate occurrences. -/
theorem exists_model_annulus {c : ℝ} (hc : 0 < c) (hc3 : c < 1/3)
    {α : Fin A → ℝ} {β : Fin B → ℝ} {t : Fin T → ℝ} {H : Finset (Fin A)}
    (h : Bounds c α β t H) :
    ∃ η : ℝ, 0 < η ∧ η < 1-2*c ∧
      (∀ i, DifferentiableOn ℂ (linearFactor (α i)) (annulus η) ∧
        DifferentiableOn ℂ (fun z => (linearFactor (α i) z)⁻¹) (annulus η)) ∧
      (∀ i, DifferentiableOn ℂ (geometricFactor (β i)) (annulus η) ∧
        DifferentiableOn ℂ (fun z => (geometricFactor (β i) z)⁻¹) (annulus η)) ∧
      (∀ i, DifferentiableOn ℂ (exponentialFactor (t i)) (annulus η) ∧
        DifferentiableOn ℂ (fun z => (exponentialFactor (t i) z)⁻¹) (annulus η)) := by
  obtain ⟨η,hcη,hη,hh,hl,hb⟩ := exists_annulus_radius hc hc3 h
  have hηp := hc.trans hcη
  refine ⟨η,hηp,hη,?_,?_,?_⟩
  · intro i
    have hd := (differentiable_linearFactor (α i)).differentiableOn (s := annulus η)
    refine ⟨hd,hd.inv ?_⟩
    intro z hz
    by_cases hi : i∈H
    · rw [linearFactor_eq (α i) (high_positive hc hc3 h i hi).ne']
      exact mul_ne_zero (by exact_mod_cast (high_positive hc hc3 h i hi).ne')
        (highFactor_ne_zero (α i) η (high_positive hc hc3 h i hi)
          (alpha_lt_one hc hc3 h i) (hh i hi) z hz.1)
    · exact lowFactor_ne_zero (α i) η (h.1 i) (alpha_lt_one hc hc3 h i) hηp (hl i hi) z hz.2
  · intro i
    have hd : DifferentiableOn ℂ (fun z : ℂ => 1+(β i : ℂ)-(β i : ℂ)*z) (annulus η) := by
      fun_prop
    have hn : ∀ z ∈ annulus η, 1+(β i : ℂ)-(β i : ℂ)*z ≠ 0 := by
      intro z hz
      exact geometricDenom_ne_zero (β i) η (h.2.1 i) hηp (hb i) z hz.2
    refine ⟨hd.inv hn,?_⟩
    simpa only [geometricFactor,inv_inv] using hd
  · intro i
    have hd := (differentiable_exponentialFactor (t i)).differentiableOn (s := annulus η)
    exact ⟨hd,hd.inv (fun z _ => Complex.exp_ne_zero _)⟩

/-- A checked adapter for a time-step symbol that is any finite product
of the preceding factors. Reciprocals do not need nonvanishing assumptions
beyond the per-factor proofs. -/
theorem product_and_inverse_holomorphic {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (s : Set ℂ) (hf : ∀ i∈S, DifferentiableOn ℂ (f i) s ∧
      DifferentiableOn ℂ (fun z => (f i z)⁻¹) s) :
    DifferentiableOn ℂ (fun z => ∏ i∈S, f i z) s ∧
      DifferentiableOn ℂ (fun z => (∏ i∈S, f i z)⁻¹) s := by
  refine ⟨differentiableOn_finset_prod S f s (fun i hi => (hf i hi).1),?_⟩
  simpa only [Finset.prod_inv_distrib] using
    differentiableOn_finset_prod S (fun i z => (f i z)⁻¹) s (fun i hi => (hf i hi).2)

end InhomogeneousModels.BridgeScalar
