module

public import InhomogeneousModels.BridgeBottomPathLimitLaw
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Finite inclusion determinants determine the limiting occupation law.
The proof uses inclusion–exclusion on finite Boolean cylinders. -/
@[expose] public section

noncomputable section
open MeasureTheory Set
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.FiniteConfiguration

variable {ι : Type*} [Countable ι]

private theorem pattern_mass_eq [DecidableEq ι] (μ ν : ProbabilityMeasure (Config ι))
    (h : ∀ S : Finset ι, ((μ : Measure (Config ι)) (inclusion S)).toReal =
      ((ν : Measure (Config ι)) (inclusion S)).toReal) (S F : Finset ι) :
    ((μ : Measure (Config ι)) (pattern S F)).toReal = ((ν : Measure (Config ι)) (pattern S F)).toReal := by
  induction F using Finset.induction_on generalizing S with
  | empty => simpa only [pattern_empty] using h S
  | insert x F _ ih => rw [pattern_mass_insert,pattern_mass_insert,ih S,ih (insert x S)]

/-- A Boolean configuration law is characterized by finite inclusion events. -/
theorem measure_eq_of_inclusion (μ ν : ProbabilityMeasure (Config ι))
    (h : ∀ S : Finset ι, ((μ : Measure (Config ι)) (inclusion S)).toReal =
      ((ν : Measure (Config ι)) (inclusion S)).toReal) : μ = ν := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (measurableCylinders (fun _ : ι => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro E hE
  obtain ⟨I,U,hU,rfl⟩ := (mem_measurableCylinders E).mp hE
  have hrestrict : Measurable (I.restrict : Config ι → (I → Bool)) := Finset.measurable_restrict I
  have hmap : (μ : Measure (Config ι)).map I.restrict = (ν : Measure (Config ι)).map I.restrict := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply hrestrict (measurableSet_singleton a),
      Measure.map_apply hrestrict (measurableSet_singleton a)]
    let S := I.filter (fun x => ∃ hx : x ∈ I, a ⟨x,hx⟩ = true)
    let F := I.filter (fun x => ∃ hx : x ∈ I, a ⟨x,hx⟩ = false)
    have he : (I.restrict : Config ι → (I → Bool)) ⁻¹' {a} = pattern S F := by
      ext η
      change (I.restrict η = a) ↔ (∀ x ∈ S, η x = true) ∧ ∀ x ∈ F, η x = false
      constructor
      · intro hm
        constructor
        · intro x hx
          obtain ⟨hxI,ha⟩ := (Finset.mem_filter.mp hx).2
          exact (congrFun hm ⟨x,hxI⟩).trans ha
        · intro x hx
          obtain ⟨hxI,ha⟩ := (Finset.mem_filter.mp hx).2
          exact (congrFun hm ⟨x,hxI⟩).trans ha
      · rintro ⟨hS,hF⟩
        funext x
        change η x.val = a x
        cases he : a x with
        | false => exact hF x.val (Finset.mem_filter.mpr ⟨x.property,x.property,he⟩)
        | true => exact hS x.val (Finset.mem_filter.mpr ⟨x.property,x.property,he⟩)
    rw [he]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (pattern_mass_eq μ ν h S F)
  change (μ : Measure (Config ι)) (I.restrict ⁻¹' U) = (ν : Measure (Config ι)) (I.restrict ⁻¹' U)
  rw [← Measure.map_apply hrestrict hU, hmap, Measure.map_apply hrestrict hU]

end InhomogeneousModels.FiniteConfiguration

namespace InhomogeneousModels.BridgeScalar

open FiniteConfiguration

/-- The limiting bridge law is determined by its prescribed kernel minors. -/
theorem occupationLaw_eq_of_kernel {m : ℕ} (μ ν : ProbabilityMeasure (Occupation m))
    (K : Sites m → Sites m → ℂ)
    (hμ : ∀ S : Finset (Sites m),
      (((μ : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet K S)
    (hν : ∀ S : Finset (Sites m),
      (((ν : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet K S) : μ = ν := by
  apply measure_eq_of_inclusion
  intro S
  exact Complex.ofReal_injective ((hμ S).trans (hν S).symm)

end InhomogeneousModels.BridgeScalar
