module

public import KM.GeneralGibbsHorizon
public import KM.DoobUnitPathChainFiniteHistory

/-! Actual global càdlàg paths for the conservative general Section 3 array.
The checked unit-segment chain samples full path segments, glues their actual
endpoints, and agrees with the killed-box limit on every closed horizon. The
generic proof pattern is the checked NaturalAlternatingHorizonGlobal module;
no process-law or stitching property is supplied as a source assumption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.GeneralGibbs
namespace GlobalConstruction

variable {L : Lattice} {A : Layout} {d : ℕ}

instance optionLegal_topologicalSpace : TopologicalSpace (Option (LegalState L A d)) := ⊥
instance optionLegal_discreteTopology : DiscreteTopology (Option (LegalState L A d)) := ⟨rfl⟩
instance optionLegal_measurableSpace : MeasurableSpace (Option (LegalState L A d)) := ⊤
instance optionLegal_measurableSingletonClass : MeasurableSingletonClass (Option (LegalState L A d)) :=
  ⟨fun _ => trivial⟩

def mapStates {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] (g : α → β) (f : PathSpace.Space α) : PathSpace.Space β :=
  ⟨g ∘ f.val, f.property.continuous_comp continuous_of_discreteTopology⟩

theorem measurable_mapStates {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) : Measurable (mapStates g) :=
  (Measurable.of_eval fun t => hg.comp (PathSpace.measurable_eval t)).subtype_mk

@[simp] theorem eval_mapStates {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] (g : α → β) (f : PathSpace.Space α) (t : ℝ) :
    PathSpace.eval t (mapStates g f) = g (PathSpace.eval t f) := rfl

def optionHorizon (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (T : ℝ≥0) (a : LegalState L A d) :
    Measure (DoobUnitPathChain.Segment (LegalState L A d)) :=
  (horizonLaw R hR T a).map (mapStates some)

theorem optionHorizon_probability (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (a : LegalState L A d) :
    IsProbabilityMeasure (optionHorizon R hR T a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mapStates
    (measurable_of_countable some)).aemeasurable).mpr (horizonLaw_probability R hR P T a)

theorem optionHorizon_ae_initial (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (a : LegalState L A d) :
    ∀ᵐ f ∂optionHorizon R hR T a, PathSpace.eval 0 f = some a := by
  rw [optionHorizon, ae_map_iff (measurable_mapStates (measurable_of_countable some)).aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [horizonLaw_ae_initial R hR P T a] with f hf
  simp only [eval_mapStates, hf]

theorem optionHorizon_ae_live (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (T : ℝ≥0) (a : LegalState L A d) :
    ∀ᵐ f ∂optionHorizon R hR T a, DoobUnitPathChain.LiveThrough T f := by
  rw [optionHorizon, ae_map_iff (measurable_mapStates (measurable_of_countable some)).aemeasurable
    (DoobUnitPathChain.measurableSet_liveThrough T T.2)]
  exact ae_of_all _ (fun _ _ _ _ => Option.some_ne_none _)

theorem minimalKernel_nonneg (R : Fin d → Rates) (t : ℝ) (a b : LegalState L A d) :
    0 ≤ minimalKernel R t a b := ENNReal.toReal_nonneg

theorem optionHorizon_fdd (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (x : LegalState L A d) (m : ℕ)
    (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (hT : u (Fin.last m) ≤ T)
    (a : Fin (m+1) → LegalState L A d) :
    optionHorizon R hR T x (DoobUnitPathChainFiniteHistory.cylinder u a) =
      ENNReal.ofReal (DetStructures.fdd (minimalKernel R) (DetStructures.delta x)
        (fun j => (u j : ℝ)) a) := by
  have he : mapStates some ⁻¹' DoobUnitPathChainFiniteHistory.cylinder u a =
      {f : PathSpace.Space (LegalState L A d) | (fun j => PathSpace.eval (u j : ℝ) f) = a} := by
    ext f
    simp only [mem_preimage, DoobUnitPathChainFiniteHistory.cylinder, mem_ofPred_eq,
      eval_mapStates, Option.some.injEq, funext_iff]
  rw [optionHorizon, Measure.map_apply (measurable_mapStates (measurable_of_countable some))
    (DoobUnitPathChainFiniteHistory.measurableSet_cylinder u a), he,
    horizonLaw_fdd R hR P T x u hu hT a, DetStructures.Path.fdd_delta,
    ENNReal.ofReal_mul (minimalKernel_nonneg R _ _ _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => minimalKernel_nonneg R _ _ _)]
  refine congrArg₂ (· * ·) (ofReal_minimalKernel R hR (u 0) (u 0).2 x (a 0)).symm ?_
  apply Finset.prod_congr rfl
  intro j hj
  exact (ofReal_minimalKernel R hR _
    (sub_nonneg.mpr (hu (Fin.castSucc_le_succ j))) _ _).symm

end GlobalConstruction
open GlobalConstruction
variable {L : Lattice} {A : Layout} {d : ℕ}

/-- Sample full actual unit paths conditional on the preceding endpoint and
glue them into an actual càdlàg path. The optional point is never visited. -/
def globalLaw (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (a : LegalState L A d) :
    Measure (PathSpace.Space (LegalState L A d)) :=
  (DoobUnitPathChain.pathLaw (optionHorizon R hR 1)
    (optionHorizon_probability R hR P 1) a).map (mapStates (fun z : Option (LegalState L A d) => z.getD a))

instance globalLaw_probability (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (a : LegalState L A d) :
    IsProbabilityMeasure (globalLaw R hR P a) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_mapStates (measurable_of_countable (fun z : Option (LegalState L A d) => z.getD a))).aemeasurable).mpr inferInstance

theorem globalLaw_ae_initial (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (a : LegalState L A d) :
    ∀ᵐ f ∂globalLaw R hR P a, PathSpace.eval 0 f = a := by
  rw [globalLaw, ae_map_iff (measurable_mapStates (measurable_of_countable
    (fun z : Option (LegalState L A d) => z.getD a))).aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [DoobUnitPathChain.ae_path_initial _ _
    (optionHorizon_ae_initial R hR P 1) a] with f hf
  simp only [eval_mapStates, hf, Option.getD_some]

/-- Full finite-dimensional distributions at arbitrary ordered nonnegative
times, with positive first times and repeated times allowed. -/
theorem globalLaw_fdd (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (x : LegalState L A d) {m : ℕ}
    (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (a : Fin (m+1) → LegalState L A d) :
    globalLaw R hR P x {f | (fun j => PathSpace.eval (u j : ℝ) f) = a} =
      ENNReal.ofReal (DetStructures.fdd (minimalKernel R) (DetStructures.delta x)
        (fun j => (u j : ℝ)) a) := by
  have hm : MeasurableSet {f : PathSpace.Space (LegalState L A d) |
      (fun j => PathSpace.eval (u j : ℝ) f) = a} :=
    measurableSet_eq_fun (Measurable.of_eval fun j => PathSpace.measurable_eval _) measurable_const
  rw [globalLaw, Measure.map_apply (measurable_mapStates
    (measurable_of_countable (fun z : Option (LegalState L A d) => z.getD x))) hm]
  have he : (DoobUnitPathChain.pathLaw (optionHorizon R hR 1)
      (optionHorizon_probability R hR P 1) x)
      (mapStates (fun z : Option (LegalState L A d) => z.getD x) ⁻¹' {f | (fun j => PathSpace.eval (u j : ℝ) f) = a}) =
      (DoobUnitPathChain.pathLaw (optionHorizon R hR 1)
        (optionHorizon_probability R hR P 1) x) (DoobUnitPathChainFiniteHistory.cylinder u a) := by
    apply measure_congr
    filter_upwards [DoobUnitPathChain.ae_path_live _ _ (optionHorizon_ae_initial R hR P 1)
      (optionHorizon_ae_live R hR 1) x] with f hf
    apply propext
    simp only [mem_preimage, mem_ofPred_eq, eval_mapStates,
      DoobUnitPathChainFiniteHistory.cylinder, funext_iff]
    apply forall_congr'
    intro j
    cases hz : PathSpace.eval (u j : ℝ) f with
    | none => exact (hf (u j) (u j).2 hz).elim
    | some z => simp
  rw [he]
  exact DoobUnitPathChainFiniteHistory.pathLaw_fdd (optionHorizon R hR)
    (optionHorizon_probability R hR P) (optionHorizon_ae_initial R hR P 1)
    (optionHorizon_ae_live R hR) (minimalKernel R) (fun _ _ _ _ => ENNReal.toReal_nonneg)
    (optionHorizon_fdd R hR P) x u hu a

/-- Literal source minimal-mass form of the actual global FDD. -/
theorem globalLaw_mass_product (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (x : LegalState L A d) {m : ℕ}
    (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (a : Fin (m+1) → LegalState L A d) :
    globalLaw R hR P x {f | (fun j => PathSpace.eval (u j : ℝ) f) = a} =
      minimalMass R (u 0) x (a 0) * ∏ j : Fin m,
        minimalMass R ((u j.succ : ℝ) - u j.castSucc) (a j.castSucc) (a j.succ) := by
  rw [globalLaw_fdd R hR P x u hu a, DetStructures.Path.fdd_delta,
    ENNReal.ofReal_mul (minimalKernel_nonneg R _ _ _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => minimalKernel_nonneg R _ _ _)]
  refine congrArg₂ (· * ·) (ofReal_minimalKernel R hR (u 0) (u 0).2 x (a 0)) ?_
  apply Finset.prod_congr rfl
  intro j hj
  exact ofReal_minimalKernel R hR _ (sub_nonneg.mpr (hu (Fin.castSucc_le_succ j))) _ _

theorem globalLaw_endpoint (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (a b : LegalState L A d) (t : ℝ≥0) :
    globalLaw R hR P a {f | PathSpace.eval (t : ℝ) f = b} = minimalMass R t a b := by
  have h := globalLaw_mass_product R hR P a (m := 0) (fun _ => t)
    (fun _ _ _ => le_rfl) (fun _ => b)
  have he : {f : PathSpace.Space (LegalState L A d) |
      (fun _ : Fin 1 => PathSpace.eval (t : ℝ) f) = (fun _ => b)} =
      {f | PathSpace.eval (t : ℝ) f = b} := by
    ext f
    constructor
    · intro hf
      exact congrFun hf 0
    · intro hf
      exact funext (fun _ => hf)
  change globalLaw R hR P a {f | (fun _ : Fin 1 => PathSpace.eval (t : ℝ) f) = (fun _ => b)} = _ at h
  rw [he] at h
  simpa only [Fin.prod_univ_zero, mul_one] using h

/-- The whole actual closed-horizon evaluation distribution. -/
def evaluateHorizon (T : ℝ≥0) (f : PathSpace.Space (LegalState L A d))
    (t : Set.Icc (0 : ℝ) (T : ℝ)) : LegalState L A d := PathSpace.eval t.val f

theorem measurable_evaluateHorizon (T : ℝ≥0) : Measurable (evaluateHorizon (L := L) (A := A) (d := d) T) :=
  Measurable.of_eval fun t => PathSpace.measurable_eval t.val

theorem globalLaw_map_evaluateHorizon (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (a : LegalState L A d) :
    (globalLaw R hR P a).map (evaluateHorizon T) =
      (horizonLaw R hR T a).map (evaluateHorizon T) := by
  let post (v : Set.Icc (0 : ℝ) (T : ℝ) → Option (LegalState L A d))
      (t : Set.Icc (0 : ℝ) (T : ℝ)) := (v t).getD a
  have hm : Measurable post := Measurable.of_eval fun _ =>
    (measurable_of_countable (fun z : Option (LegalState L A d) => z.getD a)).comp (measurable_pi_apply _)
  have he := congrArg (fun μ => μ.map post)
    (DoobUnitPathChainFiniteHistory.pathLaw_restriction_eq_horizon (optionHorizon R hR)
      (optionHorizon_probability R hR P) (optionHorizon_ae_initial R hR P 1)
      (optionHorizon_ae_live R hR) (minimalKernel R) (fun _ _ _ _ => ENNReal.toReal_nonneg)
      (optionHorizon_fdd R hR P) a T)
  rw [Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T),
    Measure.map_map hm (DoobUnitPathChain.restrictPath_measurable T)] at he
  rw [globalLaw, Measure.map_map (measurable_evaluateHorizon T)
    (measurable_mapStates (measurable_of_countable (fun z : Option (LegalState L A d) => z.getD a)))]
  rw [show evaluateHorizon T ∘ mapStates (fun z : Option (LegalState L A d) => z.getD a) =
      post ∘ DoobUnitPathChain.restrictPath T from rfl, he, optionHorizon,
    Measure.map_map (hm.comp (DoobUnitPathChain.restrictPath_measurable T))
      (measurable_mapStates (measurable_of_countable some))]
  rfl

theorem globalLaw_map_clampPath (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (a : LegalState L A d) :
    (globalLaw R hR P a).map (NaturalAlternatingHorizon.clampPath T) = horizonLaw R hR T a := by
  apply NaturalAlternatingHorizon.measure_eq_of_map_val_eq
  rw [Measure.map_map measurable_subtype_coe (NaturalAlternatingHorizon.clampPath_measurable T)]
  have h := congrArg (fun μ => μ.map (NaturalAlternatingHorizon.extendEval T))
    (globalLaw_map_evaluateHorizon R hR P T a)
  rw [Measure.map_map (NaturalAlternatingHorizon.extendEval_measurable T) (measurable_evaluateHorizon T),
    Measure.map_map (NaturalAlternatingHorizon.extendEval_measurable T) (measurable_evaluateHorizon T)] at h
  have hs := congrArg (fun μ : Measure (PathSpace.Space (LegalState L A d)) =>
      μ.map (Subtype.val : PathSpace.Space (LegalState L A d) → ℝ → LegalState L A d))
    (horizonLaw_restrict_consistent R hR P (le_refl T) a)
  rw [Measure.map_map measurable_subtype_coe (NaturalAlternatingHorizon.clampPath_measurable T)] at hs
  exact h.trans hs

#print axioms globalLaw_probability
#print axioms globalLaw_ae_initial
#print axioms globalLaw_fdd
#print axioms globalLaw_endpoint
#print axioms globalLaw_map_evaluateHorizon
#print axioms globalLaw_map_clampPath
end KM.GeneralGibbs
