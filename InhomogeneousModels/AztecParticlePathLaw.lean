module

public import InhomogeneousModels.AztecParticleHistoryLaw
public import InhomogeneousModels.DiscreteArrayProcess

                                                                    
                                                             
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InhomogeneousModels.AztecParticle
open AztecGeometry
attribute [local irreducible] particleRow rowEmbedding

private def legalizeRaw {N : ℕ} (z : RawArray N) : Array N :=
  if h : Legal z then ⟨z,h⟩ else packed N

theorem measurable_array_of_coordinates {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (f : Ω → Array N) (hf : ∀ q : Slot N, Measurable (fun ω => (f ω).val q.1 q.2)) :
    Measurable f := by
  have hr : Measurable (fun ω => (f ω).val) :=
    Measurable.of_eval (fun j => Measurable.of_eval (fun i => hf ⟨j,i⟩))
  have hl : Measurable (legalizeRaw (N := N)) := measurable_of_countable _
  have he : legalizeRaw ∘ (fun ω => (f ω).val) = f := by
    funext ω
    simp only [Function.comp_def,legalizeRaw,dite_eq_left (f ω).property]
  rw [← he]
  exact hl.comp hr

@[fun_prop] theorem measurable_markedArray (t N : ℕ) :
    Measurable (fun ω => markedArray ω t N) := by
  apply measurable_array_of_coordinates
  intro q
  exact (measurable_of_countable (fun d : DimerCover (t+q.1.val+1) =>
    (particleRow d ⟨q.1.val,by omega⟩).val q.2)).comp (measurable_markedCovers _)

def markedArrayPathLaw (a : Rates) (N : ℕ) : Measure (ℕ → Array N) :=
  (markFieldLaw a.atSite).map (fun ω t => markedArray ω t N)

theorem markedArrayPathLaw_probability (a : Rates) (ha : ∀ x, a.atSite x < 1) (N : ℕ) :
    IsProbabilityMeasure (markedArrayPathLaw a N) := by
  let := markFieldLaw_probability a.atSite (fun x => ⟨a.atSite_pos x,ha x⟩)
  unfold markedArrayPathLaw
  infer_instance

private theorem bernoulli_arrayDiscrete_succ (a : Rates) {N : ℕ} (s : ℕ) (x y : Array N) :
    arrayDiscrete a (fun _ => .bernoulli 1) s (s+1) x y =
      (DiscreteStep.bernoulli 1).arrayMass a x y := by
  unfold arrayDiscrete
  rw [Nat.add_sub_cancel_left]
  change (∑' z : Array N, delta x z * (DiscreteStep.bernoulli 1).arrayMass a z y) = _
  rw [tsum_eq_single x]
  · simp [delta]
  · intro z hz
    simp [delta,Ne.symm hz]

theorem unitBernoulli_admissible (a : Rates) (hB : BernoulliBound a 1) (_k : ℕ) :
    (DiscreteStep.bernoulli 1).admissible a := hB

theorem receiving_history_probability (a : Rates) (hB : BernoulliBound a 1)
    {N T : ℕ} (states : Fin (T+1) → Array N) :
    DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1) (unitBernoulli_admissible a hB) N
      {z | ∀ t, z t.val = states t} =
      if states 0 = packed N then ENNReal.ofReal (∏ t : Fin T,
        (DiscreteStep.bernoulli 1).arrayMass a (states t.castSucc) (states t.succ)) else 0 := by
  have h := DiscreteArrayProcess.finitePathMeasure_fdd a (fun _ => .bernoulli 1)
    (unitBernoulli_admissible a hB) N T (fun t => t.val) states (fun _ _ h => h)
  have hw : finiteHistoryWeight (arrayDiscrete a (fun _ => .bernoulli 1)) (packed N)
      (fun t : Fin (T+1) => t.val) states =
      delta (packed N) (states 0) * ∏ t : Fin T,
        (DiscreteStep.bernoulli 1).arrayMass a (states t.castSucc) (states t.succ) := by
    unfold finiteHistoryWeight
    simp only [Fin.val_zero,Fin.val_castSucc,Fin.val_succ,bernoulli_arrayDiscrete_succ]
    rfl
  rw [hw] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h]
  by_cases hzero : states 0 = packed N
  · simp [delta,hzero]
  · simp [delta,hzero,Ne.symm hzero]

theorem markedArray_prefix_law (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) (N T : ℕ) :
    (markFieldLaw a.atSite).map (fun ω (t : Fin (T+1)) => markedArray ω t.val N) =
      (DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1) (unitBernoulli_admissible a hB) N).map
        (fun z (t : Fin (T+1)) => z t.val) := by
  apply Measure.ext_of_singleton
  intro states
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have he₁ : (fun ω (t : Fin (T+1)) => markedArray ω t.val N) ⁻¹' {states} =
      {ω | ∀ t, markedArray ω t.val N = states t} := by ext ω; exact funext_iff
  have he₂ : (fun (z : ℕ → Array N) (t : Fin (T+1)) => z t.val) ⁻¹' {states} =
      {z | ∀ t, z t.val = states t} := by ext z; exact funext_iff
  rw [he₁,he₂,markedArray_history_probability a hB ha,receiving_history_probability a hB]

                                                                      
                                                         
theorem markedArrayPathLaw_eq_receiving (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) (N : ℕ) :
    markedArrayPathLaw a N =
      DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1) (unitBernoulli_admissible a hB) N := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℕ =>
    (DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1) (unitBernoulli_admissible a hB) N).map I.restrict)
  · intro I
    let T := I.sup id
    let project : (Fin (T+1) → Array N) → (I → Array N) :=
      fun z t => z ⟨t.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) t.property)⟩
    have h := congrArg (fun ν : Measure (Fin (T+1) → Array N) => ν.map project)
      (markedArray_prefix_law a hB ha N T)
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    change ((markFieldLaw a.atSite).map (fun ω t => markedArray ω t N)).map I.restrict = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simpa only [project,Function.comp_def,Finset.restrict_def] using h
  · intro I
    rfl

end InhomogeneousModels.AztecParticle
