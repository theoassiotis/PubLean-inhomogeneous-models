module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable

                                                                      
                                                                         
                                                                           
                                                      

                                                                    
                                                                        
                                                                        
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace KM.Graphical.RandomMapComposition

/-- The endpoint distribution after an independent random map is the
countable mixture of its deterministic-start endpoint distributions. -/
theorem endpoint_mass {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure Ω) (X : Ω → S) (F : Ω → S → T)
    (hX : Measurable X) (hF : Measurable F) (hi : IndepFun X F μ) (y : T) :
    μ {ω | F ω (X ω) = y} =
      ∑' x : S, μ {ω | X ω = x} * μ {ω | F ω x = y} := by
  let A : S → Set Ω := fun x => {ω | X ω = x} ∩ {ω | F ω x = y}
  have hA (x : S) : MeasurableSet (A x) :=
    (hX (measurableSet_singleton x)).inter
      (((measurable_pi_apply x).comp hF) (measurableSet_singleton y))
  have hd : Pairwise (fun x z => Disjoint (A x) (A z)) := by
    intro x z hxz
    apply Set.disjoint_left.mpr
    intro ω hx hz
    exact hxz (hx.1.symm.trans hz.1)
  have he : {ω | F ω (X ω) = y} = ⋃ x, A x := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, A, mem_inter_iff]
    constructor
    · intro h
      exact ⟨X ω, rfl, h⟩
    · rintro ⟨x, hx, hf⟩
      simpa only [hx] using hf
  rw [he, measure_iUnion hd hA]
  apply tsum_congr
  intro x
  exact (hi.comp measurable_id (measurable_pi_apply x)).measure_inter_preimage_eq_mul
    {x} {y} (measurableSet_singleton x) (measurableSet_singleton y)

end KM.Graphical.RandomMapComposition
