module
public import KM.Graphical.FiniteGraphicalLaw

/-! Actual finite endpoint event partitions, including both box endpoints.
The support hypothesis is supplied by genuine finite-driver trapping in
applications. Finite measures justify every conversion to real masses. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace KM.Graphical.FiniteEndpointPartition
open InfiniteFlow FiniteGraphicalLaw

theorem event_eq_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℤ) (hXm : Measurable X) (C : ℕ)
    (hX : ∀ᵐ ω ∂μ, X ω ∈ box C) (p : ℤ → Prop) :
    μ {ω | p (X ω)}=
      ∑ j : Fin (2*C+1), if p (boxSite C j) then μ {ω | X ω=boxSite C j} else 0 := by
  let A : Fin (2*C+1) → Set Ω := fun j =>
    if p (boxSite C j) then {ω | X ω=boxSite C j} else ∅
  have he : {ω | p (X ω)} =ᵐ[μ] ⋃ j, A j := by
    filter_upwards [hX] with ω hω
    obtain ⟨j,hj⟩ := boxSite_surjective C hω
    apply propext
    constructor
    · intro hp
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      have hpj : p (boxSite C j) := hj ▸ hp
      simp only [A,ite_eq_left hpj,mem_ofPred_eq]
      exact hj.symm
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      by_cases hpk : p (boxSite C k)
      · have hx : X ω=boxSite C k := by simpa only [A,ite_eq_left hpk,mem_ofPred_eq] using hk
        exact hx ▸ hpk
      · simp only [A,ite_eq_right hpk,mem_empty_iff_false] at hk
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro ω hi hj
    by_cases hp : p (boxSite C i)
    · by_cases hq : p (boxSite C j)
      · have hi' : X ω=boxSite C i := by simpa only [A,ite_eq_left hp,mem_ofPred_eq] using hi
        have hj' : X ω=boxSite C j := by simpa only [A,ite_eq_left hq,mem_ofPred_eq] using hj
        exact hij (boxSite_injective C (hi'.symm.trans hj'))
      · simp only [A,ite_eq_right hq,mem_empty_iff_false] at hj
    · simp only [A,ite_eq_right hp,mem_empty_iff_false] at hi
  have hm (j : Fin (2*C+1)) : MeasurableSet (A j) := by
    by_cases hp : p (boxSite C j)
    · simp only [A,ite_eq_left hp]
      exact hXm (measurableSet_singleton _)
    · simp only [A,ite_eq_right hp]
      exact MeasurableSet.empty
  rw [measure_congr he,measure_iUnion hd hm,tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : p (boxSite C j) <;> simp only [A,hp,ite_true,ite_false,measure_empty]

theorem real_event_eq_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℤ) (hXm : Measurable X) (C : ℕ)
    (hX : ∀ᵐ ω ∂μ, X ω ∈ box C) (p : ℤ → Prop) :
    μ.real {ω | p (X ω)}=
      ∑ j : Fin (2*C+1), μ.real {ω | X ω=boxSite C j} * (if p (boxSite C j) then 1 else 0) := by
  rw [measureReal_def,event_eq_sum μ X hXm C hX p,
    ENNReal.toReal_sum (fun j _ => by split_ifs <;> finiteness)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : p (boxSite C j) <;> simp only [hp,ite_true,ite_false,mul_one,mul_zero,ENNReal.toReal_zero,measureReal_def]

end KM.Graphical.FiniteEndpointPartition
