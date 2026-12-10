module

public import InhomogeneousModels.HeightDualityMeasurableColumns
public import Mathlib.MeasureTheory.Constructions.Projective

/-! Realizations of the infinite-array law are determined by their
finite-depth and finite-time observations. -/
@[expose] public section

open Set MeasureTheory
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality

private def restrictArray {M N : ℕ} (h : M ≤ N) (z : Array N) : Array M :=
  ⟨fun n i => z.val (Fin.castLE h n) i,
    ⟨fun n => z.property.1 (Fin.castLE h n), fun n hn => z.property.2 n (hn.trans_le h)⟩⟩

private theorem restrictArray_truncate {M N : ℕ} (h : M ≤ N) (z : InfiniteArray) :
    restrictArray h (z.truncate N) = z.truncate M := by
  apply Subtype.ext
  funext n i
  rfl

/-- Simultaneous observation at a time and an array depth. -/
def arrayPathObservations {τ : Type*} (ω : τ → InfiniteArray) (q : τ × ℕ) : Array q.2 :=
  (ω q.1).truncate q.2

theorem measurable_arrayPathObservations {τ : Type*} : Measurable (@arrayPathObservations τ) :=
  Measurable.of_eval (fun q => (measurable_truncateArray q.2).comp (measurable_pi_apply q.1))

private theorem arrayPathSpace_eq_comap (τ : Type*) :
    (inferInstance : MeasurableSpace (τ → InfiniteArray)) =
      (inferInstance : MeasurableSpace (∀ q : τ × ℕ, Array q.2)).comap arrayPathObservations := by
  change (⨆ t : τ, (⨆ n : ℕ,
       MeasurableSpace.comap (fun z : InfiniteArray => z.truncate n) ⊤).comap
          (fun ω : τ → InfiniteArray => ω t)) =
    MeasurableSpace.comap arrayPathObservations
      (⨆ q : τ × ℕ, MeasurableSpace.comap
        (fun observations : ∀ q : τ × ℕ, Array q.2 => observations q) ⊤)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def, arrayPathObservations, iSup_prod]

/-- Full path measures agree once every ordered finite test at any
array depth has the same atoms. No separability of the time set is
assumed, so this covers both integer and continuous time. -/
theorem arrayPathMeasure_eq_of_depth_cylinders {τ : Type*} [LinearOrder τ] [Inhabited τ]
    (μ ν : Measure (τ → InfiniteArray)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (N m : ℕ) (times : Fin (m+1) → τ) (states : Fin (m+1) → Array N),
      Monotone times →
        μ {ω | ∀ i, (ω (times i)).truncate N = states i} =
          ν {ω | ∀ i, (ω (times i)).truncate N = states i}) : μ = ν := by
  have ha : Measurable (@arrayPathObservations τ) := measurable_arrayPathObservations
  have hm : μ.map arrayPathObservations = ν.map arrayPathObservations := by
    apply IsProjectiveLimit.unique (P := fun I : Finset (τ × ℕ) =>
      (ν.map arrayPathObservations).map I.restrict)
    · intro I
      let U := (I.image Prod.fst) ∪ {default}
      have hU : U.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨default,by simp [U]⟩)
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hU
      let e : Fin (m+1) ≃o U := U.orderIsoOfFin hm
      let T (i : Fin (m+1)) : τ := (e i).val
      have hT : Monotone T := fun i j hij => e.monotone hij
      let N := I.sup Prod.snd
      let D (ω : τ → InfiniteArray) (i : Fin (m+1)) := (ω (T i)).truncate N
      have hD : Measurable D := Measurable.of_eval (fun i =>
        (measurable_truncateArray N).comp (measurable_pi_apply (T i)))
      have hmap : μ.map D = ν.map D := by
        apply Measure.ext_of_singleton
        intro z
        rw [Measure.map_apply hD (measurableSet_singleton _),
          Measure.map_apply hD (measurableSet_singleton _)]
        have he : D ⁻¹' {z} = {ω | ∀ i, (ω (T i)).truncate N = z i} := by
          ext ω
          exact ⟨fun hw i => congrFun ((mem_preimage.mp (show ω ∈ D ⁻¹' {z} from hw)) : D ω = z) i,
            fun hw => funext hw⟩
        rw [he]
        exact h N m T z hT
      let C (z : Fin (m+1) → Array N) (q : I) : Array q.val.2 :=
        restrictArray (Finset.le_sup q.property)
          (z (e.symm ⟨q.val.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst q.property)⟩))
      have hC : Measurable C := measurable_of_countable C
      have he : I.restrict ∘ arrayPathObservations = C ∘ D := by
        funext ω q
        have hq : q.val.1 ∈ U :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst q.property)
        have ht : T (e.symm ⟨q.val.1,hq⟩) = q.val.1 :=
          congrArg Subtype.val (e.apply_symm_apply ⟨q.val.1,hq⟩)
        change (ω q.val.1).truncate q.val.2 =
          restrictArray (Finset.le_sup q.property) ((ω (T (e.symm ⟨q.val.1,hq⟩))).truncate N)
        rw [ht, restrictArray_truncate]
      change (μ.map arrayPathObservations).map I.restrict =
        (ν.map arrayPathObservations).map I.restrict
      simp only [Measure.map_map I.measurable_restrict ha,he]
      rw [
        ← Measure.map_map hC hD,← Measure.map_map hC hD,hmap]
    · exact fun _ => rfl
  apply Measure.ext
  intro s hs
  have he : MeasurableSet[(inferInstance : MeasurableSpace (∀ q : τ × ℕ, Array q.2)).comap
      arrayPathObservations] s := arrayPathSpace_eq_comap τ ▸ hs
  obtain ⟨v,hv,rfl⟩ := he
  rw [← Measure.map_apply ha hv,hm,Measure.map_apply ha hv]

end InhomogeneousModels.HeightDuality
