module

public import InhomogeneousModels.ConditionedSurvivalAlgebra

/-! The finite adjacent-pair reduction in (103), on the actual independent
endpoint laws. -/
@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.ConditionedSurvival

theorem orderedProbability_eq_measure {n : ℕ} (P : Fin n → ℕ → ℕ → ℝ)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x))
    (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    orderedProbability P x σ = (endpointLaw P hp x σ).real {y | StrictMono y} := by
  have he : {y : Fin n → ℕ | StrictMono y} = ⋃ y : W n, ({y.val} : Set (Fin n → ℕ)) := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨z,hz⟩ => hz ▸ z.property⟩
  have hd : Pairwise fun y z : W n => Disjoint ({y.val} : Set (Fin n → ℕ)) {z.val} := by
    intro y z h
    apply Set.disjoint_singleton.mpr
    exact fun hv => h (Subtype.ext hv)
  rw [measureReal_def, he, measure_iUnion hd (fun _ => measurableSet_singleton _),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  apply tsum_congr
  intro y
  rw [endpointLaw_singleton, ENNReal.toReal_ofReal ((permutedMass_probability P hp x σ).1 y.val)]

/-- Selecting distinct coordinates from the independent endpoint law
preserves the product of the selected scalar laws. -/
theorem endpointLaw_map_embedding {n m : ℕ} (P : Fin n → ℕ → ℕ → ℝ)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x))
    (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (e : Fin m ↪ Fin n) :
    (endpointLaw P hp x σ).map (fun y i => y (e i)) =
      endpointLaw (fun i => P (e i)) (fun i => hp (e i)) (fun i => x (σ (e i))) 1 := by
  classical
  let μ (i : Fin n) := (DetStructures.Path.rowPMF (P i) (hp i) (x (σ i))).toMeasure
  have hprob (i : Fin n) : IsProbabilityMeasure (μ i) := by unfold μ; infer_instance
  unfold endpointLaw
  simp only [Equiv.Perm.one_apply]
  change (Measure.pi μ).map (fun y i => y (e i)) = Measure.pi (fun i => μ (e i))
  symm
  apply Measure.pi_eq (μ := fun i : Fin m => μ (e i))
  intro s hs
  have hm : Measurable (fun (y : Fin n → ℕ) (i : Fin m) => y (e i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (e i))
  let s' : Fin n → Set ℕ := Function.extend e s (fun _ => univ)
  have hset : (fun (y : Fin n → ℕ) (i : Fin m) => y (e i)) ⁻¹' (univ.pi s) = univ.pi s' := by
    ext y
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        rw [show s' (e i) = s i from e.injective.extend_apply s _ i]
        exact h i
      · rw [show s' j = univ from Function.extend_apply' _ _ _ hj]
        exact mem_univ _
    · intro h i
      simpa only [s', e.injective.extend_apply] using h (e i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hset, Measure.pi_pi]
  have hu : (Finset.univ : Finset (Fin m)).map e ⊆ (Finset.univ : Finset (Fin n)) :=
    Finset.subset_univ _
  rw [← Finset.prod_subset hu, Finset.prod_map]
  · apply Finset.prod_congr rfl
    intro i _
    rw [show s' (e i) = s i from e.injective.extend_apply s _ i]
  · intro j _ hj
    have hj' : j ∉ Set.range e := by
      rintro ⟨i,rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _,rfl⟩)
    rw [show s' j = univ from Function.extend_apply' _ _ _ hj', measure_univ]

/-- The union bound turns the one-time adjacent comparisons of (103)
into convergence for the whole strict row. -/
theorem measure_ordered_tendsto_one {τ : Type*} {l : Filter τ} {n : ℕ}
    (M : τ → Measure (Fin (n + 1) → ℕ)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hpair : ∀ i : Fin n, Tendsto (fun t => (M t).real {y | y i.succ ≤ y i.castSucc}) l (𝓝 0)) :
    Tendsto (fun t => (M t).real {y | StrictMono y}) l (𝓝 1) := by
  let good : Set (Fin (n + 1) → ℕ) := {y | StrictMono y}
  let bad (i : Fin n) : Set (Fin (n + 1) → ℕ) := {y | y i.succ ≤ y i.castSucc}
  have hgood : MeasurableSet good := (Set.to_countable _).measurableSet
  have hbad : goodᶜ = ⋃ i, bad i := by
    ext y
    simp [good,bad,Fin.strictMono_iff_lt_succ,not_forall,not_lt]
  have hb : Tendsto (fun t => (M t).real goodᶜ) l (𝓝 0) := by
    have hs : Tendsto (fun t => ∑ i : Fin n, (M t).real (bad i)) l (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ (fun i _ => hpair i))
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hs
    intro t
    rw [hbad]
    exact measureReal_iUnion_fintype_le bad
  have he (t : τ) : (M t).real good = 1 - (M t).real goodᶜ := by
    let _ := hM t
    rw [measureReal_compl hgood, probReal_univ, sub_sub_cancel]
  have hc : Tendsto (fun _ : τ => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  simpa only [show (fun t => (M t).real {y | StrictMono y}) =
    (fun t => 1 - (M t).real goodᶜ) from funext he, sub_zero] using hc.sub hb

end InhomogeneousModels.ConditionedSurvival
