module

public import InhomogeneousModels.HeightDualityDiscretePathSupport

/-! Proposition2.43, geometric branch: the old lower-right cap deterministically
preserves every initially packed tail, hence all integer-time IA* support. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace InhomogeneousModels.HeightDualityDiscretePath
open HeightDuality

/-- A supported literal geometric slot never crosses its old blocking cap. -/
theorem geometric_old_cap {N : ℕ} (b : ℕ → Rates) (β : ℝ) (x y : Array N)
    (h : LevelDiscreteArray.mass b (.geometric β) x y ≠ 0) (q : Slot N) (stop : ℕ)
    (hcap : lowerRight x.val q = some stop) : y.val q.1 q.2 ≤ stop := by
  have hp : (∏ q : Slot N, geometricSlotMass (b q.1.val) β x.val y.val q) ≠ 0 := h
  have hq := (Finset.prod_ne_zero_iff.mp hp) q (Finset.mem_univ q)
  by_contra hn
  have hlt : stop < y.val q.1 q.2 := Nat.lt_of_not_ge hn
  exact hq (by simp [geometricSlotMass,hcap,not_lt.mpr hlt.le,hlt.ne'])

/-- Geometric updates with every supported finite prefix preserve IA* for any
initial source-stable array. No rate or jump-size restriction is added. -/
theorem stable_geometric_step (b : ℕ → Rates) (β : ℝ) (x y : InfiniteArray)
    (hx : Stable x) (hstep : OneStepSupport b (.geometric β) x y) : Stable y := by
  intro i hi
  obtain ⟨N,hN⟩ := hx i hi
  refine ⟨max (N+1) (i+1),fun n hin hn => ?_⟩
  have hin' : i < n := by have := (le_max_right (N+1) (i+1)).trans hn; omega
  have hprev : N ≤ n-1 := by have := (le_max_left (N+1) (i+1)).trans hn; omega
  have he := hN (n-1) (by omega) hprev
  let q : Slot (n+1) := ⟨⟨n,by omega⟩,⟨i,by change i < n+1; omega⟩⟩
  have hcap : lowerRight (x.truncate (n+1)).val q = some i := by
    simp only [lowerRight,q,Fin.val_mk,hin',dite_true,InfiniteArray.truncate,truncateRaw]
    exact congrArg some he
  have hupper := geometric_old_cap b β (x.truncate (n+1)) (y.truncate (n+1)) (hstep (n+1)) q i hcap
  have hlower := index_le_particle y n ⟨i,by omega⟩
  change y.data n ⟨i,by omega⟩ ≤ i at hupper
  change i ≤ y.data n ⟨i,by omega⟩ at hlower
  exact le_antisymm hupper hlower

/-- The actual arbitrary-start geometric path stays in IA* at every integer
time. Only β≥0, which normalizes the actual geometric update, is needed. -/
theorem geometric_pathMeasure_stable_all_times_ae (b : ℕ → Rates) (β : ℝ) (hβ : 0 ≤ β)
    (x : StableArray) :
    ∀ᵐ ω ∂pathMeasure b (.geometric β) hβ x.val, ∀ t : ℕ, Stable (ω t) := by
  filter_upwards [pathMeasure_ae_initial b (.geometric β) hβ x.val,
    pathMeasure_ae_supported_steps b (.geometric β) hβ x.val] with ω hi hs t
  induction t with
  | zero => rw [hi]; exact x.property
  | succ t ih => exact stable_geometric_step b β (ω t) (ω (t+1)) ih (hs t)

end InhomogeneousModels.HeightDualityDiscretePath
