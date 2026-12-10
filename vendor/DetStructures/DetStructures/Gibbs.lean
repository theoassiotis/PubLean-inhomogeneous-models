module

public import DetStructures.Gibbs.Inverse
public import DetStructures.Gibbs.Support

                                                                                   
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem pmf_toReal_countingProbability {α : Type*} (μ : PMF α) :
    CountingProbability (fun x => (μ x).toReal) := by
  have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top,
    μ.tsum_coe, ENNReal.toReal_one] at h
  exact ⟨fun _ => ENNReal.toReal_nonneg, h.summable, h.tsum_eq⟩

theorem towerDensity_pushforward_gibbs (E : Environment) (N : ℕ) (μ : PMF (W (N + 1))) :
    countingPushforward (towerState (N + 1))
      (towerDensity E (N + 1) (fun x => (μ x).toReal)) = gibbs E N (rowDensity μ) := by
  funext a
  by_cases ha : Admissible a
  · let q := towerOfAdmissible (N + 1) a ha
    have hqa : towerState (N + 1) q = a := towerState_towerOfAdmissible _ _ _
    have hp : countingPushforward (towerState (N + 1))
        (towerDensity E (N + 1) (fun x => (μ x).toReal)) a =
        towerDensity E (N + 1) (fun x => (μ x).toReal) q := by
      unfold countingPushforward
      rw [tsum_eq_single q]
      · simp [hqa]
      · intro r hr
        have hra : towerState (N + 1) r ≠ a := by
          intro h
          exact hr ((towerState_injective (N + 1)) (h.trans hqa.symm))
        simp [hra]
    rw [hp, towerDensity_product]
    have hrow : rowDensity μ (top a) = (μ (towerTop (N + 1) q)).toReal := by
      rw [← hqa, towerState_top]
      simp only [rowDensity, (towerTop (N + 1) q).property, ↓reduceDIte]
    rw [hqa]
    simp only [gibbs, ha, ite_true, hrow]
  · have hz : countingPushforward (towerState (N + 1))
        (towerDensity E (N + 1) (fun x => (μ x).toReal)) a = 0 := by
      unfold countingPushforward
      trans ∑' _ : ChamberTower (N + 1), (0 : ℝ)
      · apply tsum_congr
        intro q
        split_ifs with hqa
        · by_contra hq
          exact ha (hqa ▸ towerDensity_support_admissible E _ _ q hq)
        · rfl
      · exact tsum_zero
    simp [hz, gibbs, ha]

theorem gibbs_countingProbability (E : Environment) (N : ℕ) (μ : PMF (W (N + 1))) :
    CountingProbability (gibbs E N (rowDensity μ)) := by
  rw [← towerDensity_pushforward_gibbs]
  exact countingPushforward_countingProbability _
    (towerDensity_countingProbability E _ (pmf_toReal_countingProbability μ))

def gibbsPMF (E : Environment) (N : ℕ) (μ : PMF (W (N + 1))) : PMF (State (N + 1)) :=
  ⟨fun a => ENNReal.ofReal (gibbs E N (rowDensity μ) a), by
    have h := gibbs_countingProbability E N μ
    apply ENNReal.summable.hasSum_iff.2
    rw [← ENNReal.ofReal_tsum_of_nonneg h.1 h.2.1, h.2.2, ENNReal.ofReal_one]⟩

def gibbsMeasure (E : Environment) (N : ℕ) (μ : PMF (W (N + 1))) :
    MeasureTheory.Measure (State (N + 1)) := (gibbsPMF E N μ).toMeasure

instance gibbsMeasure_isProbabilityMeasure (E : Environment) (N : ℕ) (μ : PMF (W (N + 1))) :
    MeasureTheory.IsProbabilityMeasure (gibbsMeasure E N μ) := by
  unfold gibbsMeasure
  infer_instance

@[simp] theorem gibbsMeasure_singleton (E : Environment) (N : ℕ) (μ : PMF (W (N + 1)))
    (a : State (N + 1)) :
    gibbsMeasure E N μ {a} = ENNReal.ofReal (gibbs E N (rowDensity μ) a) :=
  PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)

end DetStructures
