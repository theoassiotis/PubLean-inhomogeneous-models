module

public import InhomogeneousModels.HeightDualityDiscreteColumns

/-! Supported selected-column transition masses in the two time-discrete
source dynamics, after reordering the exact physical site trials. -/
@[expose] public section

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality

open FiniteColumn HeightDualityBirthWindow

theorem geometricSelected_eq_columnWeight (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x y : StableArray) (K N : ℕ)
    (hs : ∀ i : Fin K, GeometricSupport (column x i) (previousColumn y i) (column y i))
    (hcut : ∀ i : Fin K, (column x i).cutoff 0 < N-i.val) :
    selectedColumnMass (geometricEnvironmentRates θ h) (.geometric 1) K N
        (x.val.truncate N).val (y.val.truncate N).val =
      ∏ i : Fin K, geometricColumnWeight (fun c r => θ (i.val+c) (i.val+r))
        (column x i) (previousColumn y i) (column y i) := by
  rw [selectedColumnMass_eq_prod_columns]
  apply Finset.prod_congr rfl
  intro i _
  rw [geometricColumnWeight_eq_prod_slots _ (hs i) _ (hcut i), ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro r _
  exact geometricSlotMass_eq_columnSlot θ h x y i.val r.val _ (hs i)

theorem bernoulliSelected_eq_columnWeight (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x y : StableArray) (K N : ℕ)
    (hs : ∀ i : Fin K, BernoulliSupport (column x i) (previousColumn y i) (column y i))
    (hcut : ∀ i : Fin K, (column y i).cutoff 0 < N-i.val) :
    selectedColumnMass (environmentRates θ h.continuous) (.bernoulli 1) K N
        (x.val.truncate N).val (y.val.truncate N).val =
      ∏ i : Fin K, bernoulliColumnWeight (fun c r => θ (i.val+c) (i.val+r))
        (column x i) (previousColumn y i) (column y i) := by
  rw [selectedColumnMass_eq_prod_columns]
  apply Finset.prod_congr rfl
  intro i _
  rw [bernoulliColumnWeight_eq_prod_slots _ (hs i) _ (hcut i), ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro r _
  exact bernoulliSlotMass_eq_columnSlot θ h x y i.val r.val _

theorem supported_selectedMass_height (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x y : StableArray) (K N M : ℕ)
    (hs : ∀ i : Fin K, GeometricSupport (column x i) (previousColumn y i) (column y i))
    (hcut : ∀ i : Fin K, (column x i).cutoff 0 < N-i.val)
    (hdual : ∀ i : Fin K, (column (height y) i).cutoff 0 < M-i.val) :
    selectedColumnMass (geometricEnvironmentRates θ h) (.geometric 1) K N
      (x.val.truncate N).val (y.val.truncate N).val =
    selectedColumnMass (environmentRates (fun c r => θ r c) h.transpose.continuous)
      (.bernoulli 1) K M ((height x).val.truncate M).val ((height y).val.truncate M).val := by
  have hdual_support (i : Fin K) :
      BernoulliSupport (column (height x) i) (previousColumn (height y) i) (column (height y) i) := by
    rw [column_height,previousColumn_height,column_height]
    exact (hs i).transpose
  rw [geometricSelected_eq_columnWeight θ h x y K N hs hcut,
    bernoulliSelected_eq_columnWeight _ h.transpose _ _ K M hdual_support hdual]
  apply Finset.prod_congr rfl
  intro i _
  rw [column_height,previousColumn_height,column_height]
  exact geometricColumnWeight_eq_dualBernoulliWeight _ (hs i)

end InhomogeneousModels.HeightDuality
