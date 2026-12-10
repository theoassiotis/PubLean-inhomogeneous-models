module

public import InhomogeneousModels.AztecGeometryElementaryGauge

                                                                  
                                                                  
                                                                  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.AztecGeometry

/-- A convenient representative of literal ratio(26), not the erroneous
optional z₂=1 example following Lemma12.15. -/
def normalizedWeight (a : ℕ → ℝ) (N : ℕ) : Weighting N :=
  separableWeight a (fun x => 1-a x) N

theorem normalizedWeight_positive (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (N : ℕ) : Positive (normalizedWeight a N) :=
  separableWeight_positive a _ (fun x => (ha x).1) (fun x => sub_pos.mpr (ha x).2) N

theorem squareSum_normalized (a : ℕ → ℝ) {N : ℕ} (q : Square N) :
    squareSum (normalizedWeight a N) q = 1 := by
  rw [normalizedWeight,squareSum_separable]
  ring

theorem squareProbability_normalized (a : ℕ → ℝ) {N : ℕ} (q : Square N) :
    squareProbability (normalizedWeight a N) q = a q.1.val := by
  rw [normalizedWeight,squareProbability_separable]
  have h : a q.1.val + (1-a q.1.val) = 1 := by ring
  rw [h,div_one]

theorem correctedRenewal_normalized (a : ℕ → ℝ) (N : ℕ) :
    correctedRenewal (normalizedWeight a (N+1)) = normalizedWeight a N := by
  funext e
  rcases e with ⟨s,x,j⟩
  cases s <;> simp only [correctedRenewal,squareSum_normalized,div_one] <;> rfl

theorem normalizedWeight_consistent (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (N : ℕ) : GaugeEquivalent (normalizedWeight a N)
      (correctedRenewal (normalizedWeight a (N+1))) := by
  exact separable_consistent a _ (fun x => (ha x).1) (fun x => sub_pos.mpr (ha x).2) N

/-- Every positive representative of the required ratio gives the same
actual finite dimer probability law as the normalized representative. -/
theorem normalizedWeight_mass_eq (a z₁ z₂ : ℕ → ℝ)
    (ha : ∀ x, 0 < a x ∧ a x < 1)
    (hz₁ : ∀ x, 0 < z₁ x) (hz₂ : ∀ x, 0 < z₂ x)
    (hratio : ∀ x, z₁ x/(z₁ x+z₂ x) = a x)
    {N : ℕ} (d : DimerCover N) :
    normalizedMass (normalizedWeight a N) d =
      normalizedMass (separableWeight z₁ z₂ N) d := by
  apply normalizedMass_eq_of_ratio a _ z₁ z₂
    (fun x => (ha x).1) (fun x => sub_pos.mpr (ha x).2) hz₁ hz₂
  intro x
  rw [hratio x]
  have h : a x+(1-a x)=1 := by ring
  rw [h,div_one]

end InhomogeneousModels.AztecGeometry
