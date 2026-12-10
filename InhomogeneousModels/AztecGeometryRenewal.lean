module

public import InhomogeneousModels.AztecGeometryWeights

/-! The geometrically checked E/W offset repair of Definition12.4.
The north/south formulas are unchanged. In the physical realization of
`AztecGeometry`, the old E/W/N/S edges lie on W(D)/E(A)/S(B)/N(C),
where A=(x,n), B=(x+1,n), C=(x,n+1), D=(x+1,n+1).
The renewal numerator is the opposite side of the larger square,
as required by the opposite-edge motion of the shuffle. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace InhomogeneousModels.AztecGeometry

def correctedRenewal {N : ℕ} (W : Weighting (N+1)) : Weighting N
  | (.east,(x,j)) => W (.east,(x.succ,j.succ)) / squareSum W (x.succ,j.succ)
  | (.west,(x,j)) => W (.west,(x.castSucc,j.castSucc)) / squareSum W (x.castSucc,j.castSucc)
  | (.north,(x,j)) => W (.north,(x.succ,j.castSucc)) / squareSum W (x.succ,j.castSucc)
  | (.south,(x,j)) => W (.south,(x.castSucc,j.succ)) / squareSum W (x.castSucc,j.succ)

theorem correctedRenewal_positive {N : ℕ} {W : Weighting (N+1)} (hW : Positive W) :
    Positive (correctedRenewal W) := by
  rintro ⟨s,x,j⟩
  cases s <;> exact div_pos (hW _) (squareSum_pos hW _)

/-- Definitions2.47/12.14, with the original WEST weight label. -/
def separableWeight (z₁ z₂ : ℕ → ℝ) (N : ℕ) : Weighting N
  | (.east,_) | (.north,_) => 1
  | (.west,(x,_)) => z₁ x.val
  | (.south,(x,_)) => z₂ x.val

theorem separableWeight_positive (z₁ z₂ : ℕ → ℝ)
    (h₁ : ∀ x, 0 < z₁ x) (h₂ : ∀ x, 0 < z₂ x) (N : ℕ) :
    Positive (separableWeight z₁ z₂ N) := by
  rintro ⟨s,x,j⟩
  cases s <;> first | exact zero_lt_one | exact h₁ x.val | exact h₂ x.val

theorem squareSum_separable (z₁ z₂ : ℕ → ℝ) {N : ℕ} (q : Square N) :
    squareSum (separableWeight z₁ z₂ N) q = z₁ q.1.val + z₂ q.1.val := by
  simp [squareSum,separableWeight]

theorem squareProbability_separable (z₁ z₂ : ℕ → ℝ) {N : ℕ} (q : Square N) :
    squareProbability (separableWeight z₁ z₂ N) q =
      z₁ q.1.val / (z₁ q.1.val + z₂ q.1.val) := by
  simp [squareProbability,separableWeight]

/-- This is a GLOBAL vertex gauge on the actual finite graph, independent
of the matching. Its factors live on one bipartite color class. -/
def renewalGauge (z₁ z₂ : ℕ → ℝ) (N : ℕ) : Vertex N → ℝ
  | .inl (i,_) => (z₁ i.val + z₂ i.val)⁻¹
  | .inr _ => 1

theorem renewalGauge_positive (z₁ z₂ : ℕ → ℝ)
    (h₁ : ∀ x, 0 < z₁ x) (h₂ : ∀ x, 0 < z₂ x) (N : ℕ) :
    ∀ v, 0 < renewalGauge z₁ z₂ N v := by
  intro v
  cases v with
  | inl v => exact inv_pos.mpr (add_pos (h₁ v.1.val) (h₂ v.1.val))
  | inr v => exact zero_lt_one

theorem correctedRenewal_separable_eq_vertexGauge (z₁ z₂ : ℕ → ℝ) (N : ℕ) :
    correctedRenewal (separableWeight z₁ z₂ (N+1)) =
      vertexGauge (renewalGauge z₁ z₂ N) (separableWeight z₁ z₂ N) := by
  funext e
  rcases e with ⟨s,x,j⟩
  cases s <;> simp [correctedRenewal,squareSum_separable,vertexGauge,renewalGauge,
    separableWeight,left,right,div_eq_mul_inv,mul_comm]

/-- The source special weightings satisfy Definition12.10 for the
geometrically repaired renewal, by the explicit positive vertex gauge. -/
theorem separable_consistent (z₁ z₂ : ℕ → ℝ)
    (h₁ : ∀ x, 0 < z₁ x) (h₂ : ∀ x, 0 < z₂ x) (N : ℕ) :
    GaugeEquivalent (separableWeight z₁ z₂ N)
      (correctedRenewal (separableWeight z₁ z₂ (N+1))) :=
  ⟨renewalGauge z₁ z₂ N,renewalGauge_positive z₁ z₂ h₁ h₂ N,
    correctedRenewal_separable_eq_vertexGauge z₁ z₂ N⟩

theorem correctedRenewal_separable_mass (z₁ z₂ : ℕ → ℝ)
    (h₁ : ∀ x, 0 < z₁ x) (h₂ : ∀ x, 0 < z₂ x) {N : ℕ} (d : DimerCover N) :
    normalizedMass (correctedRenewal (separableWeight z₁ z₂ (N+1))) d =
      normalizedMass (separableWeight z₁ z₂ N) d := by
  rw [correctedRenewal_separable_eq_vertexGauge]
  exact normalizedMass_vertexGauge _ (renewalGauge_positive z₁ z₂ h₁ h₂ N) _ d

theorem correctedRenewal_separable_rho (z₁ z₂ : ℕ → ℝ)
    (h₁ : ∀ x, 0 < z₁ x) (h₂ : ∀ x, 0 < z₂ x) {N : ℕ} (q : Square N) :
    squareProbability (correctedRenewal (separableWeight z₁ z₂ (N+1))) q =
      z₁ q.1.val / (z₁ q.1.val + z₂ q.1.val) := by
  rw [correctedRenewal_separable_eq_vertexGauge,
    squareProbability_vertexGauge _ (renewalGauge_positive z₁ z₂ h₁ h₂ N),
    squareProbability_separable]

end InhomogeneousModels.AztecGeometry
