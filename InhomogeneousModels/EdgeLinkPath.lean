module

public import InhomogeneousModels.EdgeLinkInverseDefinitions
public import InhomogeneousModels.ContinuousGibbs

/-! Proposition 9.2: the fixed-top tower projected onto the two edges.
The assertions below retain the literal `hatTower` weights and the two
determinants in (107) and (108). -/

@[expose] public section

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace EdgeLinkPath

def fibreWeight {N : ℕ} (a : Rates) (edge : Array (N + 1) → Fin (N + 1) → ℕ)
    (v : W (N + 1)) (y : Fin (N + 1) → ℕ) (z : Array (N + 1)) : ℂ :=
  if edge z = y then hatTower a v z else 0

/-- Equation (107), as a convergent sum of the exact fixed-top tower weights. -/
def RightHatPathIdentity : Prop :=
  ∀ (a : Rates) (N : ℕ) (v y : W (N + 1)),
    HasSum (fibreWeight a rightEdge v y.val) (forwardRightHat a v y)

/-- Equation (108), allowing repeated locations on the left edge. -/
def LeftHatPathIdentity : Prop :=
  ∀ (a : Rates) (N : ℕ) (v : W (N + 1)) (y : WeakW (N + 1)),
    HasSum (fibreWeight a leftEdge v y.val) (forwardLeftHat a v y)

theorem fibreWeight_summable {N : ℕ} (a : Rates)
    (edge : Array (N + 1) → Fin (N + 1) → ℕ)
    (v : W (N + 1)) (y : Fin (N + 1) → ℕ) :
    Summable (fibreWeight a edge v y) := by
  have hs := (hatTower_normalized_hasSum a v).summable.mul_left (rowH a (N + 1) v : ℂ)
  have hv : (rowH a (N + 1) v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rowH_ne_zero a v)
  have ht : Summable (hatTower a v) := by
    convert hs using 1
    funext z
    field_simp
  have h := ht.indicator (s := {z | edge z = y})
  convert h using 1
  funext z
  by_cases hz : edge z = y <;> simp [fibreWeight, Set.indicator, hz]

/-- Once the two Figure 12 sums are identified, the convergent identities
follow for the exact fixed-top tower. -/
theorem proposition92_of_tsum
    (hr : ∀ (a : Rates) (N : ℕ) (v y : W (N + 1)),
      (∑' z, fibreWeight a rightEdge v y.val z) = forwardRightHat a v y)
    (hl : ∀ (a : Rates) (N : ℕ) (v : W (N + 1)) (y : WeakW (N + 1)),
      (∑' z, fibreWeight a leftEdge v y.val z) = forwardLeftHat a v y) :
    RightHatPathIdentity ∧ LeftHatPathIdentity := by
  constructor
  · intro a N v y
    exact (hr a N v y) ▸ (fibreWeight_summable a rightEdge v y.val).hasSum
  · intro a N v y
    exact (hl a N v y) ▸ (fibreWeight_summable a leftEdge v y.val).hasSum

end EdgeLinkPath
end InhomogeneousModels
