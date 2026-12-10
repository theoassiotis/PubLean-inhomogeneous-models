module
public import DetStructures.EynardMehta.Coefficients
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Actual determinantal correlations of the finite biorthogonal ensemble.
The proof extracts subset-event probabilities from the proved generating
determinant; no correlation identity occurs among the hypotheses. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

/-- Sites occupied by the strictly increasing configuration. -/
def occupied {n M : ℕ} (x : Configuration n M) : Finset (Fin M) :=
  Finset.univ.image x.val

/-- The actual unnormalised inclusion correlation of the determinant weight. -/
def correlation {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (s : Finset (Fin M)) : ℝ :=
  ∑ x : Configuration n M, if s ⊆ occupied x then weight A B x else 0

theorem configuration_generating {n M : ℕ} (x : Configuration n M) (f : Fin M → ℝ) :
    (∏ i, (1 + f (x.val i))) =
      ∑ s : Finset (Fin M), if s ⊆ occupied x then ∏ j ∈ s, f j else 0 := by
  have hp : (∏ j ∈ occupied x, (1 + f j)) = ∏ i, (1 + f (x.val i)) :=
    Finset.prod_image (fun _ _ _ _ h => x.property.injective h)
  rw [← hp, Finset.prod_one_add, ← Finset.sum_filter]
  have hs : Finset.univ.filter (fun s : Finset (Fin M) => s ⊆ occupied x) = (occupied x).powerset := by
    ext s
    simp
  rw [hs]

theorem generating_as_multiaffine {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (f : Fin M → ℝ) :
    (∑ x : Configuration n M, weight A B x * ∏ i, (1 + f (x.val i))) =
      multiaffine (correlation A B) f := by
  unfold multiaffine correlation
  simp_rw [configuration_generating, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : s ⊆ occupied x <;> simp [h]

/-- Every finite inclusion correlation is the corresponding principal minor
of the actual kernel `B*A`, proved from the matrix pairing `A*B=1`. -/
theorem correlation_determinant {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (hAB : A * B = 1) (s : Finset (Fin M)) :
    correlation A B s = principalMinor (kernel A B) s := by
  have he : correlation A B = principalMinor (kernel A B) := by
    apply multiaffine_coefficients_unique
    intro f
    rw [← generating_as_multiaffine, generating_determinant A B hAB, det_generating_expansion]
    unfold multiaffine
    apply Finset.sum_congr rfl
    intro t _
    ring
  exact congrFun he s

/-- Finite positive biorthogonal ensembles are genuine counting probabilities
with determinantal inclusion correlations for every finite set of sites. -/
theorem finite_biorthogonal_dpp {n M : ℕ} (A : Matrix (Fin n) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) (hAB : A * B = 1)
    (hnonneg : ∀ x, 0 ≤ weight A B x) :
    CountingProbability (weight A B) ∧
      ∀ s : Finset (Fin M),
        (∑' x : Configuration n M, if s ⊆ occupied x then weight A B x else 0) =
          principalMinor (kernel A B) s := by
  refine ⟨weight_countingProbability A B hAB hnonneg, ?_⟩
  intro s
  rw [tsum_fintype]
  exact correlation_determinant A B hAB s

end DetStructures.EynardMehta
