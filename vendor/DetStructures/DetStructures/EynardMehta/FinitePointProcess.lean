module
public import DetStructures.EynardMehta.Coefficients
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Coefficient extraction for a finite point process from a separately
proved generating determinant. This lemma is algebraic and is used only
after constructing that generating determinant from actual ensemble data. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- Actual finite-set inclusion mass of a finite configuration ensemble. -/
def inclusionMass (w : Ω → ℝ) (sites : Ω → Finset ι) (s : Finset ι) : ℝ :=
  ∑ q, if s ⊆ sites q then w q else 0

theorem finite_process_generating_expansion (w : Ω → ℝ) (sites : Ω → Finset ι) (f : ι → ℝ) :
    (∑ q, w q * ∏ i ∈ sites q, (1 + f i)) = multiaffine (inclusionMass w sites) f := by
  unfold multiaffine inclusionMass
  have hex (q : Ω) : (∏ i ∈ sites q, (1 + f i)) =
      ∑ s : Finset ι, if s ⊆ sites q then ∏ i ∈ s, f i else 0 := by
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    have hs : Finset.univ.filter (fun s : Finset ι => s ⊆ sites q) = (sites q).powerset := by
      ext s
      simp
    rw [hs]
  simp_rw [hex, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : s ⊆ sites q <;> simp [h]

/-- Every inclusion mass is a principal minor once the actual multiplicative
generating determinant has independently been proved. -/
theorem finite_process_correlations (w : Ω → ℝ) (sites : Ω → Finset ι) (K : Matrix ι ι ℝ)
    (hgen : ∀ f : ι → ℝ,
      (∑ q, w q * ∏ i ∈ sites q, (1 + f i)) = (1 + Matrix.diagonal f * K).det) :
    ∀ s : Finset ι, inclusionMass w sites s = principalMinor K s := by
  have he : inclusionMass w sites = principalMinor K := by
    apply multiaffine_coefficients_unique
    intro f
    rw [← finite_process_generating_expansion, hgen, det_generating_expansion]
    unfold multiaffine
    apply Finset.sum_congr rfl
    intro s _
    ring
  exact fun s => congrFun he s

end DetStructures.EynardMehta
