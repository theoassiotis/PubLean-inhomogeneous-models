module
public import DetStructures.Gibbs
public import DetStructures.Packed
public import DetStructures.MarkovFunctions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! Actual full-array Gibbs links, with their probability and fibre support.
These constructions do not assume Gibbs evolution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

def arrayFibre (E : Environment) (N : ℕ) (x : W (N + 1)) : State (N + 1) → ℝ :=
  gibbs E N (rowDensity (PMF.pure x))

theorem arrayFibre_countingProbability (E : Environment) (N : ℕ) (x : W (N + 1)) :
    CountingProbability (arrayFibre E N x) := gibbs_countingProbability E N (PMF.pure x)

theorem arrayFibre_eq (E : Environment) (N : ℕ) (x : W (N + 1)) (a : State (N + 1)) :
    arrayFibre E N x a = if Admissible a ∧ top a = x.val then
      ∏ k ∈ Finset.range N, doobLink E (row a (k + 1)) (row a k) else 0 := by
  by_cases ha : Admissible a
  · have ht := admissible_top_strictMono a ha
    have he : (⟨top a, ht⟩ : W (N + 1)) = x ↔ top a = x.val := Subtype.ext_iff
    by_cases hx : top a = x.val
    · simp [arrayFibre, gibbs, rowDensity, ha, hx, x.property]
    · have hn : (⟨top a, ht⟩ : W (N + 1)) ≠ x := fun h => hx (he.mp h)
      simp [arrayFibre, gibbs, rowDensity, ha, ht, hn, hx]
  · simp [arrayFibre, gibbs, ha]

theorem arrayFibre_ne_zero (E : Environment) (N : ℕ) (x : W (N + 1)) (a : State (N + 1))
    (h : arrayFibre E N x a ≠ 0) : Admissible a ∧ top a = x.val := by
  by_contra hn
  exact h (by simp [arrayFibre_eq, hn])

theorem arrayFibre_eq_zero_of_not_admissible (E : Environment) (N : ℕ) (x : W (N + 1))
    (a : State (N + 1)) (ha : ¬ Admissible a) : arrayFibre E N x a = 0 := by
  simp [arrayFibre_eq, ha]

def topChamber {N : ℕ} (a : State (N + 1)) : W (N + 1) :=
  if h : StrictMono (top a) then ⟨top a, h⟩ else packedChamber (N + 1)

theorem topChamber_val {N : ℕ} (a : State (N + 1)) (ha : Admissible a) :
    (topChamber a).val = top a := by
  simp [topChamber, admissible_top_strictMono a ha]

theorem arrayFibre_support (E : Environment) (N : ℕ) (x : W (N + 1)) (a : State (N + 1))
    (ha : topChamber a ≠ x) : arrayFibre E N x a = 0 := by
  by_contra hn
  obtain ⟨had, htop⟩ := arrayFibre_ne_zero E N x a hn
  apply ha
  apply Subtype.ext
  rw [topChamber_val a had, htop]

/-- Every raw top density mixes the same actual conditional array links. -/
theorem gibbs_eq_mixture (E : Environment) (N : ℕ) (w : Row (N + 1) → ℝ)
    (a : State (N + 1)) :
    gibbs E N w a = ∑' x : W (N + 1), w x.val * arrayFibre E N x a := by
  by_cases ha : Admissible a
  · let x₀ : W (N + 1) := ⟨top a, admissible_top_strictMono a ha⟩
    rw [tsum_eq_single x₀]
    · simp [gibbs, ha, arrayFibre_eq, x₀]
    · intro x hx
      have ht : top a ≠ x.val := fun he => hx (Subtype.ext he.symm)
      simp [arrayFibre_eq, ht]
  · have hz (x : W (N + 1)) : w x.val * arrayFibre E N x a = 0 := by
      rw [arrayFibre_eq_zero_of_not_admissible E N x a ha, mul_zero]
    simp [gibbs, ha, hz]

/-- Raw densities factor through the honest Gibbs link on its support. -/
theorem gibbs_eq_fibre_density (E : Environment) (N : ℕ) (w : Row (N + 1) → ℝ)
    (a : State (N + 1)) :
    gibbs E N w a = w (topChamber a).val * arrayFibre E N (topChamber a) a := by
  rw [gibbs_eq_mixture]
  exact MarkovFunctions.linked_density topChamber (arrayFibre E N)
    (arrayFibre_support E N) (fun x => w x.val) a

theorem gibbs_eq_linked_density (E : Environment) (N : ℕ) (μ : PMF (W (N + 1)))
    (a : State (N + 1)) :
    gibbs E N (rowDensity μ) a = (μ (topChamber a)).toReal * arrayFibre E N (topChamber a) a := by
  rw [gibbs_eq_mixture]
  have hw (x : W (N + 1)) : rowDensity μ x.val = (μ x).toReal := by
    simp [rowDensity, x.property]
  simp_rw [hw]
  exact MarkovFunctions.linked_density topChamber (arrayFibre E N)
    (arrayFibre_support E N) (fun x => (μ x).toReal) a

end DetStructures.Multilevel
