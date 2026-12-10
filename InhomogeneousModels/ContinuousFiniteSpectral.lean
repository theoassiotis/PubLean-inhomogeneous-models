module

public import InhomogeneousModels.FiniteRowPropagator
public import InhomogeneousModels.RowSpectral
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Filter
open scoped BigOperators Topology NNReal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

namespace FiniteRowEynardMehta

/-- Extend the list of observation times constantly after its last index. -/
def observationTime {m : ℕ} (times : Fin (m + 1) → ℝ≥0) (k : ℕ) : ℝ :=
  times ⟨min k m, by omega⟩

@[simp] theorem observationTime_fin {m : ℕ} (times : Fin (m + 1) → ℝ≥0) (k : Fin (m + 1)) :
    observationTime times k.val = (times k : ℝ) := by
  simp only [observationTime, Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)]

def rowInitial (a : Rates) (C : Contour) (τ : ℕ → ℝ) (n B : ℕ) :
    Matrix (Fin n) (Fin B) ℂ :=
  fun i y => rowPhi a C (τ 0) i.val y.val

def rowTransfer (a : Rates) (C : Contour) (τ : ℕ → ℝ) (B : ℕ) (k : ℕ) :
    Matrix (Fin B) (Fin B) ℂ :=
  fun x y => toeplitz a C (birthSymbol (τ k - τ (k - 1))) x.val y.val

def rowFinal (a : Rates) (I : Contour) (τ : ℕ → ℝ) (n m B : ℕ) :
    Matrix (Fin B) (Fin n) ℂ :=
  fun x j => rowPsi a I (τ m) j.val x.val

private theorem birthSymbol_mul (s t : ℝ) :
    (fun z => birthSymbol s z * birthSymbol t z) = birthSymbol (s + t) := by
  funext z
  rw [birthSymbol, birthSymbol, birthSymbol, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem birthToeplitz_zero {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (x y : ℕ) :
    toeplitz a C (birthSymbol 0) x y = delta x y := by
  have hpos := a.spread_nonneg.trans_lt hR
  have h := lemma314 a R C hpos hC (0 : ℝ≥0) x y
  simp only [NNReal.coe_zero, birthMass_zero] at h
  rw [h]
  by_cases he : x = y <;> simp [delta, he]

private theorem scalar_birth_compose {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (s t : ℝ) (x y : ℕ) :
    (∑' k, toeplitz a C (birthSymbol s) x k * toeplitz a C (birthSymbol t) k y) =
      toeplitz a C (birthSymbol (s + t)) x y := by
  have h := lemma34 a R C hR hC (birthSymbol s) (birthSymbol t)
    (differentiable_birthSymbol s).differentiableOn (differentiable_birthSymbol t).differentiableOn x y
  simpa only [compose, birthSymbol_mul] using h

private theorem sum_fin_eq_tsum_of_support {B : ℕ} {f : ℕ → ℂ}
    (h : ∀ k, B ≤ k → f k = 0) :
    (∑ k : Fin B, f k.val) = ∑' k : ℕ, f k := by
  rw [Fin.sum_univ_eq_sum_range, tsum_eq_sum (s := Finset.range B)]
  intro k hk
  exact h k (Nat.le_of_not_gt (fun hl => hk (Finset.mem_range.mpr hl)))

/-- Exact scalar propagation inside every finite spatial box. The recurrence
has no boundary error because the second kernel vanishes below its diagonal. -/
theorem rowFinite_advance_eq {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (τ : ℕ → ℝ)
    (B s k : ℕ) (x y : Fin B) :
    advance (rowTransfer a C τ B) s k x y =
      toeplitz a C (birthSymbol (τ (s + k) - τ s)) x.val y.val := by
  induction k generalizing y with
  | zero =>
    simp only [advance, Nat.add_zero, sub_self, birthToeplitz_zero hR hC, Matrix.one_apply, delta]
    simp only [Fin.val_inj]
  | succ k ih =>
    simp only [advance, Matrix.mul_apply, ih, rowTransfer]
    have htime : s + k + 1 - 1 = s + k := by omega
    rw [htime]
    rw [sum_fin_eq_tsum_of_support (f := fun z =>
      toeplitz a C (birthSymbol (τ (s + k) - τ s)) x.val z *
        toeplitz a C (birthSymbol (τ (s + k + 1) - τ (s + k))) z y.val)]
    · rw [scalar_birth_compose hR hC]
      have hsum : (τ (s + k) - τ s) + (τ (s + k + 1) - τ (s + k)) =
          τ (s + (k + 1)) - τ s := by rw [← Nat.add_assoc]; ring
      rw [hsum]
    · intro z hz
      rw [toeplitz_eq_zero_of_lt hC (differentiable_birthSymbol _).differentiableOn
        (y.isLt.trans_le hz), mul_zero]

theorem rowFinite_transition_eq {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (τ : ℕ → ℝ)
    (B s t : ℕ) (hst : s ≤ t) (x y : Fin B) :
    transition (rowTransfer a C τ B) s t x y =
      toeplitz a C (birthSymbol (τ t - τ s)) x.val y.val := by
  rw [transition, rowFinite_advance_eq hR hC, Nat.add_sub_of_le hst]

/-- The propagated initial endpoint function is already exact at every site
in the finite box. Upper-triangular propagation supplies finite support. -/
theorem rowFinite_forward_eq {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (τ : ℕ → ℝ)
    (n B k : ℕ) (i : Fin n) (y : Fin B) :
    forward (rowInitial a C τ n B) (rowTransfer a C τ B) k i y =
      rowPhi a C (τ k) i.val y.val := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [forward, Matrix.mul_apply, ih, rowTransfer, Nat.add_sub_cancel]
    rw [sum_fin_eq_tsum_of_support (f := fun z =>
      rowPhi a C (τ k) i.val z *
        toeplitz a C (birthSymbol (τ (k + 1) - τ k)) z y.val)]
    · exact (rowPhi_forward_hasSum hR hC (τ k) (τ (k + 1)) i.val y.val).tsum_eq
    · intro z hz
      rw [toeplitz_eq_zero_of_lt hC (differentiable_birthSymbol _).differentiableOn
        (y.isLt.trans_le hz), mul_zero]

end FiniteRowEynardMehta
end InhomogeneousModels
