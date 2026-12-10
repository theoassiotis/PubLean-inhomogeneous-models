module

public import InhomogeneousModels.ContinuousFiniteSpectral

@[expose] public section

open Filter
open scoped BigOperators Topology NNReal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

namespace FiniteRowEynardMehta

open DetStructures.EynardMehta

/-- The finite-box pairing converges to the exact biorthogonal identity. -/
theorem rowFinite_gram_tendsto {a : Rates} {R : ℝ} {C I : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (hI : (0 : ℂ) ∈ I.inside)
    (τ : ℕ → ℝ) (n m : ℕ) :
    Tendsto (fun B =>
      forward (rowInitial a C τ n B) (rowTransfer a C τ B) m * rowFinal a I τ n m B)
      atTop (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he (B : ℕ) : (forward (rowInitial a C τ n B) (rowTransfer a C τ B) m *
        rowFinal a I τ n m B) i j =
      ∑ x ∈ Finset.range B, rowPhi a C (τ m) i.val x * rowPsi a I (τ m) j.val x := by
    rw [Matrix.mul_apply]
    simp only [rowFinite_forward_eq hR hC, rowFinal]
    exact Fin.sum_univ_eq_sum_range (fun x : ℕ =>
      rowPhi a C (τ m) i.val x * rowPsi a I (τ m) j.val x) B
  simp only [he]
  have hd : (delta i.val j.val : ℂ) = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    simp only [delta, Matrix.one_apply, Fin.val_inj]
  rw [← hd]
  exact (row_biorthogonal_hasSum a C I hC.2 hI (τ m) i.val j.val).2.tendsto_sum_nat

private theorem rowFinite_gram_inv_tendsto {a : Rates} {R : ℝ} {C I : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (hI : (0 : ℂ) ∈ I.inside)
    (τ : ℕ → ℝ) (n m : ℕ) :
    Tendsto (fun B =>
      (forward (rowInitial a C τ n B) (rowTransfer a C τ B) m * rowFinal a I τ n m B)⁻¹)
      atTop (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hc : ContinuousAt Ring.inverse (1 : Matrix (Fin n) (Fin n) ℂ).det := by
    simpa only [Matrix.det_one, Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (show (1 : ℂ) ≠ 0 by exact one_ne_zero))
  have h := (continuousAt_matrix_inv _ hc).tendsto.comp
    (rowFinite_gram_tendsto hR hC hI τ n m)
  simpa only [Function.comp_def, inv_one] using h

/-- A fixed spatial point considered in every box after a base cutoff. -/
def siteInBox {m : ℕ} (b B : ℕ) (x : Fin (m + 1) × ℕ) (hx : x.2 < b) :
    LevelSite (m + 1) (B + b) :=
  (x.1, ⟨x.2, by omega⟩)

private theorem rowFinite_backward_tendsto {a : Rates} {R : ℝ} {C I : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (hI : (0 : ℂ) ∈ I.inside)
    (τ : ℕ → ℝ) (n m b : ℕ) (x : Fin (m + 1) × ℕ) (hx : x.2 < b) (j : Fin n) :
    Tendsto (fun B => blockBackward (rowTransfer a C τ (B + b)) (rowFinal a I τ n m (B + b))
      (siteInBox b B x hx) j) atTop (𝓝 (rowPsi a I (τ x.1.val) j.val x.2)) := by
  have he (B : ℕ) : blockBackward (rowTransfer a C τ (B + b))
        (rowFinal a I τ n m (B + b)) (siteInBox b B x hx) j =
      ∑ z ∈ Finset.range (B + b), toeplitz a C (birthSymbol (τ m - τ x.1.val)) x.2 z *
        rowPsi a I (τ m) j.val z := by
    unfold blockBackward
    rw [Matrix.mul_apply]
    simp only [siteInBox, rowFinite_transition_eq hR hC τ (B+b) x.1.val m (Nat.le_of_lt_succ x.1.isLt),
      rowFinal]
    exact Fin.sum_univ_eq_sum_range (fun z : ℕ =>
      toeplitz a C (birthSymbol (τ m - τ x.1.val)) x.2 z * rowPsi a I (τ m) j.val z) (B+b)
  simp only [he]
  exact (rowPsi_backward_hasSum a C I hC.2 hI (τ x.1.val) (τ m) j.val x.2).2.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat b)

private theorem rowFinite_gram_inv_entries {a : Rates} {R : ℝ} {C I : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (hI : (0 : ℂ) ∈ I.inside)
    (τ : ℕ → ℝ) (n m b : ℕ) (i j : Fin n) :
    Tendsto (fun B => (forward (rowInitial a C τ n (B + b)) (rowTransfer a C τ (B + b)) m *
      rowFinal a I τ n m (B + b))⁻¹ i j) atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ) i j)) := by
  have h := (rowFinite_gram_inv_tendsto hR hC hI τ n m).comp (tendsto_add_atTop_nat b)
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

/-- The entrywise limit is the propagated basis sum and the strict-time
index subtraction. The finite kernel uses the inverse of its actual Gram. -/
theorem rowFinite_kernel_tendsto {a : Rates} {R : ℝ} {C I : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (hI : (0 : ℂ) ∈ I.inside)
    (τ : ℕ → ℝ) (n m b : ℕ) (x y : Fin (m + 1) × ℕ) (hx : x.2 < b) (hy : y.2 < b) :
    Tendsto (fun B => kernel m (rowInitial a C τ n (B+b)) (rowTransfer a C τ (B+b))
      (rowFinal a I τ n m (B+b)) (siteInBox b B x hx) (siteInBox b B y hy)) atTop
      (𝓝 ((if x.1 < y.1 then -toeplitz a C (birthSymbol (τ y.1.val - τ x.1.val)) x.2 y.2 else 0) +
        ∑ j : Fin n, rowPsi a I (τ x.1.val) j.val x.2 * rowPhi a C (τ y.1.val) j.val y.2)) := by
  let P := if x.1 < y.1 then -toeplitz a C (birthSymbol (τ y.1.val - τ x.1.val)) x.2 y.2 else 0
  have hprop (B : ℕ) :
      (if x.1.val < y.1.val then -transition (rowTransfer a C τ (B+b)) x.1.val y.1.val
          (siteInBox b B x hx).2 (siteInBox b B y hy).2 else 0) = P := by
    by_cases h : x.1 < y.1
    · have hv : x.1.val < y.1.val := h
      simp only [h, hv, ite_true, P]
      rw [rowFinite_transition_eq hR hC τ _ _ _ hv.le]
      rfl
    · have hv : ¬ x.1.val < y.1.val := h
      simp only [P, h, hv, ite_false]
  let L (B : ℕ) (i : Fin n) := blockBackward (rowTransfer a C τ (B + b))
    (rowFinal a I τ n m (B + b)) (siteInBox b B x hx) i
  let G (B : ℕ) := (forward (rowInitial a C τ n (B + b)) (rowTransfer a C τ (B + b)) m *
    rowFinal a I τ n m (B + b))⁻¹
  let H (j : Fin n) := rowPhi a C (τ y.1.val) j.val y.2
  let Llim (i : Fin n) := rowPsi a I (τ x.1.val) i.val x.2
  have hkernel (B : ℕ) : kernel m (rowInitial a C τ n (B+b)) (rowTransfer a C τ (B+b))
      (rowFinal a I τ n m (B+b)) (siteInBox b B x hx) (siteInBox b B y hy) =
        P + ∑ j : Fin n, (∑ i : Fin n, L B i * G B i j) * H j := by
    rw [kernel_apply]
    change (if x.1.val < y.1.val then -transition (rowTransfer a C τ (B+b)) x.1.val y.1.val
        (siteInBox b B x hx).2 (siteInBox b B y hy).2 else 0) + _ = _
    rw [hprop]
    simp only [Matrix.mul_apply, L, G, H, blockForward, siteInBox, rowFinite_forward_eq hR hC]
  simp_rw [hkernel]
  change Tendsto (fun B => P + ∑ j : Fin n, (∑ i : Fin n, L B i * G B i j) * H j) atTop
    (𝓝 (P + ∑ j : Fin n, Llim j * H j))
  apply Tendsto.const_add
  apply tendsto_finsetSum
  intro j _
  apply Tendsto.mul_const
  have hsum : (∑ i : Fin n, Llim i * (1 : Matrix (Fin n) (Fin n) ℂ) i j) = Llim j := by
    simp [Matrix.one_apply, mul_ite]
  rw [← hsum]
  apply tendsto_finsetSum
  intro i _
  exact (rowFinite_backward_tendsto hR hC hI τ n m b x hx i).mul
    (rowFinite_gram_inv_entries hR hC hI τ n m b i j)

end FiniteRowEynardMehta
end InhomogeneousModels
