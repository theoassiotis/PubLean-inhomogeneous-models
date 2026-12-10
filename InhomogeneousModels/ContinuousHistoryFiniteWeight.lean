module

public import InhomogeneousModels.ContinuousHistoryCutoff
public import InhomogeneousModels.ContinuousFiniteSpectral

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace FiniteRowEynardMehta

/-- The recursive finite-chain prefix has exactly the consecutive
transition determinant product used in Proposition 7.11. -/
theorem prefixWeight_eq_product {R : Type*} [CommRing R] {n B : ℕ}
    (A : Matrix (Fin n) (Fin B) R) (T : ℕ → Matrix (Fin B) (Fin B) R)
    {m : ℕ} (h : History n B m) :
    prefixWeight A T m h = (A.submatrix id (h 0).val).det *
      ∏ r : Fin m, ((T (r.val + 1)).submatrix (h r.castSucc).val (h r.succ).val).det := by
  induction m with
  | zero => simp [prefixWeight]
  | succ m ih =>
    rw [prefixWeight,ih,Fin.prod_univ_castSucc]
    simp only [Function.comp_apply,Fin.castSucc_zero,Fin.val_last,Fin.val_castSucc]
    rw [mul_assoc]
    simp only [Fin.castSucc_succ,Fin.succ_last]

/-- The finite Eynard–Mehta weight agrees with the actual unnormalised
continuous history atom. The terminal endpoint determinant is transposed. -/
theorem weight_eq_rowHistoryDetWeight (a : Rates) (C I : Contour) {n m B : ℕ}
    (times : Fin (m + 1) → ℝ≥0) (h : FiniteRowHistory n m B) :
    weight (rowInitial a C (observationTime times) (n + 1) B)
      (rowTransfer a C (observationTime times) B)
      (rowFinal a I (observationTime times) (n + 1) m B) h =
      rowHistoryDetWeight a C I times (liftFiniteHistory h) := by
  rw [weight,prefixWeight_eq_product]
  unfold rowHistoryDetWeight
  have hinitial :
      ((rowInitial a C (observationTime times) (n + 1) B).submatrix id (h 0).val).det =
        (Matrix.of (fun i j : Fin (n + 1) => rowPhi a C (times 0) i.val
          ((liftFiniteHistory h 0).val j))).det := by
    rfl
  have hfinal :
      ((rowFinal a I (observationTime times) (n + 1) m B).submatrix (h (Fin.last m)).val id).det =
        (Matrix.of (fun i j : Fin (n + 1) => rowPsi a I (times (Fin.last m)) i.val
          ((liftFiniteHistory h (Fin.last m)).val j))).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    change rowPsi a I (observationTime times m) i.val (((h (Fin.last m)).val j).val) = _
    rw [show observationTime times m = (times (Fin.last m) : ℝ) from
      observationTime_fin times (Fin.last m)]
    rfl
  rw [hinitial,hfinal]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  unfold rowMinor
  congr 1
  ext i j
  change toeplitz a C
    (birthSymbol (observationTime times (r.val + 1) - observationTime times (r.val + 1 - 1)))
      ((h r.castSucc).val i).val ((h r.succ).val j).val = _
  rw [show r.val + 1 - 1 = r.val by omega,
    show observationTime times (r.val + 1) = (times r.succ : ℝ) from observationTime_fin times r.succ,
    show observationTime times r.val = (times r.castSucc : ℝ) from observationTime_fin times r.castSucc]
  rfl

                                                                        
                                                              
theorem rowHistory_partition_eq_gram_det (a : Rates) (C I : Contour) {n m B : ℕ}
    (times : Fin (m + 1) → ℝ≥0) :
    (∑ h : FiniteRowHistory n m B, rowHistoryDetWeight a C I times (liftFiniteHistory h)) =
      (forward (rowInitial a C (observationTime times) (n + 1) B)
        (rowTransfer a C (observationTime times) B) m *
        rowFinal a I (observationTime times) (n + 1) m B).det := by
  simp_rw [← weight_eq_rowHistoryDetWeight a C I times]
  exact sum_weight _ _ _ m

theorem rowFinite_gram_det_tendsto_one {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times) :
    Tendsto (fun B => (forward (rowInitial a C (observationTime times) (n + 1) B)
      (rowTransfer a C (observationTime times) B) m *
      rowFinal a I (observationTime times) (n + 1) m B).det) atTop (𝓝 1) := by
  have h := continuous_history_mass_tendsto_one hC hI (n := n) times htimes
  simpa only [rowHistory_partition_eq_gram_det] using h

theorem rowFinite_gram_eventually_ne_zero {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times) :
    ∀ᶠ B in atTop, (forward (rowInitial a C (observationTime times) (n + 1) B)
      (rowTransfer a C (observationTime times) B) m *
      rowFinal a I (observationTime times) (n + 1) m B).det ≠ 0 :=
  (rowFinite_gram_det_tendsto_one hC hI times htimes).eventually (eventually_ne_nhds one_ne_zero)

/-- The tested finite Eynard–Mehta sums converge to the original event
probability after division by their actual finite partition. -/
theorem rowFinite_tested_normalized_tendsto {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (test : RowHistory n m → Prop) :
    Tendsto (fun B => ∑ h : FiniteRowHistory n m B, if test (liftFiniteHistory h) then
      weight (rowInitial a C (observationTime times) (n + 1) B)
        (rowTransfer a C (observationTime times) B)
        (rowFinal a I (observationTime times) (n + 1) m B) h /
      (forward (rowInitial a C (observationTime times) (n + 1) B)
        (rowTransfer a C (observationTime times) B) m *
        rowFinal a I (observationTime times) (n + 1) m B).det else 0)
      atTop (𝓝 ((((packedContinuousPathMeasure a) {ω |
        test (readRowHistory n m times ω)}).toReal : ℂ))) := by
  have hnum := continuous_history_det_cutoff_tendsto hC hI times htimes test
  have hden := rowFinite_gram_det_tendsto_one hC hI (n := n) times htimes
  have hlim := hnum.div hden (by norm_num : (1 : ℂ) ≠ 0)
  simp only [div_one] at hlim
  convert hlim using 1
  funext B
  simp only [Pi.div_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hx : test (liftFiniteHistory h)
  · rw [ite_eq_left hx,ite_eq_left hx,weight_eq_rowHistoryDetWeight]
  · rw [ite_eq_right hx,ite_eq_right hx,zero_div]

end FiniteRowEynardMehta
end InhomogeneousModels
