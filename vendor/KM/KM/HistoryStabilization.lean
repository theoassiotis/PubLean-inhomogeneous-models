module

public import KM.PropagatedPolynomialBasis
public import KM.WeightedTransferBounds
public import DetStructures.EynardMehta.BlockHistory

                                                                         
                                                                              

                                                                         
                                                                              
                                                                            
                                                                           
                                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped BigOperators Matrix Topology
namespace KM.HistoryStabilization
open FiniteAlternatingEnsemble PropagatedPolynomialBasis VirtualPolynomialBasis
open WeightedTransferBounds DetStructures.EynardMehta

/-- Concrete real-site history in the actual injection order. -/
def history (R : Rates) (l j y : ℕ) : ℝ :=
  if j ≤ l then
    if j % 2 = 0 then
      ((-1 : ℝ) ^ (j / 2) * R.birth 0 ^ (l / 2 - j / 2)) *
        (Q R (parity l) y).coeff (l / 2 - j / 2)
    else 0
  else 0

/-- A permanent dummy is never a real site, including at the wall. -/
theorem dummyRow_real_zero {B Q : ℕ} (q : Fin Q) (y : Fin B) :
    dummyRow B q (Fin.castAdd Q y) = 0 := by
  have hn : Fin.castAdd Q y ≠ Fin.natAdd B q := by
    intro h
    have hv := congrArg Fin.val h
    have hy := y.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  simp only [dummyRow, ite_eq_right hn]

/-- Real entries of the actual basis at any physical level, transported
through the proved finite-rank equality. -/
theorem basis_real_entry {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q l j : ℕ) (hj : j ≤ l) (hQ : l + 1 ≤ Q)
    (y : Fin B) :
    virtualBasis (phi R B Q) (injection B Q) (l + 1) ⟨j, by omega⟩ (Fin.castAdd Q y) =
      history R l j y.val := by
  by_cases hl : l % 2 = 0
  · have hrank : l + 1 = 2 * (l / 2) + 1 := by omega
    let i : Fin (2 * (l / 2) + 1) := ⟨j, by omega⟩
    rw [virtualBasis_row_congr (phi R B Q) (injection B Q) hrank
      ⟨j, by omega⟩ i rfl (Fin.castAdd Q y)]
    by_cases hi : j % 2 = 0
    · have h := congrFun (original_row_even hR hL B Q (l / 2) i hi) (Fin.castAdd Q y)
      simpa only [history, hj, hi, ite_true, realRow_real, coefficientRow, i,
        parity, hl, Nat.zero_ne_one, decide_false] using h
    · have hi' : i.val % 2 = 1 := by dsimp [i]; omega
      have h := congrFun (original_row_odd hR hL B Q (l / 2) (by omega) i hi')
        (Fin.castAdd Q y)
      simpa only [dummyRow_real_zero, history, hj, hi, ite_true, ite_false] using h
  · have hl' : l % 2 = 1 := by omega
    have hrank : l + 1 = 2 * (l / 2) + 2 := by omega
    let i : Fin (2 * (l / 2) + 2) := ⟨j, by omega⟩
    rw [virtualBasis_row_congr (phi R B Q) (injection B Q) hrank
      ⟨j, by omega⟩ i rfl (Fin.castAdd Q y)]
    by_cases hi : j % 2 = 0
    · have h := congrFun (dual_row_even hR hL B Q (l / 2) i hi) (Fin.castAdd Q y)
      simpa only [history, hj, hi, ite_true, realRow_real, coefficientRow, i,
        parity, hl', decide_true] using h
    · have hi' : i.val % 2 = 1 := by dsimp [i]; omega
      have h := congrFun (dual_row_odd hR hL B Q (l / 2) (by omega) i hi')
        (Fin.castAdd Q y)
      simpa only [dummyRow_real_zero, history, hj, hi, ite_true, ite_false] using h

/-- Exact identification of the actual finite block history at every real
observation, with enough distinct permanent dummy IDs. -/
theorem blockHistory_real_entry {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (D B Q : ℕ) (hQ : D ≤ Q)
    (j l : Fin D) (y : Fin B) :
    blockHistory (phi R B Q) (injection B Q) j (l, Fin.castAdd Q y) =
      history R l.val j.val y.val := by
  by_cases hj : j.val ≤ l.val
  · simp only [blockHistory, hj, dite_eq_left]
    exact basis_real_entry hR hL B Q l.val j.val hj (by have := l.isLt; omega) y
  · simp [blockHistory, history, hj]

/-- Actual finite block-history observation, extended by zero when the
natural site lies outside the spatial cutoff. -/
def cutoffHistory (R : Rates) (D B Q : ℕ) (j l : Fin D) (y : ℕ) : ℝ :=
  if hy : y < B then
    blockHistory (phi R B Q) (injection B Q) j (l, Fin.castAdd Q ⟨y, hy⟩)
  else 0

/-- The stabilization threshold is uniform over all adequate dummy paddings. -/
theorem cutoffHistory_eventually_eq_uniform {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (D : ℕ) (j l : Fin D) (y : ℕ) :
    ∀ᶠ B in atTop, ∀ Q, D ≤ Q → cutoffHistory R D B Q j l y = history R l.val j.val y := by
  filter_upwards [eventually_ge_atTop (y + 1)] with B hB Q hQ
  have hy : y < B := by omega
  simp only [cutoffHistory, dite_eq_left hy]
  exact blockHistory_real_entry hR hL D B Q hQ j l ⟨y, hy⟩

theorem cutoffHistory_eventually_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (D Q : ℕ) (hQ : D ≤ Q)
    (j l : Fin D) (y : ℕ) :
    (fun B => cutoffHistory R D B Q j l y) =ᶠ[atTop]
      (fun _ => history R l.val j.val y) := by
  filter_upwards [cutoffHistory_eventually_eq_uniform hR hL D j l y] with B hB
  exact hB Q hQ

/-- Actual real-site block history converges with no cutoff or analytic
premise supplied. -/
theorem cutoffHistory_tendsto {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (D Q : ℕ) (hQ : D ≤ Q)
    (j l : Fin D) (y : ℕ) :
    Tendsto (fun B => cutoffHistory R D B Q j l y) atTop
      (𝓝 (history R l.val j.val y)) :=
  (tendsto_congr' (cutoffHistory_eventually_eq hR hL D Q hQ j l y)).2 tendsto_const_nhds

#print axioms basis_real_entry
#print axioms blockHistory_real_entry
#print axioms cutoffHistory_tendsto

end KM.HistoryStabilization
