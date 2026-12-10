module

public import InhomogeneousModels.GraphDualityCoherenceFactors
public import InhomogeneousModels.GraphDualityExtremality

                                                                       
                                                                      
                                               
@[expose] public section

open scoped BigOperators
noncomputable section

namespace InhomogeneousModels.GraphDuality

/-- The packed rate product in (22), including the terminal exponent zero. -/
def packedRateProduct (a : Rates) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (a.atSite k) ^ (n - 1 - k)

theorem packedRateProduct_pos (a : Rates) (n : ℕ) : 0 < packedRateProduct a n :=
  Finset.prod_pos (fun k _ => pow_pos (a.atSite_pos k) _)

private theorem packedRateProduct_succ (a : Rates) (n : ℕ) :
    packedRateProduct a (n + 1) = (∏ k ∈ Finset.range n, a.atSite k) * packedRateProduct a n := by
  unfold packedRateProduct
  rw [Finset.prod_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ, mul_comm]

private theorem packed_interlacingRows (n : ℕ) :
    interlacingRows (packedRow (n + 1)) = {packedRow n} := by
  ext x
  rw [mem_interlacingRows, Finset.mem_singleton]
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have hi := h i
    change i.val ≤ x.val i ∧ x.val i < i.val + 1 at hi
    change x.val i = i.val
    omega
  · rintro rfl i
    exact ⟨le_rfl, Nat.lt_succ_self i.val⟩

/-- Equation (116) for the literal weighted dimension. -/
theorem packed_dimension (a : Rates) (n : ℕ) :
    rowH a n (packedRow n) = (packedRateProduct a n)⁻¹ := by
  induction n with
  | zero => simp [packedRateProduct]
  | succ n ih =>
    rw [rowH_succ, packed_interlacingRows n, Finset.sum_singleton, ih,
      packedRateProduct_succ, mul_inv_rev, ← Finset.prod_inv_distrib]
    change (∏ i : Fin n, (a.atSite i.val)⁻¹) * _ = _
    rw [Fin.prod_univ_eq_prod_range (fun k => (a.atSite k)⁻¹) n, mul_comm]

/-- The corrected (22) before taking its real-valued counting mass. -/
def correctedMassComplex (a : Rates) (C : Contour) (f : ℂ → ℂ) {n : ℕ} (y : W n) : ℂ :=
  (rowH a n y : ℂ) * (packedRateProduct a n : ℂ) * rowMinor a C f (packedRow n) y

def correctedMass (a : Rates) (C : Contour) (f : ℂ → ℂ) : RowFamily :=
  fun _ y => (correctedMassComplex a C f y).re

                                                                    
theorem correctedMassComplex_eq_rowHKernel (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {n : ℕ} (y : W n) :
    correctedMassComplex a C f y = rowHKernel a C f (packedRow n) y := by
  rw [correctedMassComplex, rowHKernel, packed_dimension, Complex.ofReal_inv,
    div_inv_eq_mul]

theorem correctedMass_eq_symbolFamily (a : Rates) (C : Contour) (f : ℂ → ℂ) :
    correctedMass a C f = symbolFamily a C f := by
  funext n y
  exact congrArg Complex.re (correctedMassComplex_eq_rowHKernel a C f y)

end InhomogeneousModels.GraphDuality

namespace InhomogeneousModels

                                                                        
                                                                         
                               
def Theorem237 : Prop :=
  ∀ (a : Rates), 1 ≤ a.lower → ∀ (ω : GraphParameters a),
    (∃ (R : ℝ) (C : Contour), 0 < R ∧ ω.beta 0 * R < 1 ∧ RateContour a R C) ∧
    ∀ (R : ℝ) (C : Contour), 0 < R → ω.beta 0 * R < 1 → RateContour a R C →
      GraphDuality.correctedMass a C ω.symbol ∈ (GraphDuality.coherentSet a).extremePoints ℝ

end InhomogeneousModels
