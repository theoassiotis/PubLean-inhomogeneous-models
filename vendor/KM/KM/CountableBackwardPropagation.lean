module

public import KM.WeightedTransferBounds
public import KM.TransferStabilization
public import Mathlib.Analysis.Normed.Group.Tannery

                                                                            
                                                                       
                                                                         
                                                               

                                                        
                                                                          
                                                                             
                                                                            
                                                                              
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.CountableBackwardPropagation
open WeightedMomentBounds WeightedTransferBounds FiniteTransferPropagation SpectralCoefficients

/-- The untruncated finite-path transfer times the actual terminal moment. -/
def backwardTerm (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (p : Polynomial ℝ) (x b : ℕ) : ℝ :=
  natProduct E.rates l m x b * moment E (parity (l + m)) t p b

/-- The infinite-domain coefficient inherits the uniform finite-window bound
by choosing an actual window containing both endpoints. -/
theorem natProduct_entry_bound (E : BoundedPaths.Environment) (l m x b : ℕ) :
    |natProduct E.rates l m x b| ≤
      growthConstant E.rates ^ m * (Q E.rates (parity (l + m)) b).eval (-1) := by
  let B := max x b + 1
  have hx : x < B := by dsimp [B]; omega
  have hb : b < B := by dsimp [B]; omega
  rw [natProduct_eq_finiteproduct E.rates B l m x b hx hb]
  exact product_entry_bound E.positive E.halfLine B l m ⟨x, hx⟩ ⟨b, hb⟩

theorem backwardTerm_bound (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (p : Polynomial ℝ) (x b : ℕ) :
    |backwardTerm E l m t p x b| ≤ terminalMajorant E l m t p b := by
  let B := max x b + 1
  have hx : x < B := by dsimp [B]; omega
  have hb : b < B := by dsimp [B]; omega
  unfold backwardTerm
  rw [natProduct_eq_finiteproduct E.rates B l m x b hx hb]
  exact product_moment_bound E B l m t p ⟨x, hx⟩ ⟨b, hb⟩

/-- Actual absolute summability, with no convergence assumption supplied. -/
theorem backwardTerm_summable (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    Summable (backwardTerm E l m t p x) := by
  apply (terminalMajorant_summable E l m t ht p).of_norm_bounded
  intro b
  simpa only [Real.norm_eq_abs] using backwardTerm_bound E l m t p x b

/-- The actual countable backward terminal propagation. -/
def backward (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (p : Polynomial ℝ) (x : ℕ) : ℝ :=
  ∑' b, backwardTerm E l m t p x b

theorem backward_hasSum (E : BoundedPaths.Environment) (l m : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    HasSum (backwardTerm E l m t p x) (backward E l m t p x) :=
  (backwardTerm_summable E l m t ht p x).hasSum

/-- Pointwise equality holds as soon as both natural endpoints are inside
the spatial cutoff. -/
theorem cutoffBackwardTerm_eventually_eq (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (p : Polynomial ℝ) (x b : ℕ) :
    (fun B => cutoffBackwardTerm E B l m t p x b) =ᶠ[atTop]
      (fun _ => backwardTerm E l m t p x b) := by
  filter_upwards [eventually_ge_atTop (max x b + 1)] with B hB
  have hx : x < B := by omega
  have hb : b < B := by omega
  simp only [cutoffBackwardTerm, dite_eq_left hx, dite_eq_left hb, finiteproduct_eq_natProduct,
    backwardTerm]

theorem cutoffBackwardTerm_tendsto (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (p : Polynomial ℝ) (x b : ℕ) :
    Tendsto (fun B => cutoffBackwardTerm E B l m t p x b) atTop
      (𝓝 (backwardTerm E l m t p x b)) :=
  (tendsto_congr' (cutoffBackwardTerm_eventually_eq E l m t p x b)).2 tendsto_const_nhds

/-- Tannery applies to the actual zero-extended finite-window summands. -/
theorem cutoffBackwardTerm_tsum_tendsto (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    Tendsto (fun B => ∑' b, cutoffBackwardTerm E B l m t p x b) atTop
      (𝓝 (backward E l m t p x)) := by
  exact tendsto_tsum_of_dominated_convergence (terminalMajorant_summable E l m t ht p)
    (fun b => cutoffBackwardTerm_tendsto E l m t p x b)
    (Filter.Eventually.of_forall fun B b => by
      simpa only [Real.norm_eq_abs] using cutoffBackwardTerm_bound E B l m t p x b)

/-- The literal finite terminal matrix sum, zero when its starting natural
site is outside the finite window. -/
def finiteBackward (E : BoundedPaths.Environment) (B l m : ℕ) (t : ℝ)
    (p : Polynomial ℝ) (x : ℕ) : ℝ :=
  if hx : x < B then ∑ b : Fin B,
    product E.rates B l m ⟨x, hx⟩ b * moment E (parity (l + m)) t p b.val
  else 0

theorem finiteBackward_eq_tsum_cutoff (E : BoundedPaths.Environment) (B l m : ℕ)
    (t : ℝ) (p : Polynomial ℝ) (x : ℕ) :
    finiteBackward E B l m t p x = ∑' b, cutoffBackwardTerm E B l m t p x b := by
  calc
    _ = ∑ b : Fin B, cutoffBackwardTerm E B l m t p x b.val := by
      by_cases hx : x < B
      · simp only [finiteBackward, dite_eq_left hx]
        apply Finset.sum_congr rfl
        intro b hb
        simp only [cutoffBackwardTerm, dite_eq_left hx, dite_eq_left b.isLt]
      · simp [finiteBackward, cutoffBackwardTerm, hx]
    _ = ∑ b ∈ Finset.range B, cutoffBackwardTerm E B l m t p x b :=
      Fin.sum_univ_eq_sum_range _ _
    _ = _ := (tsum_eq_sum (s := Finset.range B) (fun b hb => by
      have hb' : ¬ b < B := by simpa only [Finset.mem_range] using hb
      simp [cutoffBackwardTerm, hb'])).symm

/-- The actual finite backward terminal sums converge to the actual
absolutely summable countable propagation. All lengths, sites and nonnegative
times are included; there is no separate wall or zero-step premise. -/
theorem finiteBackward_tendsto (E : BoundedPaths.Environment) (l m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (x : ℕ) :
    Tendsto (fun B => finiteBackward E B l m t p x) atTop
      (𝓝 (backward E l m t p x)) := by
  simp_rw [finiteBackward_eq_tsum_cutoff]
  exact cutoffBackwardTerm_tsum_tendsto E l m t ht p x

/-- Zero transfer steps retain the actual terminal moment. -/
theorem backward_zero (E : BoundedPaths.Environment) (l : ℕ) (t : ℝ)
    (p : Polynomial ℝ) (x : ℕ) :
    backward E l 0 t p x = moment E (parity l) t p x := by
  simp [backward, backwardTerm, natProduct, intervalProduct]

#print axioms backwardTerm_summable
#print axioms backward_hasSum
#print axioms cutoffBackwardTerm_tsum_tendsto
#print axioms finiteBackward_tendsto

end KM.CountableBackwardPropagation
