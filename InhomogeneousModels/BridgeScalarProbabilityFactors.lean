module

public import InhomogeneousModels.BridgeScalarParametersRates
public import InhomogeneousModels.RowKilledDiscrete
public import InhomogeneousModels.BlockToeplitzBridge

/-! Scalar, chronological factors of Definition 2.49. Geometric killing here
is disjointness of the closed staircase intervals, including their endpoints,
exactly as in Figure 7 and Proposition 4.5. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeScalar

/-- The literal p=1 matrix symbol, without a change of scalar variable. -/
def scalarSymbol (f : ℂ → ℂ) : BlockToeplitz.Symbol 1 := fun z _ _ => f z

@[simp] theorem scalarSymbol_flat (a : Rates) (C : Contour) (f : ℂ → ℂ) (x y : ℕ) :
    BlockToeplitz.flat a C (scalarSymbol f) x y = toeplitz a C f x y := by
  simpa only [Nat.mul_one, Fin.val_zero, Nat.add_zero, scalarSymbol] using
    BlockToeplitz.flat_apply_blockIndices a C (scalarSymbol f) x y (0 : Fin 1) (0 : Fin 1)

@[simp] theorem scalarSymbol_rowMinor (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {n : ℕ} (x y : W n) :
    BlockToeplitzBridge.rowMinor a C (scalarSymbol f) x y = rowMinor a C f x y := by
  simp only [BlockToeplitzBridge.rowMinor, rowMinor, scalarSymbol_flat]
  congr 1

/-- Strict holding probability for every Bernoulli factor follows from the
source parameter assumptions, including the low-parameter branch. -/
theorem bernoulli_strict_upper {A B T : ℕ} {a : Rates} {c : ℝ}
    {α : Fin A → ℝ} {β : Fin B → ℝ} {t : Fin T → ℝ} {H : Finset (Fin A)}
    (hc : 0 < c) (hc3 : c < 1/3) (ha : CoreBounds a c) (h : Bounds c α β t H)
    (i : Fin A) : α i * a.upper < 1 := by
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have hal : α i*(1+c)<1 := by
    by_cases hi : i∈H
    · exact (hp.2.2.2.1 i hi).2
    · have hh := hp.2.2.2.2.1 i hi
      have hlt : α i < 1/2 := by
        have ha1 := alpha_lt_one hc hc3 h i
        nlinarith
      have hn := h.1 i
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1/3-c) hn]
  exact (mul_le_mul_of_nonneg_left ha.2 (h.1 i)).trans_lt hal

/-- Source-compatible positive witness: selected Bernoulli strips move every
particle by one, all other strips hold every particle. -/
def PositiveChoice (a : Rates) (step : DiscreteStep) (chosen : Prop) : Prop :=
  match step with
  | .bernoulli α => 0 ≤ α ∧ α*a.upper < 1 ∧ (chosen → 0 < α)
  | .geometric β => 0 ≤ β ∧ ¬chosen

/-- The cumulative count of the designated high Bernoulli factors. -/
def chosenCount (H : Finset ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if i ∈ H then 1 else 0

@[simp] theorem chosenCount_zero (H : Finset ℕ) : chosenCount H 0 = 0 := by
  simp [chosenCount]

@[simp] theorem chosenCount_succ (H : Finset ℕ) (r : ℕ) :
    chosenCount H (r+1) = chosenCount H r + if r ∈ H then 1 else 0 := by
  unfold chosenCount
  rw [Finset.sum_range_succ]

theorem chosenCount_eq_card {H : Finset ℕ} {r : ℕ} (hH : H ⊆ Finset.range r) :
    chosenCount H r = H.card := by
  have he : (Finset.range r).filter (fun i => i∈H) = H := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hi => ⟨hH hi,hi⟩⟩
  simp [chosenCount, Finset.inter_eq_right.mpr hH]

theorem killedMass_terminal_choice_pos (a : Rates) (step : DiscreteStep) (chosen : Prop)
    (hc : PositiveChoice a step chosen) (n s : ℕ) :
    0 < KilledDiscrete.killedMass a step
      (BlockToeplitzBridge.terminalRow n s).val
      (BlockToeplitzBridge.terminalRow n (s + if chosen then 1 else 0)).val := by
  classical
  cases step with
  | bernoulli α =>
    obtain ⟨hα, hstrict, hchosen⟩ := hc
    have hs : KilledDiscrete.SurvivesStep (.bernoulli α)
        (BlockToeplitzBridge.terminalRow n s).val
        (BlockToeplitzBridge.terminalRow n (s + if chosen then 1 else 0)).val :=
      ⟨(BlockToeplitzBridge.terminalRow n s).property,
        (BlockToeplitzBridge.terminalRow n _).property⟩
    rw [KilledDiscrete.killedMass, ite_eq_left hs]
    apply Finset.prod_pos
    intro i _
    change 0 < bernoulliMass a α (s+i.val) ((s+if chosen then 1 else 0)+i.val)
    by_cases hh : chosen
    · simp only [ite_eq_left hh]
      rw [show s+1+i.val = (s+i.val)+1 by omega]
      simp only [bernoulliMass, ite_eq_left rfl]
      exact mul_pos (hchosen hh) (a.atSite_pos _)
    · simp only [ite_eq_right hh, Nat.add_zero]
      have hne : s+i.val ≠ s+i.val+1 := by omega
      simp only [bernoulliMass, ite_eq_right hne, ite_eq_left rfl]
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (a.le_upper _) hα).trans_lt hstrict)
  | geometric β =>
    obtain ⟨hβ,hnot⟩ := hc
    simp only [ite_eq_right hnot, Nat.add_zero]
    have hs : KilledDiscrete.SurvivesStep (.geometric β)
        (BlockToeplitzBridge.terminalRow n s).val
        (BlockToeplitzBridge.terminalRow n s).val := by
      exact ⟨(BlockToeplitzBridge.terminalRow n s).property,
        (KilledDiscrete.staircase_survives_iff_interlaces _ _
          (BlockToeplitzBridge.terminalRow n s).property).mpr
          ⟨fun _ => le_rfl, fun _ _ hij => (BlockToeplitzBridge.terminalRow n s).property hij⟩⟩
    rw [KilledDiscrete.killedMass, ite_eq_left hs]
    apply Finset.prod_pos
    intro i _
    change 0 < geometricMass a β (s+i.val) (s+i.val)
    simp only [geometricMass, le_refl, ite_true, geometricTail, Finset.Ico_self,
      Finset.prod_empty, one_div]
    exact inv_pos.mpr (KilledDiscrete.geometric_denominator_pos a hβ _)

end InhomogeneousModels.BridgeScalar
