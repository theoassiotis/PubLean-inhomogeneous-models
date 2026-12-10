module

public import KM.Graphical.BlockFirstJump
public import KM.RateLemmas

/-! Detailed balance converts the four mixed-cut graphical arrow rates to
the live lower-row rates in the general Gibbs append generator. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace KM.GeneralGibbs.AdjacentRates

open BlockKernels Graphical Graphical.BlockFlowProbability

private theorem weight_update_ratio {n : ℕ} (w : ℤ → ℝ)
    (x y : Fin n → ℤ) (i : Fin n) (v : ℤ)
    (hy : y = Function.update x i v) (hx : ∀ j, w (x j) ≠ 0) :
    (∏ j, w (y j)) / (∏ j, w (x j)) = w v / w (x i) := by
  classical
  have hother : (∏ j ∈ Finset.univ.erase i, w (y j)) =
      ∏ j ∈ Finset.univ.erase i, w (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hnew : y i = v := by simp [hy]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w (y j)) (Finset.mem_univ i),
    hnew, hother,
    ← Finset.mul_prod_erase Finset.univ (fun j => w (x j)) (Finset.mem_univ i)]
  exact mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun j _ => hx j)

private theorem weighted_rate {u v p q : ℝ} (hu : u ≠ 0) (he : u * p = v * q) :
    v / u * q = p := by
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff hu).2 (he.symm.trans (mul_comm u p))

theorem channel_right (R : Rates) {z : ℤ} (hz : InLattice R.lattice z) :
    channelRate R z .right = R.birth z := by
  unfold channelRate
  exact ite_eq_left hz

theorem channel_left (R : Rates) {z : ℤ} (hz : InLattice R.lattice z) :
    channelRate R z .left = R.death z := by
  unfold channelRate
  exact ite_eq_left hz

theorem up_lower_right_rate (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (a b : UpState R n) (i : Fin n)
    (he : rowInt b.y = Function.update (rowInt a.y) i (rowInt a.y i + 1)) :
    upWeight R b / upWeight R a * channelRate R (rowInt a.y i + 1) .right =
      channelRate (dualRates R) (rowInt a.y i) .right := by
  have ha : InLattice R.lattice (rowInt a.y i) := (a.y.val i).prop
  have hb : InLattice R.lattice (rowInt a.y i + 1) := by
    have hi := congrFun he i
    rw [Function.update_self] at hi
    rw [← hi]
    exact (b.y.val i).prop
  unfold upWeight
  rw [weight_update_ratio _ _ _ _ _ he (fun j => (hR.dualWeight_pos (a.y.val j).prop).ne')]
  rw [channel_right R hb, channel_right (dualRates R) ha]
  exact weighted_rate (hR.dualWeight_pos ha).ne' (hR.dualWeight_detailed_balance ha)

theorem up_lower_left_rate (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (a b : UpState R n) (i : Fin n)
    (he : rowInt b.y = Function.update (rowInt a.y) i (rowInt a.y i - 1)) :
    upWeight R b / upWeight R a * channelRate R (rowInt a.y i) .left =
      channelRate (dualRates R) (rowInt a.y i) .left := by
  have ha : InLattice R.lattice (rowInt a.y i) := (a.y.val i).prop
  have hb : InLattice R.lattice (rowInt a.y i - 1) := by
    have hi := congrFun he i
    rw [Function.update_self] at hi
    rw [← hi]
    exact (b.y.val i).prop
  have hbal := hR.dualWeight_detailed_balance hb
  rw [Int.sub_add_cancel] at hbal
  unfold upWeight
  rw [weight_update_ratio _ _ _ _ _ he (fun j => (hR.dualWeight_pos (a.y.val j).prop).ne')]
  rw [channel_left R ha, channel_left (dualRates R) ha]
  exact weighted_rate (hR.dualWeight_pos ha).ne' hbal.symm

theorem same_lower_right_rate (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (a b : SameState R n) (i : Fin n)
    (he : rowInt b.y = Function.update (rowInt a.y) i (rowInt a.y i + 1)) :
    sameWeight R b / sameWeight R a * channelRate (dualRates R) (rowInt a.y i) .right =
      channelRate R (rowInt a.y i) .right := by
  have ha : InLattice R.lattice (rowInt a.y i) := (a.y.val i).prop
  unfold sameWeight
  rw [weight_update_ratio _ _ _ _ _ he (fun j => (hR.weight_pos (a.y.val j).prop).ne')]
  rw [channel_right (dualRates R) ha, channel_right R ha]
  exact weighted_rate (hR.weight_pos ha).ne' (hR.weight_detailed_balance ha)

theorem same_lower_left_rate (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (a b : SameState R n) (i : Fin n)
    (he : rowInt b.y = Function.update (rowInt a.y) i (rowInt a.y i - 1)) :
    sameWeight R b / sameWeight R a * channelRate (dualRates R) (rowInt a.y i - 1) .left =
      channelRate R (rowInt a.y i) .left := by
  have ha : InLattice R.lattice (rowInt a.y i) := (a.y.val i).prop
  have hb : InLattice R.lattice (rowInt a.y i - 1) := by
    have hi := congrFun he i
    rw [Function.update_self] at hi
    rw [← hi]
    exact (b.y.val i).prop
  have hbal := hR.weight_detailed_balance hb
  rw [Int.sub_add_cancel] at hbal
  unfold sameWeight
  rw [weight_update_ratio _ _ _ _ _ he (fun j => (hR.weight_pos (a.y.val j).prop).ne')]
  rw [channel_left (dualRates R) hb, channel_left R ha]
  exact weighted_rate (hR.weight_pos ha).ne' hbal.symm

end KM.GeneralGibbs.AdjacentRates
