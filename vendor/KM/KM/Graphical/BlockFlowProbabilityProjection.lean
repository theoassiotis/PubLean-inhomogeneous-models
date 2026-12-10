module

public import KM.Graphical.BlockFlowProbabilityBackwardAtoms
public import KM.Graphical.BlockFlowProbabilityHomogeneous
public import KM.Reversibility

/-! Proposition 2.11 for the actual common-clock probability kernels.
Reversibility of the literal Karlin–McGregor determinants removes the
y-weight ratio from the backward endpoint projection. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockFlowProbability
open InfiniteFlow BlockKernels Reversibility
open UnboundedKilledPaths (chamberIntegers)

/-- Product of the reversible one-particle weights on a chamber. -/
def chamberWeight (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) : ℝ :=
  ∏ i, rateWeight R dual (rowInt x i)

theorem chamberWeight_pos (R : Rates) (hR : PositiveRates R) (dual : Bool) {n : ℕ}
    (x : Chamber R.lattice n) : 0 < chamberWeight R dual x :=
  Finset.prod_pos fun i _ => rateWeight_pos R hR dual _ (x.val i).property

/-- The determinant version of detailed balance for both parities. -/
theorem kmDet_balance (R : Rates) (hR : PositiveRates R) (dual : Bool) {n : ℕ}
    (t : ℝ) (x y : Chamber R.lattice n) :
    chamberWeight R dual x * kmDet R dual t x y =
      chamberWeight R dual y * kmDet R dual t y x := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => transition R dual t (x.val i) (y.val j)
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => transition R dual t (y.val i) (x.val j)
  let wx := fun i => rateWeight R dual (rowInt x i)
  let wy := fun i => rateWeight R dual (rowInt y i)
  have hM : Matrix.diagonal wx * A = B.transpose * Matrix.diagonal wy := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    have h := congrArg ENNReal.toReal (transitionMass_balance R hR dual t (x.val i) (y.val j))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (rateWeight_pos R hR dual _ (x.val i).property).le,
      ENNReal.toReal_ofReal (rateWeight_pos R hR dual _ (y.val j).property).le] at h
    exact h.trans (mul_comm _ _)
  have h := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_transpose,
    mul_comm B.det] at h
  exact h

private theorem ofReal_ratio_mul_reverse (R : Rates) (hR : PositiveRates R) (dual : Bool)
    {n : ℕ} (t : ℝ) (x y : Chamber R.lattice n) :
    ENNReal.ofReal (chamberWeight R dual y / chamberWeight R dual x) *
      ENNReal.ofReal (kmDet R dual t y x) = ENNReal.ofReal (kmDet R dual t x y) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (chamberWeight_pos R hR dual y).le
    (chamberWeight_pos R hR dual x).le), div_mul_eq_mul_div₀, ← kmDet_balance R hR dual t x y,
    mul_div_cancel_left₀ _ (chamberWeight_pos R hR dual x).ne']

/-- Proposition 2.11 (20) in nonnegative kernel notation. The upward
two-level transition projected to y is the dual killed semigroup. -/
theorem proposition211_up_mass (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) (y' : Chamber R.lattice n) :
    (∑' b : {b : UpState R n // b.y = y'}, upJointMass R 0 t a b.val) =
      ENNReal.ofReal (kmDet R true t a.y y') := by
  rw [upJointMass_y_marginal R hA 0 t le_rfl t.2, upYEvent_eq_kmDet R hA t]
  exact ofReal_ratio_mul_reverse R hA.1 true t a.y y'

/-- Proposition 2.11 (21) in nonnegative kernel notation. The same-level
two-level transition projected to y is the original killed semigroup. -/
theorem proposition211_same_mass (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) (y' : Chamber R.lattice n) :
    (∑' b : {b : SameState R n // b.y = y'}, sameJointMass R 0 t a b.val) =
      ENNReal.ofReal (kmDet R false t a.y y') := by
  rw [sameJointMass_y_marginal R hA 0 t le_rfl t.2, sameYEvent_eq_kmDet R hA t]
  exact ofReal_ratio_mul_reverse R hA.1 false t a.y y'

/-- Proposition 2.11 (20) with the summable real transition kernel. -/
theorem proposition211_up (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) (y' : Chamber R.lattice n) :
    HasSum (fun b : {b : UpState R n // b.y = y'} => upJointKernel R 0 t a b.val)
      (kmDet R true t a.y y') := by
  let f := fun b : {b : UpState R n // b.y = y'} => upJointMass R 0 t a b.val
  have hf : (∑' b, f b) = ENNReal.ofReal (kmDet R true t a.y y') := proposition211_up_mass R hA t a y'
  have hfin : (∑' b, f b) ≠ ∞ := hf ▸ ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun b => ENNReal.ne_top_of_tsum_ne_top hfin b), hf,
    ENNReal.toReal_ofReal (CoalescingCDF.kmDet_nonneg R hA true a.y y' t)] at h
  refine h.congr_fun fun b => ?_
  change _ = (upJointMass R 0 t a b.val).toReal
  rw [← upJointMass_ofReal R hA.1, ENNReal.toReal_ofReal (upJointKernel_nonnegative R hA.1 0 t a b.val)]

/-- Proposition 2.11 (21) with the summable real transition kernel. -/
theorem proposition211_same (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) (y' : Chamber R.lattice n) :
    HasSum (fun b : {b : SameState R n // b.y = y'} => sameJointKernel R 0 t a b.val)
      (kmDet R false t a.y y') := by
  let f := fun b : {b : SameState R n // b.y = y'} => sameJointMass R 0 t a b.val
  have hf : (∑' b, f b) = ENNReal.ofReal (kmDet R false t a.y y') := proposition211_same_mass R hA t a y'
  have hfin : (∑' b, f b) ≠ ∞ := hf ▸ ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun b => ENNReal.ne_top_of_tsum_ne_top hfin b), hf,
    ENNReal.toReal_ofReal (CoalescingCDF.kmDet_nonneg R hA false a.y y' t)] at h
  refine h.congr_fun fun b => ?_
  change _ = (sameJointMass R 0 t a b.val).toReal
  rw [← sameJointMass_ofReal R hA.1, ENNReal.toReal_ofReal (sameJointKernel_nonnegative R hA.1 0 t a b.val)]

/-- The killed Karlin–McGregor row sum is the probability of a live shared
endpoint, since distinct live chambers yield disjoint endpoint events. -/
theorem kmDet_mass_row_le_one (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (t : ℝ≥0) (x : Chamber R.lattice n) :
    (∑' y : Chamber R.lattice n, ENNReal.ofReal (kmDet R dual t x y)) ≤ 1 := by
  let A := activeRates R dual
  let C := fun y : Chamber R.lattice n =>
    {ω | (fun i => flow A 0 t (chamberIntegers x i) ω) = chamberIntegers y}
  have he (y : Chamber R.lattice n) :=
    (SharedKMCoupling.endpoint_eq_kmDet R hA dual x y t t.2).symm
  have hd : Pairwise (fun y z => Disjoint (C y) (C z)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro ω hy hz
    apply hyz
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (hy.symm.trans hz) i
  have hm (y : Chamber R.lattice n) : MeasurableSet (C y) := by
    change MeasurableSet {ω | (fun i => flow A 0 t (chamberIntegers x i) ω) = chamberIntegers y}
    simp only [funext_iff, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      flow_measurable A 0 t (chamberIntegers x i) (measurableSet_singleton _)
  calc
    (∑' y, ENNReal.ofReal (kmDet R dual t x y)) = ∑' y, law A (C y) := tsum_congr he
    _ = law A (⋃ y, C y) := (measure_iUnion hd hm).symm
    _ ≤ 1 := prob_le_one

/-- Sub-Markov mass bound for the upward probability kernel. -/
theorem upJointMass_row_le_one (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) : (∑' b, upJointMass R 0 t a b) ≤ 1 := by
  rw [upJointMass_row R hA 0 t le_rfl t.2]
  exact le_trans (le_of_eq (tsum_congr fun y' => by
    rw [upYEvent_eq_kmDet R hA t]
    exact ofReal_ratio_mul_reverse R hA.1 true t a.y y')) (kmDet_mass_row_le_one R hA true t a.y)

/-- Sub-Markov mass bound for the same-level probability kernel. -/
theorem sameJointMass_row_le_one (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) : (∑' b, sameJointMass R 0 t a b) ≤ 1 := by
  rw [sameJointMass_row R hA 0 t le_rfl t.2]
  exact le_trans (le_of_eq (tsum_congr fun y' => by
    rw [sameYEvent_eq_kmDet R hA t]
    exact ofReal_ratio_mul_reverse R hA.1 false t a.y y')) (kmDet_mass_row_le_one R hA false t a.y)

#print axioms kmDet_balance
#print axioms proposition211_up
#print axioms proposition211_same
#print axioms upJointMass_row_le_one
#print axioms sameJointMass_row_le_one
end KM.Graphical.BlockFlowProbability
