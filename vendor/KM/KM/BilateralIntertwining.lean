module

public import KM.BilateralMinimalSemigroup
public import KM.BilateralFiniteKarlinMcGregor
public import KM.IntegerCauchyBinet
public import KM.UpIntertwining

/-! Bilateral source intertwinings from the actual minimal transition kernels.
Entry sums converge by real row bounds and weighted reversibility. Ordered
integer Cauchy--Binet supplies both chamber sums. Actual one-particle Siegmund
duality is an explicit input; no killed-path determinant identity is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped ENNReal BigOperators Topology
namespace KM.BilateralIntertwining
open LinkIntertwining UpIntertwining

abbrev IntOrdered := IntegerCauchyBinet.IntOrdered

def liveEquiv (R : Rates) (hL : R.lattice = .bilateral) : ℤ ≃ Site R.lattice where
  toFun k := ⟨k, Or.inl hL⟩
  invFun k := k.val
  left_inv _ := rfl
  right_inv _ := rfl

abbrev liveSite (R : Rates) (hL : R.lattice = .bilateral) (k : ℤ) : Site R.lattice :=
  liveEquiv R hL k

def sourceOrdered (R : Rates) (hL : R.lattice = .bilateral) {n : ℕ} (z : IntOrdered n) :
    Chamber R.lattice n := ⟨fun i => liveSite R hL (z.val i), z.property⟩

def sourceOrderedEquiv (R : Rates) (hL : R.lattice = .bilateral) (n : ℕ) :
    IntOrdered n ≃ Chamber R.lattice n where
  toFun := sourceOrdered R hL
  invFun x := ⟨fun i => (x.val i).val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem transition_nonneg (R : Rates) (dual : Bool) (t : ℝ) (x y : Site R.lattice) :
    0 ≤ transition R dual t x y := ENNReal.toReal_nonneg

theorem transition_summable (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    Summable (fun k : ℤ => transition R dual t x (liveSite R hL k)) :=
  (BilateralMinimalSemigroup.transition_summable hR hL hN dual t ht x).comp_injective
    (liveEquiv R hL).injective

theorem original_balance (R : Rates) (hR : PositiveRates R) (t : ℝ)
    (x y : Site R.lattice) :
    weight R x.val * transition R false t x y =
      weight R y.val * transition R false t y x := by
  have h := congrArg ENNReal.toReal
    (Reversibility.transitionMass_balance R hR false t x y)
  simp only [ENNReal.toReal_mul, Reversibility.rateWeight, Bool.false_eq_true,
    ite_false, ENNReal.toReal_ofReal (hR.weight_pos x.property).le,
    ENNReal.toReal_ofReal (hR.weight_pos y.property).le] at h
  exact h

theorem dual_balance (R : Rates) (hR : PositiveRates R) (t : ℝ)
    (x y : Site R.lattice) :
    dualWeight R x.val * transition R true t x y =
      dualWeight R y.val * transition R true t y x := by
  have h := congrArg ENNReal.toReal
    (Reversibility.transitionMass_balance R hR true t x y)
  simp only [ENNReal.toReal_mul, Reversibility.rateWeight, ite_eq_left True.intro,
    ENNReal.toReal_ofReal (hR.dualWeight_pos x.property).le,
    ENNReal.toReal_ofReal (hR.dualWeight_pos y.property).le] at h
  exact h

/-- Total positivity passes from the actual finite killed boxes to the source
minimal entries by continuity of the determinant. -/
theorem kmDet_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    0 ≤ kmDet R dual t x y := by
  let D : ℕ → Matrix (Fin n) (Fin n) ℝ := fun B i j =>
    finiteTransition R dual B t (x.val i).val (y.val j).val
  have hD : Tendsto D atTop (𝓝 (fun i j => transition R dual t (x.val i) (y.val j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      BilateralMinimalSemigroup.finiteTransition_tendsto hR hL hN dual t ht (x.val i) (y.val j)
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp hD
  exact ge_of_tendsto hd (Filter.Eventually.of_forall fun B =>
    BilateralFiniteKarlinMcGregor.finiteTransition_det_nonneg R hR hL dual B t ht x y)

theorem same_left_entry_summable (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .bilateral) (hN : NaturalBilateral R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    Summable (fun k : ℤ => transition R true t x (liveSite R hL k) *
      orderLink R (liveSite R hL k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (transition_nonneg R true t _ _)
      (orderLink_nonneg R hR _ _))
    (fun k => ?_)
    ((transition_summable R hR hL hN true t ht x).mul_right (weight R y.val))
  by_cases h : y ≤ liveSite R hL k
  · simp [orderLink, h]
  · simp only [orderLink, ite_eq_right h, mul_zero]
    exact mul_nonneg (transition_nonneg R true t _ _)
      (hR.weight_pos y.property).le

theorem same_right_entry_summable (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    Summable (fun k : ℤ => orderLink R x (liveSite R hL k) *
      transition R false t (liveSite R hL k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (orderLink_nonneg R hR _ _)
      (transition_nonneg R false t _ _)) (fun k => ?_)
    ((transition_summable R hR hL hN false t ht y).mul_left (weight R y.val))
  by_cases h : liveSite R hL k ≤ x
  · simp only [orderLink, ite_eq_left h, mul_one]
    exact le_of_eq (original_balance R hR t _ y)
  · simp only [orderLink, ite_eq_right h, mul_zero, zero_mul]
    exact mul_nonneg (hR.weight_pos y.property).le (transition_nonneg R false t _ _)


/-- The common one-particle convolution entry, with explicit convergence on
both sides rather than equality of divergent totalized real sums. -/
theorem oneParticle_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (hS : SiegmundDuality R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    HasSum (fun k : ℤ => orderLink R x (liveSite R hL k) *
      transition R false t (liveSite R hL k) y)
      (∑' k : ℤ, transition R true t x (liveSite R hL k) *
        orderLink R (liveSite R hL k) y) := by
  have hsL := same_left_entry_summable R hR hL hN t ht x y
  have hsR := same_right_entry_summable R hR hL hN t ht x y
  have hnL (k : ℤ) : 0 ≤ transition R true t x (liveSite R hL k) *
      orderLink R (liveSite R hL k) y :=
    mul_nonneg (transition_nonneg R true t _ _)
      (orderLink_nonneg R hR _ _)
  have hnR (k : ℤ) : 0 ≤ orderLink R x (liveSite R hL k) *
      transition R false t (liveSite R hL k) y :=
    mul_nonneg (orderLink_nonneg R hR _ _)
      (transition_nonneg R false t _ _)
  apply hsR.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnR) (tsum_nonneg hnL)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hnR hsR, ENNReal.ofReal_tsum_of_nonneg hnL hsL]
  simp_rw [ENNReal.ofReal_mul (orderLink_nonneg R hR _ _),
    ENNReal.ofReal_mul (transition_nonneg R true t _ _), ofReal_orderLink]
  have hfinite := BilateralMinimalSemigroup.transition_finite hR hL hN
  simp_rw [transition, ENNReal.ofReal_toReal (hfinite false t ht _ _),
    ENNReal.ofReal_toReal (hfinite true t ht _ _)]
  have h := oneParticle_link R hR hS t ht x y
  rw [← (liveEquiv R hL).tsum_eq,
    ← (liveEquiv R hL).tsum_eq] at h
  exact h.symm

/-- Both same-size chamber convolutions converge to the same finite
one-particle convolution determinant. Nonnegative countable Cauchy--Binet
supplies all chamber summability; no limit or determinant adapter is assumed. -/
theorem same_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (hS : SiegmundDuality R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : IntOrdered n => kmDet R true t x (sourceOrdered R hL z) *
        linkSame R (sourceOrdered R hL z) y) c ∧
      HasSum (fun z : IntOrdered n => linkSame R x (sourceOrdered R hL z) *
        kmDet R false t (sourceOrdered R hL z) y) c := by
  let A : Matrix (Fin n) ℤ ℝ :=
    fun i k => transition R true t (x.val i) (liveSite R hL k)
  let B : Matrix ℤ (Fin n) ℝ :=
    fun k j => orderLink R (liveSite R hL k) (y.val j)
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑' k, A i k * B k j
  let D : Matrix (Fin n) ℤ ℝ :=
    fun i k => orderLink R (x.val i) (liveSite R hL k)
  let F : Matrix ℤ (Fin n) ℝ :=
    fun k j => transition R false t (liveSite R hL k) (y.val j)
  have hentryL (i j : Fin n) : HasSum (fun k => A i k * B k j) (C i j) :=
    (same_left_entry_summable R hR hL hN t ht (x.val i) (y.val j)).hasSum
  have hentryR (i j : Fin n) : HasSum (fun k => D i k * F k j) (C i j) :=
    oneParticle_hasSum R hR hL hN hS t ht (x.val i) (y.val j)
  have hnL (z : IntOrdered n) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet R true t x (sourceOrdered R hL z) *
      (Matrix.of fun i j => orderLink R ((sourceOrdered R hL z).val i) (y.val j)).det
    rw [det_orderLink]
    exact mul_nonneg (kmDet_nonneg R hR hL hN true n t ht _ _) (linkSame_nonneg R hR _ _)
  have hnR (z : IntOrdered n) :
      0 ≤ (Matrix.of fun i j => D i (z.val j)).det *
        (Matrix.of fun i j => F (z.val i) j).det := by
    change 0 ≤ (Matrix.of fun i j => orderLink R (x.val i)
      ((sourceOrdered R hL z).val j)).det * kmDet R false t (sourceOrdered R hL z) y
    rw [det_orderLink]
    exact mul_nonneg (linkSame_nonneg R hR _ _)
      (kmDet_nonneg R hR hL hN false n t ht _ _)
  have hsL := IntegerCauchyBinet.determinant_comp A B C hentryL hnL
  have hsR := IntegerCauchyBinet.determinant_comp D F C hentryR hnR
  refine ⟨C.det, ?_, ?_⟩
  · convert hsL using 1
    funext z
    change _ = kmDet R true t x (sourceOrdered R hL z) *
      (Matrix.of fun i j => orderLink R ((sourceOrdered R hL z).val i) (y.val j)).det
    rw [det_orderLink]
  · convert hsR using 1
    funext z
    change _ = (Matrix.of fun i j => orderLink R (x.val i)
      ((sourceOrdered R hL z).val j)).det * kmDet R false t (sourceOrdered R hL z) y
    rw [det_orderLink]

/-- The full same-size half of source Theorem 1.1 for the explicitly named
positive bilateral case, conditional on actual one-particle Siegmund duality. -/
theorem intertwiningSame (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (hS : SiegmundDuality R) : IntertwiningSame R := by
  intro n t ht x y
  obtain ⟨c, hsL, hsR⟩ := same_hasSum R hR hL hN hS n t ht x y
  unfold compose
  rw [← (sourceOrderedEquiv R hL n).tsum_eq, ← (sourceOrderedEquiv R hL n).tsum_eq]
  have hnL (z : IntOrdered n) :
      0 ≤ kmDet R true t x (sourceOrdered R hL z) * linkSame R (sourceOrdered R hL z) y :=
    mul_nonneg (kmDet_nonneg R hR hL hN true n t ht _ _) (linkSame_nonneg R hR _ _)
  have hnR (z : IntOrdered n) :
      0 ≤ linkSame R x (sourceOrdered R hL z) * kmDet R false t (sourceOrdered R hL z) y :=
    mul_nonneg (linkSame_nonneg R hR _ _) (kmDet_nonneg R hR hL hN false n t ht _ _)
  have heL := ENNReal.ofReal_tsum_of_nonneg hnL hsL.summable
  have heR := ENNReal.ofReal_tsum_of_nonneg hnR hsR.summable
  rw [hsL.tsum_eq] at heL
  rw [hsR.tsum_eq] at heR
  simp_rw [ENNReal.ofReal_mul (kmDet_nonneg R hR hL hN true n t ht _ _)] at heL
  simp_rw [ENNReal.ofReal_mul (linkSame_nonneg R hR _ _)] at heR
  exact heL.symm.trans heR


theorem up_left_entry_summable (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    Summable (fun k : ℤ => transition R false t x (liveSite R hL k) *
      upperLink R (liveSite R hL k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (transition_nonneg R false t _ _)
      (upperLink_nonneg R hR _ _)) (fun k => ?_)
    ((transition_summable R hR hL hN false t ht x).mul_right (dualWeight R y.val))
  by_cases h : liveSite R hL k ≤ y
  · simp [upperLink, h]
  · simp only [upperLink, ite_eq_right h, mul_zero]
    exact mul_nonneg (transition_nonneg R false t _ _) (hR.dualWeight_pos y.property).le


theorem up_right_entry_summable (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (t : ℝ) (ht : 0 ≤ t)
    (x y : Site R.lattice) :
    Summable (fun k : ℤ => upperLink R x (liveSite R hL k) *
      transition R true t (liveSite R hL k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (upperLink_nonneg R hR _ _)
      (transition_nonneg R true t _ _)) (fun k => ?_)
    ((transition_summable R hR hL hN true t ht y).mul_left (dualWeight R y.val))
  by_cases h : x ≤ liveSite R hL k
  · simp only [upperLink, ite_eq_left h, mul_one]
    exact le_of_eq (dual_balance R hR t _ y)
  · simp only [upperLink, ite_eq_right h, mul_zero, zero_mul]
    exact mul_nonneg (hR.dualWeight_pos y.property).le
      (transition_nonneg R true t _ _)

theorem up_entry_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (hS : SiegmundDuality R) (t : ℝ) (ht : 0 ≤ t)
    (x y : Site R.lattice) :
    HasSum (fun k : ℤ => upperLink R x (liveSite R hL k) *
      transition R true t (liveSite R hL k) y)
      (∑' k : ℤ, transition R false t x (liveSite R hL k) *
        upperLink R (liveSite R hL k) y) := by
  have hsL := up_left_entry_summable R hR hL hN t ht x y
  have hsR := up_right_entry_summable R hR hL hN t ht x y
  have hnL (k : ℤ) : 0 ≤ transition R false t x (liveSite R hL k) *
      upperLink R (liveSite R hL k) y :=
    mul_nonneg (transition_nonneg R false t _ _) (upperLink_nonneg R hR _ _)
  have hnR (k : ℤ) : 0 ≤ upperLink R x (liveSite R hL k) *
      transition R true t (liveSite R hL k) y :=
    mul_nonneg (upperLink_nonneg R hR _ _) (transition_nonneg R true t _ _)
  apply hsR.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnR) (tsum_nonneg hnL)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hnR hsR, ENNReal.ofReal_tsum_of_nonneg hnL hsL]
  simp_rw [ENNReal.ofReal_mul (upperLink_nonneg R hR _ _),
    ENNReal.ofReal_mul (transition_nonneg R false t _ _)]
  have hf := BilateralMinimalSemigroup.transition_finite hR hL hN
  simp_rw [transition, ENNReal.ofReal_toReal (hf false t ht _ _),
    ENNReal.ofReal_toReal (hf true t ht _ _)]
  have h := oneParticle_up R hR hS t ht x y
  rw [← (liveEquiv R hL).tsum_eq,
    ← (liveEquiv R hL).tsum_eq] at h
  exact h.symm

theorem original_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) :
    HasSum (fun k : ℤ => transition R false t x (liveSite R hL k)) 1 :=
by
  have hs := transition_summable R hR hL hN false t ht x
  apply hs.hasSum_iff.mpr
  rw [(liveEquiv R hL).tsum_eq]
  exact (BilateralMinimalSemigroup.transition_hasSum hR hL hN false t ht x).tsum_eq


theorem up_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (hS : SiegmundDuality R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1))
    (y : Chamber R.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : IntOrdered (n + 1) => kmDet R false t x (sourceOrdered R hL z) *
        linkUp R (sourceOrdered R hL z) y) c ∧
      HasSum (fun z : IntOrdered n => linkUp R x (sourceOrdered R hL z) *
        kmDet R true t (sourceOrdered R hL z) y) c := by
  let A : Matrix (Fin (n + 1)) ℤ ℝ :=
    fun i k => transition R false t (x.val i) (liveSite R hL k)
  let B : Matrix ℤ (Fin (n + 1)) ℝ := fun k j =>
    Fin.lastCases 1 (fun j => upperLink R (liveSite R hL k) (y.val j)) j
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
    Fin.lastCases 1 (fun j => ∑' k, A i k * upperLink R (liveSite R hL k) (y.val j)) j
  have heL (i j : Fin (n + 1)) : HasSum (fun k => A i k * B k j) (C i j) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [B, C, Fin.lastCases_last, mul_one] using original_hasSum R hR hL hN t ht (x.val i)
    · simpa only [A, B, C, Fin.lastCases_castSucc] using
        (up_left_entry_summable R hR hL hN t ht (x.val i) (y.val j)).hasSum
  have hnL (z : IntOrdered (n + 1)) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det * (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet R false t x (sourceOrdered R hL z) * (upMatrix R (sourceOrdered R hL z) y).det
    rw [← linkUp_eq_det]
    exact mul_nonneg (kmDet_nonneg R hR hL hN false (n + 1) t ht _ _) (linkUp_nonneg R hR _ _)
  have hsL := IntegerCauchyBinet.determinant_comp A B C heL hnL
  let D : Fin (n + 1) → Matrix (Fin n) ℤ ℝ :=
    fun j i k => upperLink R (x.val (j.succAbove i)) (liveSite R hL k)
  let F : Matrix ℤ (Fin n) ℝ :=
    fun k i => transition R true t (liveSite R hL k) (y.val i)
  let Q : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ :=
    fun j => C.submatrix j.succAbove Fin.castSucc
  let minorH (j : Fin (n + 1)) (z : IntOrdered n) : ℝ :=
    (Matrix.of fun i k => D j i (z.val k)).det
  have heR (j : Fin (n + 1)) (i k : Fin n) :
      HasSum (fun u => D j i u * F u k) (Q j i k) := by
    simpa only [D, F, Q, C, A, Matrix.submatrix_apply, Fin.lastCases_castSucc] using
      up_entry_hasSum R hR hL hN hS t ht (x.val (j.succAbove i)) (y.val k)
  have hnR (j : Fin (n + 1)) (z : IntOrdered n) :
      0 ≤ (Matrix.of fun i k => D j i (z.val k)).det *
        (Matrix.of fun i k => F (z.val i) k).det := by
    change 0 ≤ (Matrix.of fun i k => upperLink R ((deleteChamber x j).val i)
      ((sourceOrdered R hL z).val k)).det * kmDet R true t (sourceOrdered R hL z) y
    exact mul_nonneg (upperMinor_nonneg R hR _ _)
      (kmDet_nonneg R hR hL hN true n t ht _ _)
  have hJ (j : Fin (n + 1)) : HasSum (fun z : IntOrdered n => minorH j z *
      kmDet R true t (sourceOrdered R hL z) y) (Q j).det :=
    IntegerCauchyBinet.determinant_comp (D j) F (Q j) (heR j) (hnR j)
  have hexpand (z : IntOrdered n) : linkUp R x (sourceOrdered R hL z) =
      ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j.val + n) * minorH j z := by
    rw [linkUp_eq_det, Matrix.det_succ_column _ (Fin.last n)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [upMatrix, Fin.lastCases_last, Fin.val_last, mul_one]
    congr 1
    rw [Fin.succAbove_last]
    congr 1
    funext i k
    simp [upMatrix, Matrix.submatrix, D, sourceOrdered]
  have hsum := hasSum_sum (s := Finset.univ) (fun (j : Fin (n + 1)) _ =>
    (hJ j).mul_left ((-1 : ℝ) ^ (j.val + n)))
  refine ⟨C.det, ?_, ?_⟩
  · convert hsL using 1
    funext z
    change _ = kmDet R false t x (sourceOrdered R hL z) * (upMatrix R (sourceOrdered R hL z) y).det
    rw [← linkUp_eq_det]
  · convert hsum using 1
    · funext z
      rw [hexpand, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_assoc _ _ _
    · rw [Matrix.det_succ_column _ (Fin.last n)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [C, Fin.lastCases_last, Fin.val_last, mul_one, Fin.succAbove_last]
      rfl

/-- The full Up half of source Theorem 1.1 on the natural bilateral lattice,
conditional on actual Siegmund duality, including the n=0 conservation edge. -/
theorem intertwiningUp (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R)
    (hS : SiegmundDuality R) : IntertwiningUp R := by
  intro n t ht x y
  obtain ⟨c, hsL, hsR⟩ := up_hasSum R hR hL hN hS n t ht x y
  unfold compose
  rw [← (sourceOrderedEquiv R hL (n + 1)).tsum_eq, ← (sourceOrderedEquiv R hL n).tsum_eq]
  have hnL (z : IntOrdered (n + 1)) : 0 ≤ kmDet R false t x (sourceOrdered R hL z) *
      linkUp R (sourceOrdered R hL z) y :=
    mul_nonneg (kmDet_nonneg R hR hL hN false (n + 1) t ht _ _) (linkUp_nonneg R hR _ _)
  have hnR (z : IntOrdered n) : 0 ≤ linkUp R x (sourceOrdered R hL z) *
      kmDet R true t (sourceOrdered R hL z) y :=
    mul_nonneg (linkUp_nonneg R hR _ _) (kmDet_nonneg R hR hL hN true n t ht _ _)
  have heL := ENNReal.ofReal_tsum_of_nonneg hnL hsL.summable
  have heR := ENNReal.ofReal_tsum_of_nonneg hnR hsR.summable
  rw [hsL.tsum_eq] at heL
  rw [hsR.tsum_eq] at heR
  simp_rw [ENNReal.ofReal_mul (kmDet_nonneg R hR hL hN false (n + 1) t ht _ _)] at heL
  simp_rw [ENNReal.ofReal_mul (linkUp_nonneg R hR _ _)] at heR
  exact heL.symm.trans heR

                                                                         
                                                            
theorem intertwinings (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (hS : SiegmundDuality R) :
    IntertwiningUp R ∧ IntertwiningSame R :=
  ⟨intertwiningUp R hR hL hN hS, intertwiningSame R hR hL hN hS⟩


end KM.BilateralIntertwining
