module

public import KM.UpIntertwining
public import KM.NaturalLinkIntertwining

/-! Source Up intertwining for natural reflecting half-line arrays, conditional
on actual Siegmund duality. The last virtual column uses proved original-row
conservation; the countable Cauchy--Binet and Laplace sums all converge. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped ENNReal BigOperators
namespace KM.NaturalUpIntertwining
open LinkIntertwining UpIntertwining NaturalLinkIntertwining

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

theorem left_entry_summable (R : Rates) (hL : R.lattice = .halfLine) (t : ℝ)
    (x y : Site R.lattice) :
    Summable (fun k : ℕ => transition R false t x (liveSite R hL k) *
      upperLink R (liveSite R hL k) y) := by
  obtain ⟨m, rfl⟩ := ((liveEquiv R hL).bijective).2 y
  apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
  intro k hk
  have hkm : ¬ liveSite R hL k ≤ liveSite R hL m := by
    change ¬ (k : ℤ) ≤ (m : ℤ)
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [upperLink, hkm]

theorem right_entry_summable (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (t : ℝ) (ht : 0 ≤ t)
    (x y : Site R.lattice) :
    Summable (fun k : ℕ => upperLink R x (liveSite R hL k) *
      transition R true t (liveSite R hL k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (upperLink_nonneg R hR _ _)
      (MinimalRealSemigroup.transition_nonneg R true t _ _)) (fun k => ?_)
    ((NaturalLinkIntertwining.transition_summable R hR hL true t ht y).mul_left (dualWeight R y.val))
  by_cases h : x ≤ liveSite R hL k
  · simp only [upperLink, ite_eq_left h, mul_one]
    exact le_of_eq (dual_balance R hR t _ y)
  · simp only [upperLink, ite_eq_right h, mul_zero, zero_mul]
    exact mul_nonneg (hR.dualWeight_pos y.property).le
      (MinimalRealSemigroup.transition_nonneg R true t _ _)

theorem up_entry_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hS : SiegmundDuality R) (t : ℝ) (ht : 0 ≤ t)
    (x y : Site R.lattice) :
    HasSum (fun k : ℕ => upperLink R x (liveSite R hL k) *
      transition R true t (liveSite R hL k) y)
      (∑' k : ℕ, transition R false t x (liveSite R hL k) *
        upperLink R (liveSite R hL k) y) := by
  have hsL := left_entry_summable R hL t x y
  have hsR := right_entry_summable R hR hL t ht x y
  have hnL (k : ℕ) : 0 ≤ transition R false t x (liveSite R hL k) *
      upperLink R (liveSite R hL k) y :=
    mul_nonneg (MinimalRealSemigroup.transition_nonneg R false t _ _) (upperLink_nonneg R hR _ _)
  have hnR (k : ℕ) : 0 ≤ upperLink R x (liveSite R hL k) *
      transition R true t (liveSite R hL k) y :=
    mul_nonneg (upperLink_nonneg R hR _ _) (MinimalRealSemigroup.transition_nonneg R true t _ _)
  apply hsR.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnR) (tsum_nonneg hnL)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hnR hsR, ENNReal.ofReal_tsum_of_nonneg hnL hsL]
  simp_rw [ENNReal.ofReal_mul (upperLink_nonneg R hR _ _),
    ENNReal.ofReal_mul (MinimalRealSemigroup.transition_nonneg R false t _ _)]
  have hf := BoundedRateLocalization.transition_finite hR hL
  simp_rw [transition, ENNReal.ofReal_toReal (hf false t ht _ _),
    ENNReal.ofReal_toReal (hf true t ht _ _)]
  have h := oneParticle_up R hR hS t ht x y
  rw [← (liveEquiv R hL).tsum_eq,
    ← (liveEquiv R hL).tsum_eq] at h
  exact h.symm

theorem original_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (t : ℝ) (ht : 0 ≤ t)
    (x : Site R.lattice) :
    HasSum (fun k : ℕ => transition R false t x (liveSite R hL k)) 1 := by
  have hs := NaturalLinkIntertwining.transition_summable R hR hL false t ht x
  apply hs.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun k => MinimalRealSemigroup.transition_nonneg R false t _ _)) zero_le_one).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => MinimalRealSemigroup.transition_nonneg R false t _ _) hs,
    ENNReal.ofReal_one]
  have hf := BoundedRateLocalization.transition_finite hR hL
  simp_rw [transition, ENNReal.ofReal_toReal (hf false t ht _ _)]
  have h := MinimalConservativity.transitionMass_row_eq_one hR hL hN t ht x
  rw [← (liveEquiv R hL).tsum_eq] at h
  exact h

theorem up_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (hS : SiegmundDuality R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1))
    (y : Chamber R.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : NaturalLinkIntertwining.NatOrdered (n + 1) => kmDet R false t x (NaturalLinkIntertwining.sourceOrdered R hL z) *
        linkUp R (NaturalLinkIntertwining.sourceOrdered R hL z) y) c ∧
      HasSum (fun z : NaturalLinkIntertwining.NatOrdered n => linkUp R x (NaturalLinkIntertwining.sourceOrdered R hL z) *
        kmDet R true t (NaturalLinkIntertwining.sourceOrdered R hL z) y) c := by
  let A : Matrix (Fin (n + 1)) ℕ ℝ :=
    fun i k => transition R false t (x.val i) (liveSite R hL k)
  let B : Matrix ℕ (Fin (n + 1)) ℝ := fun k j =>
    Fin.lastCases 1 (fun j => upperLink R (liveSite R hL k) (y.val j)) j
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
    Fin.lastCases 1 (fun j => ∑' k, A i k * upperLink R (liveSite R hL k) (y.val j)) j
  have heL (i j : Fin (n + 1)) : HasSum (fun k => A i k * B k j) (C i j) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [B, C, Fin.lastCases_last, mul_one] using original_hasSum R hR hL hN t ht (x.val i)
    · simpa only [A, B, C, Fin.lastCases_castSucc] using
        (left_entry_summable R hL t (x.val i) (y.val j)).hasSum
  have hnL (z : NaturalLinkIntertwining.NatOrdered (n + 1)) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det * (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet R false t x (NaturalLinkIntertwining.sourceOrdered R hL z) * (upMatrix R (NaturalLinkIntertwining.sourceOrdered R hL z) y).det
    rw [← linkUp_eq_det]
    exact mul_nonneg (kmDet_nonneg R hR hL false (n + 1) t ht _ _) (linkUp_nonneg R hR _ _)
  have hsL := DetStructures.KM.CountableCauchyBinet.determinant_comp A B C heL hnL
  let D : Fin (n + 1) → Matrix (Fin n) ℕ ℝ :=
    fun j i k => upperLink R (x.val (j.succAbove i)) (liveSite R hL k)
  let F : Matrix ℕ (Fin n) ℝ :=
    fun k i => transition R true t (liveSite R hL k) (y.val i)
  let Q : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ :=
    fun j => C.submatrix j.succAbove Fin.castSucc
  let minorH (j : Fin (n + 1)) (z : NaturalLinkIntertwining.NatOrdered n) : ℝ :=
    (Matrix.of fun i k => D j i (z.val k)).det
  have heR (j : Fin (n + 1)) (i k : Fin n) :
      HasSum (fun u => D j i u * F u k) (Q j i k) := by
    simpa only [D, F, Q, C, A, Matrix.submatrix_apply, Fin.lastCases_castSucc] using
      up_entry_hasSum R hR hL hS t ht (x.val (j.succAbove i)) (y.val k)
  have hnR (j : Fin (n + 1)) (z : NaturalLinkIntertwining.NatOrdered n) :
      0 ≤ (Matrix.of fun i k => D j i (z.val k)).det *
        (Matrix.of fun i k => F (z.val i) k).det := by
    change 0 ≤ (Matrix.of fun i k => upperLink R ((deleteChamber x j).val i)
      ((NaturalLinkIntertwining.sourceOrdered R hL z).val k)).det * kmDet R true t (NaturalLinkIntertwining.sourceOrdered R hL z) y
    exact mul_nonneg (upperMinor_nonneg R hR _ _)
      (kmDet_nonneg R hR hL true n t ht _ _)
  have hJ (j : Fin (n + 1)) : HasSum (fun z : NaturalLinkIntertwining.NatOrdered n => minorH j z *
      kmDet R true t (NaturalLinkIntertwining.sourceOrdered R hL z) y) (Q j).det :=
    DetStructures.KM.CountableCauchyBinet.determinant_comp (D j) F (Q j) (heR j) (hnR j)
  have hexpand (z : NaturalLinkIntertwining.NatOrdered n) : linkUp R x (NaturalLinkIntertwining.sourceOrdered R hL z) =
      ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j.val + n) * minorH j z := by
    rw [linkUp_eq_det, Matrix.det_succ_column _ (Fin.last n)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [upMatrix, Fin.lastCases_last, Fin.val_last, mul_one]
    congr 1
    rw [Fin.succAbove_last]
    congr 1
    funext i k
    simp [upMatrix, Matrix.submatrix, D, NaturalLinkIntertwining.sourceOrdered]
  have hsum := hasSum_sum (s := Finset.univ) (fun (j : Fin (n + 1)) _ =>
    (hJ j).mul_left ((-1 : ℝ) ^ (j.val + n)))
  refine ⟨C.det, ?_, ?_⟩
  · convert hsL using 1
    funext z
    change _ = kmDet R false t x (NaturalLinkIntertwining.sourceOrdered R hL z) * (upMatrix R (NaturalLinkIntertwining.sourceOrdered R hL z) y).det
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

/-- The full Up half of source Theorem 1.1 on the natural reflecting half-line,
conditional on actual Siegmund duality, including the n=0 conservation edge. -/
theorem intertwiningUp (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (hS : SiegmundDuality R) : IntertwiningUp R := by
  intro n t ht x y
  obtain ⟨c, hsL, hsR⟩ := up_hasSum R hR hL hN hS n t ht x y
  unfold compose
  rw [← (NaturalLinkIntertwining.sourceOrderedEquiv R hL (n + 1)).tsum_eq, ← (NaturalLinkIntertwining.sourceOrderedEquiv R hL n).tsum_eq]
  have hnL (z : NaturalLinkIntertwining.NatOrdered (n + 1)) : 0 ≤ kmDet R false t x (NaturalLinkIntertwining.sourceOrdered R hL z) *
      linkUp R (NaturalLinkIntertwining.sourceOrdered R hL z) y :=
    mul_nonneg (kmDet_nonneg R hR hL false (n + 1) t ht _ _) (linkUp_nonneg R hR _ _)
  have hnR (z : NaturalLinkIntertwining.NatOrdered n) : 0 ≤ linkUp R x (NaturalLinkIntertwining.sourceOrdered R hL z) *
      kmDet R true t (NaturalLinkIntertwining.sourceOrdered R hL z) y :=
    mul_nonneg (linkUp_nonneg R hR _ _) (kmDet_nonneg R hR hL true n t ht _ _)
  have heL := ENNReal.ofReal_tsum_of_nonneg hnL hsL.summable
  have heR := ENNReal.ofReal_tsum_of_nonneg hnR hsR.summable
  rw [hsL.tsum_eq] at heL
  rw [hsR.tsum_eq] at heR
  simp_rw [ENNReal.ofReal_mul (kmDet_nonneg R hR hL false (n + 1) t ht _ _)] at heL
  simp_rw [ENNReal.ofReal_mul (linkUp_nonneg R hR _ _)] at heR
  exact heL.symm.trans heR

                                                                            
                                                            
theorem intertwinings (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (hS : SiegmundDuality R) :
    IntertwiningUp R ∧ IntertwiningSame R :=
  ⟨intertwiningUp R hR hL hN hS, NaturalLinkIntertwining.intertwiningSame R hR hL hS⟩

#print axioms up_hasSum
#print axioms intertwiningUp
#print axioms intertwinings
end KM.NaturalUpIntertwining
