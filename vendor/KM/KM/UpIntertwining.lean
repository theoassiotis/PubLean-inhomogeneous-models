module

public import KM.LinkIntertwining
public import DetStructures.Harmonic
public import DetStructures.EynardMehta.Bordered

/-! Bounded half-line Up link adapters. Full natural-boundary targets remain
unchanged. All sums used below have checked HasSum proofs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped ENNReal BigOperators
namespace KM.UpIntertwining
open LinkIntertwining

def upperLink (R : Rates) (x y : Site R.lattice) : ℝ :=
  dualWeight R y.val * if x ≤ y then 1 else 0

theorem upperLink_nonneg (R : Rates) (hR : PositiveRates R) (x y : Site R.lattice) :
    0 ≤ upperLink R x y := by
  by_cases h : x ≤ y <;> simp [upperLink, h, (hR.dualWeight_pos y.property).le]

theorem oneParticle_up (R : Rates) (hR : PositiveRates R) (hS : SiegmundDuality R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    (∑' z, transitionMass R false t x z * ENNReal.ofReal (upperLink R z y)) =
      ∑' z, ENNReal.ofReal (upperLink R x z) * transitionMass R true t z y := by
  calc
    _ = ENNReal.ofReal (dualWeight R y.val) *
      ∑' z, if z ≤ y then transitionMass R false t x z else 0 := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      by_cases h : z ≤ y <;> simp [upperLink, h, mul_comm]
    _ = ENNReal.ofReal (dualWeight R y.val) *
      ∑' z, if x ≤ z then transitionMass R true t y z else 0 := by rw [hS t ht x y]
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      by_cases h : x ≤ z
      · simp only [ite_eq_left h, upperLink, mul_one]
        exact Reversibility.transitionMass_balance R hR true t y z
      · simp [upperLink, h]

/-- A determinant with a last column of ones reduces to adjacent row gaps. -/
theorem determinant_last_one_differences {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hcol : ∀ i, A i (Fin.last n) = 1) :
    A.det = Matrix.det (fun i j : Fin n => A i.castSucc j.castSucc - A i.succ j.castSucc) := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i => Fin.cases (A 0) (fun k j => A k.succ j - A k.castSucc j) i
  have hAB : A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    (fun _ => rfl) (fun i j => by simp [B])
  rw [hAB, Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_succ]
  simp only [B, Fin.cases_zero, hcol, Fin.val_zero, Fin.val_last, zero_add,
    Fin.succAbove_zero, Fin.succAbove_last, mul_one, Fin.cases_succ, sub_self,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change (-1 : ℝ) ^ n * Matrix.det (fun i j : Fin n =>
    A i.succ j.castSucc - A i.castSucc j.castSucc) = _
  have he : (fun i j : Fin n => A i.succ j.castSucc - A i.castSucc j.castSucc) =
      -(fun i j : Fin n => A i.castSucc j.castSucc - A i.succ j.castSucc) := by
    funext i j
    simp only [Pi.neg_apply]
    ring
  rw [he, Matrix.det_neg, Fintype.card_fin, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

def upGap {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin n) (z : ℤ) : ℝ :=
  if x i.castSucc ≤ z ∧ z < x i.succ then 1 else 0

theorem upGap_det {n : ℕ} (x : Fin (n + 1) → ℤ) (hx : StrictMono x)
    (y : Fin n → ℤ) (hy : StrictMono y) :
    Matrix.det (fun i j => upGap x i (y j)) =
      if ∀ i, x i.castSucc ≤ y i ∧ y i < x i.succ then 1 else 0 := by
  rw [Matrix.det_apply']
  have hzero (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
      (∏ i, upGap x (σ i) (y i)) = 0 := by
    by_contra hp
    have hgap (i : Fin n) : x (σ i).castSucc ≤ y i ∧ y i < x (σ i).succ := by
      by_contra hn
      exact hp (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [upGap, hn]))
    have hm : StrictMono σ := by
      intro i j hij
      by_contra hle
      have hne : σ j ≠ σ i := fun h => hij.ne (σ.injective h.symm)
      have hji : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hle) hne
      have hfin : (σ j).succ ≤ (σ i).castSucc := Nat.succ_le_of_lt hji
      have hxx := hx.monotone hfin
      have hi := hgap i
      have hj := hgap j
      have hyy := hy hij
      omega
    exact hσ (Equiv.ext fun i => congrFun hm.eq_id i)
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    by_cases h : ∀ i, x i.castSucc ≤ y i ∧ y i < x i.succ
    · simp [upGap, h]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [upGap, hi])
  · intro σ _ hσ
    rw [hzero σ hσ, mul_zero]
  · simp

def upMatrix (R : Rates) {n : ℕ} (x : Chamber R.lattice (n + 1))
    (y : Chamber R.lattice n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases 1 (fun k => upperLink R (x.val i) (y.val k)) j

/-- Exact source Up link determinant, with the virtual column last. -/
theorem linkUp_eq_det (R : Rates) {n : ℕ} (x : Chamber R.lattice (n + 1))
    (y : Chamber R.lattice n) : linkUp R x y = (upMatrix R x y).det := by
  rw [determinant_last_one_differences _ (fun i => by simp [upMatrix])]
  have he : (fun i j : Fin n => upMatrix R x y i.castSucc j.castSucc -
      upMatrix R x y i.succ j.castSucc) = Matrix.of (fun i j =>
        dualWeight R (y.val j).val * upGap (fun k => (x.val k).val) i (y.val j).val) := by
    funext i j
    simp only [upMatrix, Fin.lastCases_castSucc, upperLink, upGap]
    by_cases ha : x.val i.castSucc ≤ y.val j
    · by_cases hb : x.val i.succ ≤ y.val j
      · simp [ha, hb, not_lt_of_ge hb]
      · simp [ha, hb, lt_of_not_ge hb]
    · have hb : ¬ x.val i.succ ≤ y.val j := by
        intro h; exact ha ((x.property i.castSucc_lt_succ).le.trans h)
      simp [ha, hb]
  rw [he, Matrix.det_mul_row, upGap_det _ x.property _ y.property]
  have hi : (∀ i, (x.val i.castSucc).val ≤ (y.val i).val ∧
      (y.val i).val < (x.val i.succ).val) ↔ InterlacesUp y x := Iff.rfl
  by_cases h : InterlacesUp y x
  · simp only [linkUp, ite_eq_left h, ite_eq_left (hi.mpr h), mul_one]
  · simp only [linkUp, ite_eq_right h, ite_eq_right (mt hi.mp h), mul_zero]

theorem bounded_dual_balance (E : BoundedPaths.Environment) (t : ℝ)
    (x y : Site E.rates.lattice) :
    dualWeight E.rates x.val * transition E.rates true t x y =
      dualWeight E.rates y.val * transition E.rates true t y x := by
  have h := congrArg ENNReal.toReal
    (Reversibility.transitionMass_balance E.rates E.positive true t x y)
  simp only [ENNReal.toReal_mul, Reversibility.rateWeight, ite_eq_left True.intro,
    ENNReal.toReal_ofReal (E.positive.dualWeight_pos x.property).le,
    ENNReal.toReal_ofReal (E.positive.dualWeight_pos y.property).le] at h
  exact h

theorem left_entry_summable (E : BoundedPaths.Environment) (t : ℝ)
    (x y : Site E.rates.lattice) :
    Summable (fun k : ℕ => transition E.rates false t x (BoundedPaths.liveSite E k) *
      upperLink E.rates (BoundedPaths.liveSite E k) y) := by
  obtain ⟨m, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 y
  apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
  intro k hk
  have hkm : ¬ BoundedPaths.liveSite E k ≤ BoundedPaths.liveSite E m := by
    change ¬ (k : ℤ) ≤ (m : ℤ)
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [upperLink, hkm]

theorem right_entry_summable (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x y : Site E.rates.lattice) :
    Summable (fun k : ℕ => upperLink E.rates x (BoundedPaths.liveSite E k) *
      transition E.rates true t (BoundedPaths.liveSite E k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (upperLink_nonneg E.rates E.positive _ _)
      (bounded_transition_nonneg E true t ht _ _)) (fun k => ?_)
    ((bounded_transition_summable E true t ht y).mul_left (dualWeight E.rates y.val))
  by_cases h : x ≤ BoundedPaths.liveSite E k
  · simp only [upperLink, ite_eq_left h, mul_one]
    exact le_of_eq (bounded_dual_balance E t _ y)
  · simp only [upperLink, ite_eq_right h, mul_zero, zero_mul]
    exact mul_nonneg (E.positive.dualWeight_pos y.property).le
      (bounded_transition_nonneg E true t ht _ _)

theorem bounded_up_entry_hasSum (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x y : Site E.rates.lattice) :
    HasSum (fun k : ℕ => upperLink E.rates x (BoundedPaths.liveSite E k) *
      transition E.rates true t (BoundedPaths.liveSite E k) y)
      (∑' k : ℕ, transition E.rates false t x (BoundedPaths.liveSite E k) *
        upperLink E.rates (BoundedPaths.liveSite E k) y) := by
  have hL := left_entry_summable E t x y
  have hR := right_entry_summable E t ht x y
  have hnL (k : ℕ) : 0 ≤ transition E.rates false t x (BoundedPaths.liveSite E k) *
      upperLink E.rates (BoundedPaths.liveSite E k) y :=
    mul_nonneg (bounded_transition_nonneg E false t ht _ _) (upperLink_nonneg E.rates E.positive _ _)
  have hnR (k : ℕ) : 0 ≤ upperLink E.rates x (BoundedPaths.liveSite E k) *
      transition E.rates true t (BoundedPaths.liveSite E k) y :=
    mul_nonneg (upperLink_nonneg E.rates E.positive _ _) (bounded_transition_nonneg E true t ht _ _)
  apply hR.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnR) (tsum_nonneg hnL)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hnR hR, ENNReal.ofReal_tsum_of_nonneg hnL hL]
  simp_rw [ENNReal.ofReal_mul (upperLink_nonneg E.rates E.positive _ _),
    ENNReal.ofReal_mul (bounded_transition_nonneg E false t ht _ _)]
  have hf := FiniteBoxComparison.transition_finite E
  simp_rw [transition, ENNReal.ofReal_toReal (hf false t ht _ _),
    ENNReal.ofReal_toReal (hf true t ht _ _)]
  have h := oneParticle_up E.rates E.positive (FiniteBoxComparison.siegmund_duality E) t ht x y
  rw [← (FiniteBoxComparison.liveEquiv E).tsum_eq,
    ← (FiniteBoxComparison.liveEquiv E).tsum_eq] at h
  exact h.symm

theorem bounded_original_hasSum (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : Site E.rates.lattice) :
    HasSum (fun k : ℕ => transition E.rates false t x (BoundedPaths.liveSite E k)) 1 := by
  have hs := bounded_transition_summable E false t ht x
  apply hs.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun k => bounded_transition_nonneg E false t ht _ _)) zero_le_one).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => bounded_transition_nonneg E false t ht _ _) hs,
    ENNReal.ofReal_one]
  have hf := FiniteBoxComparison.transition_finite E
  simp_rw [transition, ENNReal.ofReal_toReal (hf false t ht _ _)]
  have h := bounded_original_mass_sum E t ht x
  rw [← (FiniteBoxComparison.liveEquiv E).tsum_eq] at h
  exact h

theorem linkUp_nonneg (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) (y : Chamber R.lattice n) : 0 ≤ linkUp R x y := by
  unfold linkUp
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => (hR.dualWeight_pos (y.val i).property).le)
  · exact le_rfl

/-- All upper-order minors at strict rows are nonnegative. -/
theorem upperMinor_nonneg (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (x z : Chamber R.lattice n) :
    0 ≤ (Matrix.of fun i j => upperLink R (x.val i) (z.val j)).det := by
  change 0 ≤ (Matrix.of fun i j => dualWeight R (z.val j).val *
    (if x.val i ≤ z.val j then (1 : ℝ) else 0)).det
  rw [Matrix.det_mul_row]
  have he : (fun i j : Fin n => if x.val i ≤ z.val j then (1 : ℝ) else 0) =
      (stepMatrix (fun k => (z.val k).val) (fun k => (x.val k).val)).transpose := rfl
  rw [he]
  rw [Matrix.det_transpose, stepMatrix_det_interlacesSame]
  apply mul_nonneg (Finset.prod_nonneg (fun i _ => (hR.dualWeight_pos (z.val i).property).le))
  split_ifs <;> norm_num

def deleteChamber {L : Lattice} {n : ℕ} (x : Chamber L (n + 1)) (j : Fin (n + 1)) :
    Chamber L n := ⟨fun i => x.val (j.succAbove i), x.property.comp (Fin.strictMono_succAbove j)⟩

/-- Countable Cauchy--Binet with one virtual column. Each signed Laplace
minor has a separate convergent nonnegative Cauchy--Binet sum. -/
theorem bounded_up_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1))
    (y : Chamber E.rates.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : NatOrdered (n + 1) => kmDet E.rates false t x (sourceOrdered E z) *
        linkUp E.rates (sourceOrdered E z) y) c ∧
      HasSum (fun z : NatOrdered n => linkUp E.rates x (sourceOrdered E z) *
        kmDet E.rates true t (sourceOrdered E z) y) c := by
  let A : Matrix (Fin (n + 1)) ℕ ℝ :=
    fun i k => transition E.rates false t (x.val i) (BoundedPaths.liveSite E k)
  let B : Matrix ℕ (Fin (n + 1)) ℝ := fun k j =>
    Fin.lastCases 1 (fun j => upperLink E.rates (BoundedPaths.liveSite E k) (y.val j)) j
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
    Fin.lastCases 1 (fun j => ∑' k, A i k * upperLink E.rates (BoundedPaths.liveSite E k) (y.val j)) j
  have heL (i j : Fin (n + 1)) : HasSum (fun k => A i k * B k j) (C i j) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [B, C, Fin.lastCases_last, mul_one] using bounded_original_hasSum E t ht (x.val i)
    · simpa only [A, B, C, Fin.lastCases_castSucc] using
        (left_entry_summable E t (x.val i) (y.val j)).hasSum
  have hnL (z : NatOrdered (n + 1)) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det * (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet E.rates false t x (sourceOrdered E z) * (upMatrix E.rates (sourceOrdered E z) y).det
    rw [← linkUp_eq_det]
    exact mul_nonneg (bounded_kmDet_nonneg E false (n + 1) t ht _ _) (linkUp_nonneg E.rates E.positive _ _)
  have hL := DetStructures.KM.CountableCauchyBinet.determinant_comp A B C heL hnL
  let D : Fin (n + 1) → Matrix (Fin n) ℕ ℝ :=
    fun j i k => upperLink E.rates (x.val (j.succAbove i)) (BoundedPaths.liveSite E k)
  let F : Matrix ℕ (Fin n) ℝ :=
    fun k i => transition E.rates true t (BoundedPaths.liveSite E k) (y.val i)
  let Q : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ :=
    fun j => C.submatrix j.succAbove Fin.castSucc
  let minorH (j : Fin (n + 1)) (z : NatOrdered n) : ℝ :=
    (Matrix.of fun i k => D j i (z.val k)).det
  have heR (j : Fin (n + 1)) (i k : Fin n) :
      HasSum (fun u => D j i u * F u k) (Q j i k) := by
    simpa only [D, F, Q, C, A, Matrix.submatrix_apply, Fin.lastCases_castSucc] using
      bounded_up_entry_hasSum E t ht (x.val (j.succAbove i)) (y.val k)
  have hnR (j : Fin (n + 1)) (z : NatOrdered n) :
      0 ≤ (Matrix.of fun i k => D j i (z.val k)).det *
        (Matrix.of fun i k => F (z.val i) k).det := by
    change 0 ≤ (Matrix.of fun i k => upperLink E.rates ((deleteChamber x j).val i)
      ((sourceOrdered E z).val k)).det * kmDet E.rates true t (sourceOrdered E z) y
    exact mul_nonneg (upperMinor_nonneg E.rates E.positive _ _)
      (bounded_kmDet_nonneg E true n t ht _ _)
  have hJ (j : Fin (n + 1)) : HasSum (fun z : NatOrdered n => minorH j z *
      kmDet E.rates true t (sourceOrdered E z) y) (Q j).det :=
    DetStructures.KM.CountableCauchyBinet.determinant_comp (D j) F (Q j) (heR j) (hnR j)
  have hexpand (z : NatOrdered n) : linkUp E.rates x (sourceOrdered E z) =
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
  · convert hL using 1
    funext z
    change _ = kmDet E.rates false t x (sourceOrdered E z) * (upMatrix E.rates (sourceOrdered E z) y).det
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

/-- The full Up half of source Theorem1.1 in the bounded half-line special
case, including the n=0 conservation edge. -/
theorem bounded_intertwiningUp (E : BoundedPaths.Environment) : IntertwiningUp E.rates := by
  intro n t ht x y
  obtain ⟨c, hL, hR⟩ := bounded_up_hasSum E n t ht x y
  unfold compose
  rw [← (sourceOrderedEquiv E (n + 1)).tsum_eq, ← (sourceOrderedEquiv E n).tsum_eq]
  have hnL (z : NatOrdered (n + 1)) : 0 ≤ kmDet E.rates false t x (sourceOrdered E z) *
      linkUp E.rates (sourceOrdered E z) y :=
    mul_nonneg (bounded_kmDet_nonneg E false (n + 1) t ht _ _) (linkUp_nonneg E.rates E.positive _ _)
  have hnR (z : NatOrdered n) : 0 ≤ linkUp E.rates x (sourceOrdered E z) *
      kmDet E.rates true t (sourceOrdered E z) y :=
    mul_nonneg (linkUp_nonneg E.rates E.positive _ _) (bounded_kmDet_nonneg E true n t ht _ _)
  have heL := ENNReal.ofReal_tsum_of_nonneg hnL hL.summable
  have heR := ENNReal.ofReal_tsum_of_nonneg hnR hR.summable
  rw [hL.tsum_eq] at heL
  rw [hR.tsum_eq] at heR
  simp_rw [ENNReal.ofReal_mul (bounded_kmDet_nonneg E false (n + 1) t ht _ _)] at heL
  simp_rw [ENNReal.ofReal_mul (linkUp_nonneg E.rates E.positive _ _)] at heR
  exact heL.symm.trans heR

                                                                            
                                                                                 
theorem bounded_intertwinings (E : BoundedPaths.Environment) :
    IntertwiningUp E.rates ∧ IntertwiningSame E.rates :=
  ⟨bounded_intertwiningUp E, bounded_intertwiningSame E⟩

#print axioms oneParticle_up
#print axioms linkUp_eq_det
#print axioms bounded_up_hasSum
#print axioms bounded_intertwiningUp
#print axioms bounded_intertwinings
end KM.UpIntertwining
