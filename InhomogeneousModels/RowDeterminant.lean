module

public import InhomogeneousModels.Edges
public import InhomogeneousModels.ScalarToeplitz
public import InhomogeneousModels.ScalarComposition
public import DetStructures.EynardMehta.GenericCauchyBinet

@[expose] public section

open Set
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

                                                                           
                                                                        
                                                                   
private theorem det_eq_prod_of_ordered_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j k l, j < l → A i j ≠ 0 → A k l ≠ 0 → i < k) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hp : (∏ i, A (σ i) i) = 0 := by
      by_contra hp
      have hnz : ∀ i, A (σ i) i ≠ 0 :=
        fun i => (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
      have hm : StrictMono σ := fun i j hij => h _ _ _ _ hij (hnz i) (hnz j)
      exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
    rw [hp, mul_zero]
  · simp

/-- The interval incidence matrix obtained by successive column differences
of the virtual-row determinant in (52). -/
def linkIntervalMatrix {n : ℕ} (x : Fin n → ℕ) (y : Fin (n + 1) → ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if y j.castSucc ≤ x i ∧ x i < y j.succ then 1 else 0

private theorem linkIntervalMatrix_support {n : ℕ}
    (x : Fin n → ℕ) (y : Fin (n + 1) → ℕ) (i j : Fin n) :
    linkIntervalMatrix x y i j ≠ 0 ↔ y j.castSucc ≤ x i ∧ x i < y j.succ := by
  classical
  by_cases h : y j.castSucc ≤ x i ∧ x i < y j.succ <;> simp [linkIntervalMatrix, h]

/-- The incidence determinant is exactly the adjacent-row interlacing indicator. -/
theorem det_linkIntervalMatrix {n : ℕ} (x : W n) (y : W (n + 1)) :
    (linkIntervalMatrix x.val y.val).det = if Interlaces x.val y.val then 1 else 0 := by
  classical
  rw [det_eq_prod_of_ordered_support (linkIntervalMatrix x.val y.val) ?_]
  · by_cases h : Interlaces x.val y.val
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => by simp [linkIntervalMatrix, h i]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [linkIntervalMatrix, hi])
  · intro i j k l hjl hij hkl
    have hi := (linkIntervalMatrix_support x.val y.val i j).mp hij
    have hk := (linkIntervalMatrix_support x.val y.val k l).mp hkl
    have hjl' : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hjl
    exact x.property.lt_iff_lt.mp (hi.2.trans_le ((y.property.monotone hjl').trans hk.1))

private def phiDifference {n : ℕ} (a : Rates) (x : Fin n → ℕ) (y : Fin (n + 1) → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if h : i.val < n then
      Fin.cases (phi a (some (x ⟨i.val,h⟩)) (y 0))
        (fun k => -(a.atSite (x ⟨i.val,h⟩) : ℂ)⁻¹ *
          linkIntervalMatrix x y ⟨i.val,h⟩ k) j
    else Fin.cases 1 (fun _ => 0) j

private theorem phiDet_eq_difference {n : ℕ} (a : Rates) (x : Fin n → ℕ)
    (y : W (n + 1)) : phiDet a x y.val = (phiDifference a x y.val).det := by
  classical
  apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (1 : ℂ))
  · intro i
    simp only [phiDifference, Fin.cases_zero]
    by_cases hi : i.val < n <;> simp [hi, phi]
  · intro i j
    have hj := y.property (Fin.castSucc_lt_succ (i := j))
    by_cases hi : i.val < n
    · simp only [phiDifference, hi, ↓reduceDIte, Fin.cases_succ, one_mul, phi]
      by_cases hprev : x ⟨i.val,hi⟩ < y.val j.castSucc
      · have hnext := hprev.trans hj
        have hn : ¬ y.val j.castSucc ≤ x ⟨i.val,hi⟩ := not_le.mpr hprev
        simp [linkIntervalMatrix, hprev, hnext, hn]
      · have hge : y.val j.castSucc ≤ x ⟨i.val,hi⟩ := Nat.le_of_not_gt hprev
        by_cases hnext : x ⟨i.val,hi⟩ < y.val j.succ <;>
          simp [linkIntervalMatrix, hprev, hnext, hge]
    · simp [phiDifference, hi, phi]

/-- Lemma 4.3, equation (52), including the normalization and the virtual row. -/
theorem lemma43 (a : Rates) {n : ℕ} (x : W n) (y : W (n + 1)) :
    phiDet a x.val y.val =
      if Interlaces x.val y.val then ∏ i, (a.atSite (x.val i) : ℂ)⁻¹ else 0 := by
  classical
  rw [phiDet_eq_difference a x.val y,
    Matrix.det_succ_row (phiDifference a x.val y.val) (Fin.last n)]
  have hminor : (phiDifference a x.val y.val).submatrix (Fin.last n).succAbove
      (0 : Fin (n + 1)).succAbove =
      fun i j => -(a.atSite (x.val i) : ℂ)⁻¹ * linkIntervalMatrix x.val y.val i j := by
    ext i j
    simp [phiDifference, Fin.succAbove_last, Fin.succAbove_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_last, Fin.val_zero, add_zero]
    have hrow : phiDifference a x.val y.val (Fin.last n) 0 = 1 := by
      simp [phiDifference]
    rw [hrow, mul_one, hminor]
    rw [show (Matrix.det fun i j => -(a.atSite (x.val i) : ℂ)⁻¹ *
        linkIntervalMatrix x.val y.val i j) =
        (∏ i, -(a.atSite (x.val i) : ℂ)⁻¹) * (linkIntervalMatrix x.val y.val).det from
      Matrix.det_mul_column (fun i => -(a.atSite (x.val i) : ℂ)⁻¹)
        (linkIntervalMatrix x.val y.val), det_linkIntervalMatrix x y]
    by_cases h : Interlaces x.val y.val
    · simp only [ite_eq_left h, mul_one]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      simp [← mul_assoc, ← mul_pow]
    · simp [h]
  · intro j _ hj
    have hz : phiDifference a x.val y.val (Fin.last n) j = 0 := by
      revert hj
      refine Fin.cases ?_ (fun k => ?_) j
      · intro hj
        exact (hj rfl).elim
      · intro _
        simp [phiDifference]
    rw [hz, mul_zero, zero_mul]
  · simp

/-- A finite-window strict row, viewed in the half-line chamber. -/
def liftFiniteRow {n M : ℕ} (z : DetStructures.KM.FiniteCauchyBinet.Increasing n M) : W n :=
  ⟨fun i => (z.val i).val, fun _ _ hij => z.property hij⟩

theorem liftFiniteRow_injective {n M : ℕ} : Function.Injective (@liftFiniteRow n M) := by
  intro z w h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrArg (fun u : W n => u.val i) h

private theorem rowMinor_eq_zero_of_large {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (halfPlane R))
    {n M : ℕ} (z y : W n) (hy : ∀ j, y.val j < M) (hz : ¬ ∀ i, z.val i < M) :
    rowMinor a C g z y = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hz
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact toeplitz_eq_zero_of_lt hC hg ((hy j).trans_le (Nat.le_of_not_gt hi))

/-- The finite-window Cauchy–Binet formula for the row minors. Upper
triangularity gives exact finite support, including for complex symbols. -/
theorem rowMinor_compose_finite {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (halfPlane R))
    {n M : ℕ} (x y : W n) (hy : ∀ j, y.val j < M) :
    compose (rowMinor a C f) (rowMinor a C g) x y =
      Matrix.det (fun i j : Fin n => ∑ k : Fin M,
        toeplitz a C f (x.val i) k.val * toeplitz a C g k.val (y.val j)) := by
  have hs : Function.support (fun z : W n => rowMinor a C f x z * rowMinor a C g z y) ⊆
      Set.range (@liftFiniteRow n M) := by
    intro z hz
    have hz' : ∀ i, z.val i < M := by
      by_contra hn
      exact hz (by change rowMinor a C f x z * rowMinor a C g z y = 0
                   rw [rowMinor_eq_zero_of_large hC hg z y hy hn, mul_zero])
    let w : DetStructures.KM.FiniteCauchyBinet.Increasing n M :=
      ⟨fun i => ⟨z.val i, hz' i⟩, fun _ _ hij => z.property hij⟩
    exact ⟨w, Subtype.ext rfl⟩
  rw [compose, ← liftFiniteRow_injective.tsum_eq hs, tsum_fintype]
  exact (DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp
    (fun i k => toeplitz a C f (x.val i) k.val)
    (fun k j => toeplitz a C g k.val (y.val j))).symm

/-- Proposition 4.4, equation (53). The external determinant identity is
finite Cauchy–Binet and the scalar composition premise is Lemma 3.4. -/
theorem proposition44_of_lemma34 (h34 : Lemma34) {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hg : DifferentiableOn ℂ g (halfPlane R))
    {n : ℕ} (x y : W n) :
    compose (rowMinor a C f) (rowMinor a C g) x y =
      rowMinor a C (fun z => f z * g z) x y := by
  let M := (∑ j : Fin n, y.val j) + 1
  have hy : ∀ j, y.val j < M := by
    intro j
    exact Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [rowMinor_compose_finite hC hg x y hy]
  unfold rowMinor
  congr 1
  funext i j
  rw [← h34 a R C hR hC f g hf hg (x.val i) (y.val j), compose]
  rw [tsum_eq_sum (f := fun k : ℕ => toeplitz a C f (x.val i) k *
    toeplitz a C g k (y.val j)) (s := Finset.range M) ?_]
  · exact Fin.sum_univ_eq_sum_range (fun k : ℕ => toeplitz a C f (x.val i) k *
      toeplitz a C g k (y.val j)) M
  · intro k hk
    have hky : y.val j < k := (hy j).trans_le (Nat.le_of_not_gt (Finset.mem_range.not.mp hk))
    rw [toeplitz_eq_zero_of_lt hC hg hky, mul_zero]

/-- Proposition 4.4, with the checked scalar composition theorem. -/
theorem proposition44 {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hg : DifferentiableOn ℂ g (halfPlane R))
    {n : ℕ} (x y : W n) :
    compose (rowMinor a C f) (rowMinor a C g) x y =
      rowMinor a C (fun z => f z * g z) x y :=
  proposition44_of_lemma34 lemma34 hR hC hf hg x y

/-- On a legal array the product of virtual-row determinants is the positive
product of inverse rates in (82). -/
theorem gibbsWeight_eq_real (a : Rates) {N : ℕ} (z : Array (N + 1)) :
    gibbsWeight a z =
      ((∏ n : Fin N, ∏ i : Fin (n.val + 1), (a.atSite (z.val n.castSucc i))⁻¹ : ℝ) : ℂ) := by
  unfold gibbsWeight
  push_cast
  apply Finset.prod_congr rfl
  intro n _
  let x : W (n.val + 1) := ⟨z.val n.castSucc, z.property.1 n.castSucc⟩
  let y : W (n.val + 2) := ⟨z.val n.succ, z.property.1 n.succ⟩
  have hxy : Interlaces x.val y.val := z.property.2 n.val (Nat.succ_lt_succ n.isLt)
  exact (lemma43 a x y).trans (ite_eq_left hxy)

theorem gibbsWeight_re_pos (a : Rates) {N : ℕ} (z : Array (N + 1)) :
    0 < (gibbsWeight a z).re := by
  rw [gibbsWeight_eq_real]
  change 0 < ∏ n : Fin N, ∏ i : Fin (n.val + 1), (a.atSite (z.val n.castSucc i))⁻¹
  exact Finset.prod_pos fun n _ => Finset.prod_pos fun i _ => inv_pos.mpr (a.atSite_pos _)

end InhomogeneousModels
