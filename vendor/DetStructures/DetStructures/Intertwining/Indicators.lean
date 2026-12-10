module
public import DetStructures.Harmonic

/-! The interlacing indicator as a bordered cumulative-indicator determinant.
The first column is one and the remaining columns are negative cumulative
indicators, so adjacent row differences introduce no sign convention. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.IT

def cumulativeIndicator (y k : ℕ) : ℝ := if k ≤ y then 1 else 0

def borderedIndicator {n : ℕ} (y : Row n) (k : ℕ) (j : Fin (n + 1)) : ℝ :=
  Fin.cases 1 (fun j => -cumulativeIndicator (y j) k) j

def gapIndicator {n : ℕ} (z : Row (n + 1)) (i : Fin n) (k : ℕ) : ℝ :=
  if z i.castSucc ≤ k ∧ k < z i.succ then 1 else 0

theorem cumulativeIndicator_difference (a b k : ℕ) (hab : a < b) :
    -cumulativeIndicator k b - -cumulativeIndicator k a =
      if a ≤ k ∧ k < b then 1 else 0 := by
  by_cases ha : a ≤ k
  · by_cases hb : b ≤ k
    · have hk : ¬ k < b := by omega
      simp [cumulativeIndicator, ha, hb, hk]
    · have hk : k < b := by omega
      simp [cumulativeIndicator, ha, hb, hk]
  · have hb : ¬ b ≤ k := by omega
    simp [cumulativeIndicator, ha, hb]

theorem gapIndicator_det {n : ℕ} (z : Row (n + 1)) (hz : StrictMono z)
    (y : Row n) (hy : StrictMono y) :
    Matrix.det (fun i j => gapIndicator z i (y j)) = if Interlaces y z then 1 else 0 := by
  rw [Matrix.det_apply']
  have hzero (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
      (∏ i, gapIndicator z (σ i) (y i)) = 0 := by
    by_contra hprod
    have hgap : ∀ i, z (σ i).castSucc ≤ y i ∧ y i < z (σ i).succ := by
      intro i
      by_contra hne
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gapIndicator, hne]))
    have hm : StrictMono σ := by
      intro i j hij
      by_contra hle
      have hne : (σ i).val ≠ (σ j).val := by
        intro hh
        exact hij.ne (σ.injective (Fin.ext hh))
      have hji : σ j < σ i := by omega
      have hfin : (σ j).succ ≤ (σ i).castSucc := Nat.succ_le_of_lt hji
      have hzz := hz.monotone hfin
      have hi := hgap i
      have hj := hgap j
      have hyy := hy hij
      omega
    exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    by_cases h : Interlaces y z
    · rw [ite_eq_left h]
      apply Finset.prod_eq_one
      intro i _
      simp [gapIndicator, h i]
    · rw [ite_eq_right h]
      change ¬ ∀ i, z i.castSucc ≤ y i ∧ y i < z i.succ at h
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gapIndicator, hi])
  · intro σ _ hσ
    rw [hzero σ hσ, mul_zero]
  · simp

/-- The determinant has exactly the paper's interlacing support. -/
theorem borderedIndicator_det {n : ℕ} (z : Row (n + 1)) (hz : StrictMono z)
    (y : Row n) (hy : StrictMono y) :
    Matrix.det (fun i j => borderedIndicator y (z i) j) = if Interlaces y z then 1 else 0 := by
  rw [determinant_row_differences _ (fun _ => rfl)]
  have he : (fun i j : Fin n =>
      borderedIndicator y (z i.succ) j.succ - borderedIndicator y (z i.castSucc) j.succ) =
      (fun i j => gapIndicator z i (y j)) := by
    ext i j
    simp only [borderedIndicator, Fin.cases_succ]
    exact cumulativeIndicator_difference _ _ _ (hz Fin.castSucc_lt_succ)
  rw [he, gapIndicator_det z hz y hy]

theorem link_eq_borderedIndicator (E : Environment) {n : ℕ}
    (z : W (n + 1)) (y : W n) :
    link E z.val y.val =
      (∏ i, (E.rate (y.val i))⁻¹) * Matrix.det (fun i j => borderedIndicator y.val (z.val i) j) := by
  rw [borderedIndicator_det z.val z.property y.val y.property]
  by_cases h : Interlaces y.val z.val <;> simp [link, h]

end DetStructures.IT
