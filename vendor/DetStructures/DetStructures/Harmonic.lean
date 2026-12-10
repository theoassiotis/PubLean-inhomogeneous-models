module

public import DetStructures.Statements
public import Mathlib.Data.Fintype.Pi

   
                                                                         
                                     

                                               
                                                                      
                                                                     
                                                                    
                                                                              
                                                                      
                                  
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

                                                                               
def interlacingRows {n : ℕ} (x : Row (n + 1)) : Finset (Row n) :=
  Fintype.piFinset (fun i => Finset.Ico (x i.castSucc) (x i.succ))

@[simp] theorem mem_interlacingRows {n : ℕ} (x : Row (n + 1)) (y : Row n) :
    y ∈ interlacingRows x ↔ Interlaces y x := by
  simp only [interlacingRows, Fintype.mem_piFinset, Finset.mem_Ico, Interlaces]

theorem interlaces_strictMono {n : ℕ} {x : Row (n + 1)} (hx : StrictMono x)
    {y : Row n} (hy : Interlaces y x) : StrictMono y := by
  intro i j hij
  have hij' : i.succ ≤ j.castSucc := by
    exact Nat.succ_le_of_lt hij
  exact (hy i).2.trans_le ((hx.monotone hij').trans (hy j).1)

private theorem harmonic_rate_pos (E : Environment) (k : ℕ) : 0 < E.rate k :=
  E.lower_pos.trans_le (E.lower_le k)

theorem h_eq_sum_interlacing (E : Environment) {n : ℕ} (x : Row (n + 1))
    (hx : StrictMono x) :
    h E (n + 1) x = ∑ y ∈ interlacingRows x,
      (∏ i, (E.rate (y i))⁻¹) * h E n y := by
  change (∑' y : Row n, if StrictMono y then link E x y * h E n y else 0) = _
  rw [tsum_eq_sum (s := interlacingRows x)]
  · apply Finset.sum_congr rfl
    intro y hy
    have hy' := (mem_interlacingRows x y).mp hy
    simp [interlaces_strictMono hx hy', link, hy']
  · intro y hy
    have hy' := (mem_interlacingRows x y).not.mp hy
    simp [link, hy']

/-- Positivity is proved from the recursive sum, before the determinant formula. -/
theorem h_pos (E : Environment) {n : ℕ} (x : Row n) (hx : StrictMono x) :
    0 < h E n x := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [h_eq_sum_interlacing E x hx]
    apply Finset.sum_pos
    · intro y hy
      exact mul_pos (Finset.prod_pos (fun i _ => inv_pos.mpr (harmonic_rate_pos E (y i))))
        (ih y (interlaces_strictMono hx ((mem_interlacingRows x y).mp hy)))
    · refine ⟨(fun i => x i.castSucc), ?_⟩
      rw [mem_interlacingRows]
      intro i
      exact ⟨le_rfl, hx Fin.castSucc_lt_succ⟩

theorem determinant_row_differences {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hcol : ∀ i, A i 0 = 1) :
    A.det = Matrix.det (fun i j : Fin n => A i.succ j.succ - A i.castSucc j.succ) := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i => Fin.cases (A 0) (fun k j => A k.succ j - A k.castSucc j) i
  calc
    A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun _ => rfl) (fun i j => by simp [B])
    _ = (B.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [B, hcol]
    _ = _ := rfl

theorem iteratedSum_difference (E : Environment) (a b j : ℕ) (hab : a ≤ b) :
    iteratedSum E (j + 1) b - iteratedSum E (j + 1) a =
      ∑ k ∈ Finset.Ico a b, (E.rate k)⁻¹ * iteratedSum E j k := by
  exact (Finset.sum_Ico_eq_sub _ hab).symm

/-- The transpose orientation allows row multilinearity to expand each gap. -/
theorem iteratedSum_det_interlacing (E : Environment) {n : ℕ}
    (x : Row (n + 1)) (hx : StrictMono x) :
    Matrix.det (fun i j : Fin (n + 1) => iteratedSum E j.val (x i)) =
      ∑ y ∈ interlacingRows x, (∏ i, (E.rate (y i))⁻¹) *
        Matrix.det (fun i j : Fin n => iteratedSum E j.val (y i)) := by
  rw [determinant_row_differences _ (fun _ => rfl)]
  let D := (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap
  have he : (fun i j : Fin n =>
      iteratedSum E j.succ.val (x i.succ) -
        iteratedSum E j.succ.val (x i.castSucc)) =
      (fun i => ∑ k ∈ Finset.Ico (x i.castSucc) (x i.succ),
        (E.rate k)⁻¹ • (fun j : Fin n => iteratedSum E j.val k)) := by
    ext i j
    simp only [Fin.val_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact iteratedSum_difference E _ _ _ (hx.monotone (Fin.castSucc_le_succ i))
  rw [he]
  change D (fun i => ∑ k ∈ Finset.Ico (x i.castSucc) (x i.succ),
    (E.rate k)⁻¹ • (fun j : Fin n => iteratedSum E j.val k)) = _
  rw [D.map_sum_finset]
  apply Finset.sum_congr rfl
  intro y _
  exact D.map_smul_univ (fun i => (E.rate (y i))⁻¹)
    (fun i j => iteratedSum E j.val (y i))

/-- Lemma 2.11, with the recursively defined harmonic function. -/
theorem h_eq_determinant (E : Environment) {n : ℕ} (x : Row n) (hx : StrictMono x) :
    h E n x = Matrix.det (fun i j => iteratedSum E i.val (x j)) := by
  have htranspose : h E n x = Matrix.det (fun i j : Fin n => iteratedSum E j.val (x i)) := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [h_eq_sum_interlacing E x hx, iteratedSum_det_interlacing E x hx]
      apply Finset.sum_congr rfl
      intro y hy
      rw [ih y (interlaces_strictMono hx ((mem_interlacingRows x y).mp hy))]
  rw [htranspose, ← Matrix.det_transpose]
  rfl

theorem harmonicDeterminant : HarmonicDeterminantTarget := by
  intro E n _ x
  exact ⟨h_pos E x.val x.property, h_eq_determinant E x.val x.property⟩

/-- The recursive sum may equivalently be taken over the strict chamber. -/
theorem h_eq_chamber_tsum (E : Environment) {n : ℕ} (x : Row (n + 1)) :
    h E (n + 1) x = ∑' y : W n, link E x y.val * h E n y.val := by
  change (∑' y : Row n, if StrictMono y then link E x y * h E n y else 0) = _
  simpa only [W, Set.coe_ofPred, Set.indicator_apply, Set.mem_ofPred_eq] using
    (tsum_subtype {y : Row n | StrictMono y}
      (fun y => link E x y * h E n y)).symm

theorem link_nonneg (E : Environment) {n : ℕ} (x : Row (n + 1)) (y : Row n) :
    0 ≤ link E x y := by
  unfold link
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (harmonic_rate_pos E (y i)).le)
  · exact le_rfl

theorem doobLink_nonneg (E : Environment) {n : ℕ} (x : W (n + 1)) (y : W n) :
    0 ≤ doobLink E x.val y.val := by
  exact mul_nonneg
    (div_nonneg (h_pos E y.val y.property).le (h_pos E x.val x.property).le)
    (link_nonneg E x.val y.val)

theorem doobLink_summable (E : Environment) {n : ℕ} (x : Row (n + 1)) :
    Summable (fun y : W n => doobLink E x y.val) := by
  apply summable_of_ne_finset_zero (s := (interlacingRows x).subtype StrictMono)
  intro y hy
  have hy' : ¬ Interlaces y.val x := by
    simpa only [Finset.mem_subtype, mem_interlacingRows] using hy
  simp [doobLink, link, hy']

theorem doobLink_tsum (E : Environment) {n : ℕ} (x : W (n + 1)) :
    (∑' y : W n, doobLink E x.val y.val) = 1 := by
  calc
    (∑' y : W n, doobLink E x.val y.val) =
        ∑' y : W n, (link E x.val y.val * h E n y.val) / h E (n + 1) x.val := by
      apply tsum_congr
      intro y
      rw [doobLink, div_mul_eq_mul_div, mul_comm (h E n y.val)]
    _ = (∑' y : W n, link E x.val y.val * h E n y.val) / h E (n + 1) x.val := by
      simp only [div_eq_mul_inv, tsum_mul_right]
    _ = 1 := by
      rw [← h_eq_chamber_tsum, div_self (h_pos E x.val x.property).ne']

/-- Equation (19): the positive harmonic normalisation is a genuine
probability density on the lower chamber, including the level-zero case. -/
theorem linkFoundation : LinkFoundationTarget := by
  intro E n x
  exact ⟨h_pos E x.val x.property, fun y => doobLink_nonneg E x y,
    doobLink_summable E x.val, doobLink_tsum E x⟩

end DetStructures
