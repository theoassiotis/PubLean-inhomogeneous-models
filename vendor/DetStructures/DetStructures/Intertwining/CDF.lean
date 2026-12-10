module
public import DetStructures.Intertwining.CauchyBinet
public import DetStructures.Intertwining.Indicators
public import DetStructures.KarlinMcGregor
public import DetStructures.BirthDuality

/-! The cross-level determinant identity, proved from exact cumulative birth
masses and the interlacing indicator, without a two-level kernel assumption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.IT

def borderedCDF (E : Environment) (t : ℝ) {n : ℕ} (x : Row (n + 1)) (y : Row n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.cases 1 (fun j => -cumulative E t (x i) (y j)) j

def differenceCDF (E : Environment) (t : ℝ) {n : ℕ} (x : Row (n + 1)) (y : Row n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => cumulative E t (x i.castSucc) (y j) - cumulative E t (x i.succ) (y j)

theorem borderedCDF_det (E : Environment) (t : ℝ) {n : ℕ} (x : Row (n + 1)) (y : Row n) :
    (borderedCDF E t x y).det = (differenceCDF E t x y).det := by
  rw [determinant_row_differences _ (fun _ => rfl)]
  congr 1
  ext i j
  simp only [borderedCDF, Fin.cases_succ, differenceCDF]
  ring

theorem cumulativeIndicator_hasSum (E : Environment) (t : ℝ) (x y : ℕ) :
    HasSum (fun k => birth E t x k * -cumulativeIndicator y k) (-cumulative E t x y) := by
  have hz (k : ℕ) (hk : k ∉ Finset.range (y + 1)) :
      birth E t x k * -cumulativeIndicator y k = 0 := by
    have hyk : ¬ k ≤ y := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [cumulativeIndicator, hyk]
  have hs : Summable (fun k => birth E t x k * -cumulativeIndicator y k) :=
    summable_of_ne_finset_zero hz
  apply hs.hasSum_iff.mpr
  rw [tsum_eq_sum hz]
  unfold cumulative
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hky : k ≤ y := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp [cumulativeIndicator, hky]

/-- The left side of (18), with explicit convergence and a finite CDF determinant. -/
theorem km_link_hasSum_CDF (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (x : W (n + 1)) (y : W n) :
    HasSum (fun z : W (n + 1) => karlinMcGregor E (n + 1) t x.val z.val * link E z.val y.val)
      ((∏ i, (E.rate (y.val i))⁻¹) * (differenceCDF E t x.val y.val).det) := by
  let A : Matrix (Fin (n + 1)) ℕ ℝ := fun i k => birth E t (x.val i) k
  let B : Matrix ℕ (Fin (n + 1)) ℝ := fun k j => borderedIndicator y.val k j
  have hentry : ∀ i j, HasSum (fun k => A i k * B k j) (borderedCDF E t x.val y.val i j) := by
    intro i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [A, B, borderedIndicator, borderedCDF, Fin.cases_zero, mul_one] using
        (birth_countingProbability E t ht (x.val i)).2.1.hasSum_iff.mpr
          (birth_countingProbability E t ht (x.val i)).2.2
    · exact cumulativeIndicator_hasSum E t (x.val i) (y.val j)
  have hnon : ∀ z : KM.CountableCauchyBinet.Ordered (n + 1),
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det * (Matrix.of fun i j => B (z.val i) j).det := by
    intro z
    change 0 ≤ karlinMcGregor E (n + 1) t x.val z.val *
      Matrix.det (fun i j => borderedIndicator y.val (z.val i) j)
    rw [borderedIndicator_det z.val z.property y.val y.property]
    apply mul_nonneg (karlinMcGregor_nonneg E (n + 1) t ht x z)
    split_ifs <;> norm_num
  have hh := (KM.CountableCauchyBinet.determinant_comp A B
    (borderedCDF E t x.val y.val) hentry hnon).mul_left (∏ i, (E.rate (y.val i))⁻¹)
  rw [borderedCDF_det] at hh
  convert hh using 1
  funext z
  rw [link_eq_borderedIndicator E z y]
  let detA := karlinMcGregor E (n + 1) t x.val z.val
  let detB := Matrix.det (fun i j => borderedIndicator y.val (z.val i) j)
  let c := ∏ i, (E.rate (y.val i))⁻¹
  change detA * (c * detB) = c * (detA * detB)
  ring

                                                                               
theorem birth_interval_sum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (a b y : ℕ) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (E.rate k)⁻¹ * birth E t k y) =
      (E.rate y)⁻¹ * (cumulative E t a y - cumulative E t b y) := by
  have hstep (k : ℕ) : (E.rate k)⁻¹ * birth E t k y =
      -(E.rate y)⁻¹ * (cumulative E t (k + 1) y - cumulative E t k y) := by
    rw [birth_duality E t ht k y]
    unfold cumulative
    field_simp
  simp_rw [hstep]
  rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun k => cumulative E t k y) hab]
  ring

theorem link_comp_eq_finite (E : Environment) (t : ℝ) {n : ℕ}
    (x : W (n + 1)) (y : W n) :
    (∑' w : W n, link E x.val w.val * karlinMcGregor E n t w.val y.val) =
      ∑ w ∈ interlacingRows x.val, (∏ i, (E.rate (w i))⁻¹) * karlinMcGregor E n t w y.val := by
  have he : (∑' w : W n, link E x.val w.val * karlinMcGregor E n t w.val y.val) =
      ∑' w : Row n, if StrictMono w then link E x.val w * karlinMcGregor E n t w y.val else 0 := by
    simpa only [W, Set.coe_ofPred, Set.indicator_apply, Set.mem_ofPred_eq] using
      tsum_subtype {w : Row n | StrictMono w}
        (fun w => link E x.val w * karlinMcGregor E n t w y.val)
  rw [he, tsum_eq_sum (s := interlacingRows x.val)]
  · apply Finset.sum_congr rfl
    intro w hw
    have hw' := (mem_interlacingRows x.val w).mp hw
    simp [interlaces_strictMono x.property hw', link, hw']
  · intro w hw
    have hw' := (mem_interlacingRows x.val w).not.mp hw
    simp [link, hw']

/-- The right side of (18) is the same finite CDF determinant. -/
theorem link_km_eq_CDF (E : Environment) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (x : W (n + 1)) (y : W n) :
    (∑' w : W n, link E x.val w.val * karlinMcGregor E n t w.val y.val) =
      (∏ i, (E.rate (y.val i))⁻¹) * (differenceCDF E t x.val y.val).det := by
  rw [link_comp_eq_finite]
  let D := (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap
  have hexpand : Matrix.det (fun i j : Fin n =>
      ∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ), (E.rate k)⁻¹ * birth E t k (y.val j)) =
      ∑ w ∈ interlacingRows x.val, (∏ i, (E.rate (w i))⁻¹) * karlinMcGregor E n t w y.val := by
    have hrows : (fun i j : Fin n => ∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ),
        (E.rate k)⁻¹ * birth E t k (y.val j)) =
        (fun i => ∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ),
          (E.rate k)⁻¹ • (fun j : Fin n => birth E t k (y.val j))) := by
      ext i j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrows]
    change D (fun i => ∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ),
      (E.rate k)⁻¹ • (fun j : Fin n => birth E t k (y.val j))) = _
    rw [D.map_sum_finset]
    apply Finset.sum_congr rfl
    intro w _
    exact D.map_smul_univ (fun i => (E.rate (w i))⁻¹) (fun i j => birth E t (w i) (y.val j))
  rw [← hexpand]
  have he : (fun i j : Fin n => ∑ k ∈ Finset.Ico (x.val i.castSucc) (x.val i.succ),
      (E.rate k)⁻¹ * birth E t k (y.val j)) =
      (Matrix.of fun i j : Fin n => (E.rate (y.val j))⁻¹ * differenceCDF E t x.val y.val i j) := by
    ext i j
    exact birth_interval_sum E t ht _ _ _ (x.property.monotone (Fin.castSucc_le_succ i))
  rw [he, Matrix.det_mul_row]

end DetStructures.IT
