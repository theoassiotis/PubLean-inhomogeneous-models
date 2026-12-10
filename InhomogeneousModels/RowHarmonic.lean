module

public import InhomogeneousModels.RowGibbs
public import InhomogeneousModels.ScalarEstimates
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Set Filter
open scoped BigOperators Topology

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

private theorem sum_add_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) + 1 ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    calc
      f i + (∑ j ∈ s, f j) + 1 ≤ (f i + 1) * ((∑ j ∈ s, f j) + 1) := by
        calc
          _ ≤ f i + (∑ j ∈ s, f j) + 1 + f i * (∑ j ∈ s, f j) := Nat.le_add_right _ _
          _ = _ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- A coordinatewise version of the polynomial tower bound. -/
theorem rowH_le_prod (a : Rates) {n : ℕ} (y : W n) :
    rowH a n y ≤ a.lower⁻¹ ^ rowDegree n *
      ∏ i : Fin n, (y.val i + 1 : ℝ) ^ rowDegree n := by
  have h := rowH_le a y (M := ∑ i, y.val i)
    (fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hp : (∑ i : Fin n, (y.val i : ℝ)) + 1 ≤ ∏ i : Fin n, (y.val i + 1 : ℝ) := by
    exact_mod_cast sum_add_one_le_prod Finset.univ y.val
  calc
    rowH a n y ≤ ((∑ i : Fin n, (y.val i : ℝ)) + 1) ^ rowDegree n *
        a.lower⁻¹ ^ rowDegree n := by simpa [mul_pow] using h
    _ ≤ (∏ i : Fin n, (y.val i + 1 : ℝ)) ^ rowDegree n * a.lower⁻¹ ^ rowDegree n := by
      apply mul_le_mul_of_nonneg_right
      · exact pow_le_pow_left₀ (by positivity) hp _
      · exact pow_nonneg (inv_nonneg.mpr a.lowerPositive.le) _
    _ = _ := by rw [Finset.prod_pow,mul_comm]

private theorem summable_shifted_polynomial_geometric {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d : ℕ) :
    Summable (fun k : ℕ => (k + 1 : ℝ) ^ d * r ^ k) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r := r) d
    (by simpa [Real.norm_eq_abs,abs_of_pos hr] using hr')).comp_injective Nat.succ_injective
  have ht := hs.div_const r
  apply ht.congr
  intro k
  simp only [Function.comp_apply,Nat.cast_succ,pow_succ]
  field_simp [hr.ne']

/-- The polynomial tower times every absolute row minor is summable. The
geometric scalar decay is Proposition 3.8. -/
theorem rowMinor_rowH_summable {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) {n : ℕ} (x : W n) :
    Summable (fun y : W n => ‖rowMinor a C f x y‖ * rowH a n y) := by
  obtain ⟨r,hr,hr',hA⟩ := proposition38_row_decay hR hC hf
  choose A hApos hAbound using fun i : Fin n => hA (x.val i)
  let d := rowDegree n
  let H (y : W n) := a.lower⁻¹ ^ d * ∑ σ : Equiv.Perm (Fin n),
    ∏ i : Fin n, A (σ i) * ((y.val i + 1 : ℝ) ^ d * r ^ y.val i)
  have hH : Summable H := by
    have hσ (σ : Equiv.Perm (Fin n)) : Summable (fun y : W n =>
        ∏ i : Fin n, A (σ i) * ((y.val i + 1 : ℝ) ^ d * r ^ y.val i)) :=
      ComplexCauchyBinet.summable_ordered_products
        (fun i k => A (σ i) * ((k + 1 : ℝ) ^ d * r ^ k))
        (fun i k => mul_nonneg (hApos _) (mul_nonneg (by positivity) (pow_nonneg hr.le _)))
        (fun i => (summable_shifted_polynomial_geometric hr hr' d).mul_left (A (σ i)))
    exact (summable_sum (fun σ _ => hσ σ)).mul_left (a.lower⁻¹ ^ d)
  apply Summable.of_nonneg_of_le (fun y => mul_nonneg (norm_nonneg _) (rowH_pos a y).le) ?_ hH
  intro y
  have hd := ComplexCauchyBinet.norm_det_le_leibniz
    (fun i j : Fin n => toeplitz a C f (x.val i) (y.val j))
  have hupper : ‖rowMinor a C f x y‖ ≤ ∑ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, A (σ i) * r ^ y.val i := by
    apply hd.trans
    apply Finset.sum_le_sum
    intro σ _
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hAbound _ _)
  calc
    ‖rowMinor a C f x y‖ * rowH a n y ≤
        (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A (σ i) * r ^ y.val i) *
          (a.lower⁻¹ ^ d * ∏ i : Fin n, (y.val i + 1 : ℝ) ^ d) :=
      mul_le_mul hupper (rowH_le_prod a y) (rowH_pos a y).le
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ =>
          mul_nonneg (hApos _) (pow_nonneg hr.le _))
    _ = H y := by
      unfold H
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [mul_left_comm (∏ i : Fin n, A (σ i) * r ^ y.val i) (a.lower⁻¹ ^ d),
        ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      ring

/-- Absolute summability permits the induction in Proposition 4.9 to
interchange the row and link sums. -/
theorem rowH_harmonic_of_summable {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1)
    (hweighted : ∀ n (y : W n),
      Summable (fun z : W n => ‖rowMinor a C f y z‖ * rowH a n z))
    {n : ℕ} (y : W n) :
    (∑' z : W n, rowMinor a C f y z * (rowH a n z : ℂ)) = (rowH a n y : ℂ) := by
  induction n with
  | zero =>
    let : Fintype (W 0) := Fintype.ofSubsingleton (packedRow 0)
    rw [tsum_fintype]
    have hminor (z : W 0) : rowMinor a C f y z = 1 := Matrix.det_isEmpty
    simp only [hminor,rowH_zero,Complex.ofReal_one,mul_one]
    simp [Fintype.card_ofSubsingleton]
  | succ n ih =>
    let F : W (n + 1) → W n → ℂ := fun z x =>
      rowMinor a C f y z * (phiDet a x.val z.val * (rowH a n x : ℂ))
    have hinner (z : W (n + 1)) : HasSum (fun x => ‖F z x‖)
        (‖rowMinor a C f y z‖ * rowH a (n + 1) z) := by
      convert (weightedLink_rowH_hasSum a z).mul_left ‖rowMinor a C f y z‖ using 1
      funext x
      simp only [F,norm_mul,phiDet_eq_weightedLink,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (weightedLink_nonneg a z x),abs_of_nonneg (rowH_pos a x).le]
    have hF : Summable (Function.uncurry F) := by
      apply Summable.of_norm
      apply (summable_prod_of_nonneg (fun p => norm_nonneg (F p.1 p.2))).mpr
      exact ⟨fun z => (hinner z).summable,
        (hweighted (n + 1) y).congr (fun z => (hinner z).tsum_eq.symm)⟩
    have hleft : (∑' z : W (n + 1), rowMinor a C f y z * (rowH a (n + 1) z : ℂ)) =
        ∑' z : W (n + 1), ∑' x : W n, F z x := by
      apply tsum_congr
      intro z
      rw [rowH_recursion,← tsum_mul_left]
    have hsummable (w : W n) :
        Summable (fun x : W n => rowMinor a C f w x * (rowH a n x : ℂ)) := by
      apply Summable.of_norm
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (rowH_pos a _).le] using hweighted n w
    have hterm (x : W n) :
        (∑' w : W n, phiDet a w.val y.val * rowMinor a C f w x) * (rowH a n x : ℂ) =
        ∑ w ∈ interlacingRows y,
          phiDet a w.val y.val * (rowMinor a C f w x * (rowH a n x : ℂ)) := by
      rw [← tsum_mul_right,tsum_eq_sum (s := interlacingRows y)]
      · exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
      · intro w hw
        rw [phiDet_eq_weightedLink]
        simp [weightedLink,(mem_interlacingRows y w).not.mp hw]
    have hright : (∑' x : W n, ∑' z : W (n + 1), F z x) = (rowH a (n + 1) y : ℂ) := by
      unfold F
      simp_rw [← mul_assoc,tsum_mul_right,theorem46 hR hC hf hfzero,hterm]
      rw [Summable.tsum_finsetSum (fun w _ => (hsummable w).mul_left (phiDet a w.val y.val))]
      simp_rw [tsum_mul_left,ih]
      rw [rowH_recursion,tsum_eq_sum (s := interlacingRows y)]
      intro w hw
      rw [phiDet_eq_weightedLink]
      simp [weightedLink,(mem_interlacingRows y w).not.mp hw]
    exact hleft.trans (hF.tsum_comm.symm.trans hright)

/-- Proposition 4.9. The geometric scalar estimate justifies every weighted
sum and the interchange in the source's induction on the number of rows. -/
theorem proposition49 {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1)
    {n : ℕ} (y : W n) :
    HasSum (fun z : W n => rowMinor a C f y z * (rowH a n z : ℂ)) (rowH a n y : ℂ) := by
  have hs : Summable (fun z : W n => rowMinor a C f y z * (rowH a n z : ℂ)) := by
    apply Summable.of_norm
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (rowH_pos a _).le] using rowMinor_rowH_summable hR hC hf y
  exact (rowH_harmonic_of_summable hR hC hf hfzero
    (fun _ y => rowMinor_rowH_summable hR hC hf y) y) ▸ hs.hasSum

theorem rowHKernel_hasSum_one {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1)
    {n : ℕ} (y : W n) :
    HasSum (rowHKernel a C f y) 1 := by
  have h := (proposition49 hR hC hf hfzero y).div_const (rowH a n y : ℂ)
  have heq : (fun z : W n => rowMinor a C f y z * (rowH a n z : ℂ) / (rowH a n y : ℂ)) =
      rowHKernel a C f y := by
    funext z
    unfold rowHKernel
    ring
  simpa only [heq,div_self (rowH_cast_ne_zero a y)] using h

end InhomogeneousModels
