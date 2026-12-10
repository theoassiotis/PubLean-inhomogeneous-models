module

public import KM.NaturalCoherentHeatMass
public import KM.NaturalSpectralExpansionConvolution
public import KM.UpIntertwining

/-! The convolution matrices in the proof of Proposition 8.4.
The same-size link has weak order. The up link has a virtual last column;
the complementary strict step has the negative dual weight. The virtual
column retains only the zeroth degree and contributes `p(0)`. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.CoherentSpectralMass
open NaturalSpectralExpansion ConcreteSpectralTails HalfLineChambers

def coefficientArray (R : Rates) (w : Measure ℝ) (dual : Bool) (t : ℝ)
    (p : Polynomial ℝ) (k : ℕ) : Matrix (Fin k) ℕ ℝ :=
  Matrix.of fun i u => powerCoefficient R w dual t p i.rev.val u

def sameLinkArray (R : Rates) {k : ℕ} (y : Fin k → ℕ) : Matrix ℕ (Fin k) ℝ :=
  Matrix.of fun u j => if y j ≤ u then weight R (y j) else 0

def upLinkArray (R : Rates) {k : ℕ} (y : Fin k → ℕ) : Matrix ℕ (Fin (k+1)) ℝ :=
  Matrix.of fun u j => Fin.lastCases 1 (fun j => if u ≤ y j then dualWeight R (y j) else 0) j

theorem signedMatrix_transpose_eq_array (R : Rates) (dual : Bool)
    (w : Measure ℝ) (t : ℝ) (p : Polynomial ℝ) {k : ℕ} (ν : Fin k → ℕ) :
    (signedMatrix R dual w (testFunction t p) ν).transpose =
      Matrix.of (fun i j : Fin k => coefficientArray R w dual t p k i (ν j)) := by
  ext i j
  change weight (activeRates R dual) (ν j) *
      (∫ x, (Q R dual (ν j)).eval x * (-x) ^ i.rev.val * testFunction t p x
        ∂spectralMeasure R dual w) =
    ∫ x, (weight (activeRates R dual) (ν j) * (Q R dual (ν j)).eval x) *
        ((-x) ^ i.rev.val * testFunction t p x) ∂spectralMeasure R dual w
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

theorem sameLink_eq_array_det (R : Rates) (hL : R.lattice = .halfLine)
    {k : ℕ} (x y : LinkIntertwining.NatOrdered k) :
    linkSame R (sourceOrdered R hL x) (sourceOrdered R hL y) =
      (Matrix.of fun i j : Fin k => sameLinkArray R y.val (x.val i) j).det := by
  rw [LinkIntertwining.linkSame_eq_det]
  congr 1
  ext i j
  simp only [sourceOrdered_apply, natSite_val, natSite_le_natSite, sameLinkArray, Matrix.of_apply]
  split_ifs <;> ring

theorem upLink_eq_array_det (R : Rates) (hL : R.lattice = .halfLine)
    {k : ℕ} (x : LinkIntertwining.NatOrdered (k+1)) (y : LinkIntertwining.NatOrdered k) :
    linkUp R (sourceOrdered R hL x) (sourceOrdered R hL y) =
      (Matrix.of fun i j : Fin (k+1) => upLinkArray R y.val (x.val i) j).det := by
  rw [UpIntertwining.linkUp_eq_det]
  congr 1
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [UpIntertwining.upMatrix, upLinkArray]
  · simp only [UpIntertwining.upMatrix, UpIntertwining.upperLink, Fin.lastCases_castSucc,
      upLinkArray, Matrix.of_apply, sourceOrdered_apply, natSite_val, natSite_le_natSite]
    split_ifs <;> ring

theorem sameConvolution_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) {k : ℕ} (y : Fin k → ℕ) (i j : Fin k) :
    HasSum (fun u => coefficientArray R w true t p k i u * sameLinkArray R y u j)
      (coefficientArray R w false t p k i (y j)) := by
  simpa only [coefficientArray, sameLinkArray, Matrix.of_apply, mul_comm] using
    phi_powerCoefficient_hasSum R hL hA hw t ht p i.rev.val (y j)

/-- The product matrix with its last row left as the convergent zeroth
moment convolutions. Their values are immaterial to the last cofactor. -/
def upConvolution (R : Rates) (w : Measure ℝ) (t : ℝ) (p : Polynomial ℝ)
    {k : ℕ} (y : Fin k → ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases
    (Fin.lastCases (p.eval 0) (fun _ => 0) i)
    (fun j => Fin.lastCases
      (∑' u, powerCoefficient R w false t p 0 u * upLinkArray R y u j.castSucc)
      (fun i => (-R.birth 0) * coefficientArray R w true t p k i (y j)) i) j

private theorem rev_castSucc_val {k : ℕ} (i : Fin k) :
    i.castSucc.rev.val = i.rev.val + 1 := by
  simp only [Fin.val_rev, Fin.val_castSucc]
  omega

theorem upConvolution_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) {k : ℕ} (y : Fin k → ℕ) (i j : Fin (k+1)) :
    HasSum (fun u => coefficientArray R w false t p (k+1) i u * upLinkArray R y u j)
      (upConvolution R w t p y i j) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · have h0 : HasSum (fun u => powerCoefficient R w false t p 0 u) (p.eval 0) := by
        simpa using virtual_powerCoefficient_hasSum R hL hA hw t ht p 0
      simpa only [coefficientArray, upConvolution, upLinkArray, Matrix.of_apply,
        Fin.lastCases_last, Fin.rev_last, Fin.val_zero, mul_one] using h0
    · simpa only [coefficientArray, upConvolution, upLinkArray, Matrix.of_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc, rev_castSucc_val, mul_one,
        Nat.succ_ne_zero, ite_false] using
        virtual_powerCoefficient_hasSum R hL hA hw t ht p (i.rev.val + 1)
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [coefficientArray, upConvolution, Matrix.of_apply, Fin.rev_last, Fin.val_zero,
        Fin.lastCases_castSucc, Fin.lastCases_last]
      have hs := powerCoefficient_summable R hL hA hw false t ht p 0
      apply Summable.hasSum
      apply (hs.abs.mul_right (|dualWeight R (y j)|)).of_norm_bounded
      intro u
      by_cases h : u ≤ y j <;> simp [upLinkArray, h, Real.norm_eq_abs, mul_nonneg]
    · simp only [coefficientArray, upConvolution, Matrix.of_apply, Fin.lastCases_castSucc,
        rev_castSucc_val]
      have hT := virtual_powerCoefficient_hasSum R hL hA hw t ht p (i.rev.val+1)
      simp only [Nat.succ_ne_zero, ite_false] at hT
      have h := (hatPhi_powerCoefficient_hasSum R hL hA hw t ht p i.rev.val (y j)).add
        (hT.mul_left (dualWeight R (y j)))
      simp only [mul_zero, add_zero] at h
      apply h.congr_fun
      intro u
      by_cases hu : u ≤ y j
      · simp [upLinkArray, hu, not_lt_of_ge hu, mul_comm]
      · have ht' : y j < u := lt_of_not_ge hu
        simp [upLinkArray, hu, ht', neg_add_cancel]

                                                                         
                                                                
                                                                             
theorem upConvolution_det (R : Rates) (w : Measure ℝ) (t : ℝ) (p : Polynomial ℝ)
    {k : ℕ} (y : Fin k → ℕ) :
    (upConvolution R w t p y).det = p.eval 0 * (-R.birth 0)^k *
      (signedMatrix R true w (testFunction t p) y).det := by
  let C := upConvolution R w t p y
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    coefficientArray R w true t p k i (y j)
  have hsign : (-1 : ℝ) ^ (k+k) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have hzero (i : Fin k) : C i.castSucc (Fin.last k) = 0 := by
    simp [C, upConvolution]
  have hlast : C (Fin.last k) (Fin.last k) = p.eval 0 := by
    simp [C, upConvolution]
  have hcofactor : C.det = p.eval 0 * (C.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_column _ (Fin.last k), Fin.sum_univ_castSucc]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      hlast, Fin.val_last, hsign, one_mul, Fin.succAbove_last]
  have hminor : C.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of (fun i j : Fin k => (-R.birth 0) * D i j) := by
    ext i j
    simp [C, D, upConvolution]
  have hscale : (C.submatrix Fin.castSucc Fin.castSucc).det = (-R.birth 0)^k * D.det := by
    rw [hminor]
    simpa only [Finset.prod_const, Finset.card_fin] using
      Matrix.det_mul_column (fun _ : Fin k => -R.birth 0) D
  have hD : D.det = (signedMatrix R true w (testFunction t p) y).det := by
    change (Matrix.of (fun i j : Fin k => coefficientArray R w true t p k i (y j))).det = _
    rw [← signedMatrix_transpose_eq_array, Matrix.det_transpose]
  rw [show (upConvolution R w t p y).det = C.det from rfl, hcofactor, hscale, hD,
    mul_assoc]

#print axioms sameConvolution_hasSum
#print axioms upConvolution_hasSum
#print axioms upConvolution_det
end KM.CoherentSpectralMass
