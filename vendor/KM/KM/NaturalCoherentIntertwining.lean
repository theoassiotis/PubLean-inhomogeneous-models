module

public import KM.NaturalCoherentConvolutions
public import KM.SignedCountableCauchyBinet
public import KM.NormalizedLinks

                                                                     
                                                                       
                                                                     
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators

namespace KM.CoherentSpectralMass
open ConcreteSpectralTails (testFunction)
open HalfLineChambers (toNatOrdered sourceOrdered sourceOrderedEquiv
  toNatOrdered_sourceOrdered sourceOrdered_toNatOrdered)

/-- The same-size convolution of a signed moment determinant with its
weighted interlacing link, before the harmonic normalization. -/
theorem signed_same_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) {n : ℕ} (y : Chamber R.lattice n) :
    HasSum (fun x : Chamber R.lattice n =>
      (signedMatrix R true w (testFunction t p) (toNatOrdered R hL x).val).det *
        linkSame R x y)
      (signedMatrix R false w (testFunction t p) (toNatOrdered R hL y).val).det := by
  let z := toNatOrdered R hL y
  let A := coefficientArray R w true t p n
  let B := sameLinkArray R z.val
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    coefficientArray R w false t p n i (z.val j)
  have h := SignedCountableCauchyBinet.determinant_comp A B C
    (fun i j => sameConvolution_hasSum R hL hA hw t ht p z.val i j)
  have hC : C.det = (signedMatrix R false w (testFunction t p) z.val).det := by
    change (Matrix.of fun i j : Fin n => coefficientArray R w false t p n i (z.val j)).det = _
    rw [← signedMatrix_transpose_eq_array, Matrix.det_transpose]
  rw [hC] at h
  apply (sourceOrderedEquiv R hL n).hasSum_iff.mp
  apply h.congr_fun
  intro x
  symm
  change (Matrix.of fun i j : Fin n => coefficientArray R w true t p n i (x.val j)).det *
      (Matrix.of fun i j : Fin n => sameLinkArray R z.val (x.val i) j).det =
    (signedMatrix R true w (testFunction t p)
      (toNatOrdered R hL (sourceOrdered R hL x)).val).det * linkSame R (sourceOrdered R hL x) y
  rw [← signedMatrix_transpose_eq_array, Matrix.det_transpose, ← sameLink_eq_array_det R hL x z,
    toNatOrdered_sourceOrdered, show sourceOrdered R hL z = y from sourceOrdered_toNatOrdered R hL y]

/-- The different-size convolution with the virtual column retained. Its
last cofactor gives the evaluation at zero and one factor `-λ(0)` per
remaining index. -/
theorem signed_up_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) {n : ℕ} (y : Chamber R.lattice n) :
    HasSum (fun x : Chamber R.lattice (n+1) =>
      (signedMatrix R false w (testFunction t p) (toNatOrdered R hL x).val).det *
        linkUp R x y)
      (p.eval 0 * (-R.birth 0)^n *
        (signedMatrix R true w (testFunction t p) (toNatOrdered R hL y).val).det) := by
  let z := toNatOrdered R hL y
  let A := coefficientArray R w false t p (n+1)
  let B := upLinkArray R z.val
  let C := upConvolution R w t p z.val
  have h := SignedCountableCauchyBinet.determinant_comp A B C
    (fun i j => upConvolution_hasSum R hL hA hw t ht p z.val i j)
  rw [show C.det = _ from upConvolution_det R w t p z.val] at h
  apply (sourceOrderedEquiv R hL (n+1)).hasSum_iff.mp
  apply h.congr_fun
  intro x
  symm
  change (Matrix.of fun i j : Fin (n+1) =>
      coefficientArray R w false t p (n+1) i (x.val j)).det *
      (Matrix.of fun i j : Fin (n+1) => upLinkArray R z.val (x.val i) j).det =
    (signedMatrix R false w (testFunction t p)
      (toNatOrdered R hL (sourceOrdered R hL x)).val).det * linkUp R (sourceOrdered R hL x) y
  rw [← signedMatrix_transpose_eq_array, Matrix.det_transpose, ← upLink_eq_array_det R hL x z,
    toNatOrdered_sourceOrdered, show sourceOrdered R hL z = y from sourceOrdered_toNatOrdered R hL y]

/-- Proposition 8.4 (85), the normalized link from a dual row to the
original row of the same positive length. -/
theorem proposition84_same (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    HasSum (fun x : Chamber R.lattice (n+1) =>
      mass R hL true w (testFunction t p) n x * NormalizedLinks.same R hL x y)
      (mass R hL false w (testFunction t p) n y) := by
  let c := (PackedPolynomial.scalar R (n+1))⁻¹
  let hy := RecursiveHarmonic.original R hL n y
  have h := (signed_same_hasSum R hL hA hw t ht p y).mul_left (c * hy)
  have htarget :
      c * hy * (signedMatrix R false w (testFunction t p) (toNatOrdered R hL y).val).det =
        mass R hL false w (testFunction t p) n y := by
    rw [mass]
    change c * hy * _ = c * _ * hy
    ring
  rw [htarget] at h
  apply h.congr_fun
  intro x
  rw [mass, NormalizedLinks.same]
  symm
  have hx : RecursiveHarmonic.dual R hL n x ≠ 0 := ((RecursiveHarmonic.positive hA.1 hL n).2 x).ne'
  change c * hy * (_ * linkSame R x y) =
    c * _ * RecursiveHarmonic.dual R hL n x *
      (linkSame R x y * hy / RecursiveHarmonic.dual R hL n x)
  field_simp [hx]

private theorem inv_scalar_succ_mul (R : Rates) (hR : PositiveRates R) (n : ℕ) :
    (PackedPolynomial.scalar R (n+1))⁻¹ * (-R.birth 0)^n =
      (PackedPolynomial.scalar R n)⁻¹ := by
  have hp : (-R.birth 0)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr
    (by simpa using (hR.birth_nat_pos 0).ne'))
  rw [PackedPolynomial.scalar_succ, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hp, one_mul]

private theorem up_normalized_hasSum (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (n : ℕ) (y : Chamber R.lattice n) :
    HasSum (fun x : Chamber R.lattice (n+1) =>
      mass R hL false w (testFunction t p) n x * NormalizedLinks.up R hL x y)
      (p.eval 0 * ((PackedPolynomial.scalar R n)⁻¹ *
        (signedMatrix R true w (testFunction t p) (toNatOrdered R hL y).val).det *
        NormalizedLinks.lower R hL n y)) := by
  let c := (PackedPolynomial.scalar R (n+1))⁻¹
  let hy := NormalizedLinks.lower R hL n y
  let D := (signedMatrix R true w (testFunction t p) (toNatOrdered R hL y).val).det
  have h := (signed_up_hasSum R hL hA hw t ht p y).mul_left (c * hy)
  have htarget : c * hy * (p.eval 0 * (-R.birth 0)^n * D) =
      p.eval 0 * ((PackedPolynomial.scalar R n)⁻¹ * D * hy) := by
    rw [← inv_scalar_succ_mul R hA.1 n]
    change c * hy * (p.eval 0 * (-R.birth 0)^n * D) = p.eval 0 * (c * (-R.birth 0)^n * D * hy)
    ring
  rw [htarget] at h
  apply h.congr_fun
  intro x
  rw [mass, NormalizedLinks.up]
  symm
  have hx : RecursiveHarmonic.original R hL n x ≠ 0 := ((RecursiveHarmonic.positive hA.1 hL n).1 x).ne'
  change c * hy * (_ * linkUp R x y) =
    c * _ * RecursiveHarmonic.original R hL n x *
      (linkUp R x y * hy / RecursiveHarmonic.original R hL n x)
  field_simp [hx]

/-- The normalized link to the smaller dual row before imposing
`ψ(0)=1`. The exact residual factor is the virtual-column value. -/
theorem up_hasSum_eval_zero (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    HasSum (fun x : Chamber R.lattice (n+2) =>
      mass R hL false w (testFunction t p) (n+1) x * NormalizedLinks.up R hL x y)
      (p.eval 0 * mass R hL true w (testFunction t p) n y) := by
  exact up_normalized_hasSum R hL hA hw t ht p (n+1) y

/-- Proposition 8.4 (84), with the paper's normalization at zero. -/
theorem proposition84_up (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (hψ : testFunction t p 0 = 1) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    HasSum (fun x : Chamber R.lattice (n+2) =>
      mass R hL false w (testFunction t p) (n+1) x * NormalizedLinks.up R hL x y)
      (mass R hL true w (testFunction t p) n y) := by
  have hp : p.eval 0 = 1 := by simpa [testFunction] using hψ
  simpa only [hp, one_mul] using up_hasSum_eval_zero R hL hA hw t ht p n y

/-- The same signed calculation for the link from the single original
coordinate to the unique empty row. The empty-row mass is one when
the test is normalized at zero. -/
theorem up_empty_hasSum (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (y : Chamber R.lattice 0) :
    HasSum (fun x : Chamber R.lattice 1 =>
      mass R hL false w (testFunction t p) 0 x * NormalizedLinks.up R hL x y)
      (p.eval 0) := by
  simpa [PackedPolynomial.scalar, NormalizedLinks.lower] using
    up_normalized_hasSum R hL hA hw t ht p 0 y

#print axioms signed_same_hasSum
#print axioms signed_up_hasSum
#print axioms proposition84_same
#print axioms proposition84_up
#print axioms up_empty_hasSum
end KM.CoherentSpectralMass
