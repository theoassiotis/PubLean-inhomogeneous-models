module

public import KM.CoherentGeneratingFunction
public import KM.SpectralEvolution

                                                                 
                                                                  
                                                                      
                                                                 
                            
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.SpectralEvolution
open CoherentSpectralMass HalfLineChambers

/-- The first k Taylor coefficients of each polynomial, at zero. -/
def polynomialJet {k : ℕ} (f : Fin k → Polynomial ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (f i).coeff j.val

/-- Only input indices at most the output index enter the convolution. -/
theorem polynomialJet_mul_apply {k : ℕ} (f : Fin k → Polynomial ℝ) (a : ℕ → ℝ) (i j : Fin k) :
    (polynomialJet f * jetMultiplier k a) i j =
      ∑ u ∈ Finset.range (j.val+1), (f i).coeff u * a (j.val-u) := by
  symm
  change (∑ u ∈ Finset.range (j.val+1), (f i).coeff u * a (j.val-u)) =
    ∑ u : Fin k, (f i).coeff u.val * (if u ≤ j then a (j.val-u.val) else 0)
  calc
    _ = ∑ u ∈ Finset.range (j.val+1),
        (if u ≤ j.val then (f i).coeff u * a (j.val-u) else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [ite_eq_left (by simpa using (Finset.mem_range.mp hu))]
    _ = ∑ u ∈ Finset.range k,
        (if u ≤ j.val then (f i).coeff u * a (j.val-u) else 0) := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt j.isLt))
      intro u _ hu
      rw [ite_eq_right (by simpa using hu)]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u ≤ j <;> simp [h, show u.val ≤ j.val ↔ u ≤ j from Iff.rfl]

/-- The finite convolution law for multiplication by a polynomial. -/
theorem polynomialJet_mul {k : ℕ} (f : Fin k → Polynomial ℝ) (p : Polynomial ℝ) :
    polynomialJet (fun i => f i * p) = polynomialJet f * jetMultiplier k p.coeff := by
  ext i j
  rw [polynomialJet_mul_apply]
  change ((f i) * p).coeff j.val = _
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The corrected row-mass formula for the evolution operator (86) or
(87). Each genuine one-dimensional pairing matches the corresponding
Taylor coefficient of the input polynomial multiplied by the multiplier. -/
theorem lemma91_mass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (n : ℕ) (x : Chamber R.lattice (n+1))
    (a : ℕ → ℝ) (ha : a 0 = ψ 0)
    (hentry : ∀ i j, HasSum (fun u =>
      spectralEntry R dual w ψ ((toNatOrdered R hL x).val i) u *
        (Q R dual u).coeff j.val)
      ((polynomialJet (fun i => Q R dual ((toNatOrdered R hL x).val i)) *
        jetMultiplier (n+1) a) i j)) :
    HasSum (evolution R hL dual w ψ n x) ((ψ 0)^(n+1)) := by
  let f (i : Fin (n+1)) := Q R dual ((toNatOrdered R hL x).val i)
  let A : Matrix (Fin (n+1)) ℕ ℝ :=
    Matrix.of fun i u => spectralEntry R dual w ψ ((toNatOrdered R hL x).val i) u
  let B : Matrix ℕ (Fin (n+1)) ℝ := Matrix.of fun u j => (Q R dual u).coeff j.val
  let c := PackedPolynomial.scalar R (n+1) / harmonic R hL dual n x
  have h := (SignedCountableCauchyBinet.determinant_comp A B
    (polynomialJet f * jetMultiplier (n+1) a) hentry).mul_left c
  have hs : harmonic R hL dual n x = PackedPolynomial.scalar R (n+1) * (polynomialJet f).det :=
    harmonic_eq_coefficientDet R hR hL dual n x
  have hc : c * (polynomialJet f).det = 1 := by
    dsimp only [c]
    rw [div_mul_eq_mul_div₀, ← hs, div_self (harmonic_pos hR hL dual n x).ne']
  rw [Matrix.det_mul, ← mul_assoc, hc, one_mul, jetMultiplier_det, ha] at h
  apply (sourceOrderedEquiv R hL (n+1)).hasSum_iff.mp
  apply h.congr_fun
  intro ν
  change evolution R hL dual w ψ n x (sourceOrdered R hL ν) = _
  rw [evolution, harmonic_eq_coefficientDet R hR, toNatOrdered_sourceOrdered]
  change (PackedPolynomial.scalar R (n+1) *
      (Matrix.of fun i j : Fin (n+1) => (Q R dual (ν.val i)).coeff j.val).det /
      harmonic R hL dual n x) *
      (entryMatrix R dual w ψ (toNatOrdered R hL x).val ν.val).det =
    c * ((entryMatrix R dual w ψ (toNatOrdered R hL x).val ν.val).det *
      (Matrix.of fun i j : Fin (n+1) => (Q R dual (ν.val i)).coeff j.val).det)
  dsimp only [c]
  simp only [div_eq_mul_inv]
  ring

#print axioms polynomialJet_mul
#print axioms lemma91_mass
end KM.SpectralEvolution
