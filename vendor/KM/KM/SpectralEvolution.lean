module

public import KM.NaturalCoherentHeatMass

/-! The spectral evolution kernels (86) and (87) on their two active
chambers. The target coordinate supplies the weight, the parity selects its
actual measure, and the chamber determinant carries the canonical h-ratio. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.SpectralEvolution
open CoherentSpectralMass HalfLineChambers GibbsPacked

/-- The weighted one-particle entry of (86) or (87). -/
def spectralEntry (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    (i j : ℕ) : ℝ :=
  weight (activeRates R dual) j *
    ∫ x, (Q R dual i).eval x * (Q R dual j).eval x * ψ x
      ∂spectralMeasure R dual w

/-- The determinant matrix before restricting the coordinates to chambers. -/
def entryMatrix (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    {k : ℕ} (a b : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => spectralEntry R dual w ψ (a i) (b j)

/-- The harmonic-ratio evolution (86) and (87) at actual row length n+1. -/
def evolution (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool)
    (w : Measure ℝ) (ψ : ℝ → ℝ) (n : ℕ) (a b : Chamber R.lattice (n+1)) : ℝ :=
  (harmonic R hL dual n b / harmonic R hL dual n a) *
    (entryMatrix R dual w ψ (toNatOrdered R hL a).val (toNatOrdered R hL b).val).det

theorem harmonic_pos {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (n : ℕ) (a : Chamber R.lattice (n+1)) : 0 < harmonic R hL dual n a := by
  cases dual
  · exact (RecursiveHarmonic.positive hR hL n).1 a
  · exact (RecursiveHarmonic.positive hR hL n).2 a

private theorem packed_entryMatrix (R : Rates) (hR : PositiveRates R)
    (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ) {k : ℕ} (b : Fin k → ℕ)
    (hi : ∀ l j : Fin k, Integrable (fun x => ψ x * x ^ l.val * (Q R dual (b j)).eval x)
      (spectralMeasure R dual w)) :
    entryMatrix R dual w ψ Fin.val b =
      PackedSpectralLaw.coefficientMatrix R dual k * momentMatrix R dual w ψ b := by
  ext i j
  simp only [entryMatrix, Matrix.of_apply, spectralEntry]
  have hd : (Q R dual i.val).natDegree < k := by
    rw [natDegree_eq_of_degree_eq_some (PolynomialBasis.Q_degree R hR dual i.val)]
    exact i.isLt
  have hq (x : ℝ) : (Q R dual i.val).eval x =
      ∑ l : Fin k, (Q R dual i.val).coeff l.val * x ^ l.val := by
    rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]
  have he (x : ℝ) : (Q R dual i.val).eval x * (Q R dual (b j)).eval x * ψ x =
      ∑ l : Fin k, (Q R dual i.val).coeff l.val *
        (ψ x * x ^ l.val * (Q R dual (b j)).eval x) := by
    rw [hq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun l _ => (hi l j).const_mul _)]
  simp only [integral_const_mul, Matrix.mul_apply, PackedSpectralLaw.coefficientMatrix,
    momentMatrix, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Formula (88) by finite change of basis. It only needs the monomial
moments in the literal coherent determinant at the given target. -/
theorem packed_evolution_eq_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    (n : ℕ) (b : Chamber R.lattice (n+1))
    (hi : ∀ l j : Fin (n+1), Integrable (fun x => ψ x * x ^ l.val *
      (Q R dual ((toNatOrdered R hL b).val j)).eval x) (spectralMeasure R dual w)) :
    evolution R hL dual w ψ n (packedRow R hL (n+1)) b = mass R hL dual w ψ n b := by
  let y := (toNatOrdered R hL b).val
  have hpack : (toNatOrdered R hL (packedRow R hL (n+1))).val = Fin.val :=
    congrArg Subtype.val (toNatOrdered_sourceOrdered R hL ⟨Fin.val, fun _ _ h => h⟩)
  have hc : PackedPolynomial.packedConstant R dual (n+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      (PolynomialBasis.leadingCoeff_isUnit R hR dual i.val).ne_zero
  have hs : PackedPolynomial.scalar R (n+1) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (by simpa using (hR.birth_nat_pos 0).ne'))
  rw [mass_eq_momentMatrix, evolution, hpack, packed_entryMatrix R hR dual w ψ y hi,
    Matrix.det_mul, PackedSpectralLaw.coefficientMatrix_det R hR dual, harmonic_packed R hR]
  field_simp [hc,hs]
  rfl

theorem integrable_entry_exponential_polynomial {R : Rates} (hR : PositiveRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i j : ℕ) :
    Integrable (fun x => (Q R dual i).eval x * (Q R dual j).eval x *
      (Real.exp (-t*x) * p.eval x)) (spectralMeasure R dual w) := by
  apply (integrable_exponential_polynomial hR hw dual t ht (Q R dual i * Q R dual j * p)).congr
  apply Filter.Eventually.of_forall
  intro x
  simp only [eval_mul]
  ring

theorem spectralEntry_heat_eq_transition {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (i j : ℕ) :
    spectralEntry R dual w (fun x => Real.exp (-t*x)) i j =
      transition R dual t (natSite R hL i) (natSite R hL j) := by
  rw [NaturalSpectralApproximation.transition_eq_integral hL hA hw dual t ht, spectralEntry]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

/-- For the heat multiplier, (86) and (87) are the actual canonical Doob
kernels from every initial chamber. -/
theorem evolution_heat_eq_doobKernel {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (a b : Chamber R.lattice (n+1)) :
    evolution R hL dual w (fun x => Real.exp (-t*x)) n a b = doobKernel R hL dual n t a b := by
  have ha (i : Fin (n+1)) : natSite R hL ((toNatOrdered R hL a).val i) = a.val i :=
    congrArg (fun z : Chamber R.lattice (n+1) => z.val i) (sourceOrdered_toNatOrdered R hL a)
  have hb (i : Fin (n+1)) : natSite R hL ((toNatOrdered R hL b).val i) = b.val i :=
    congrArg (fun z : Chamber R.lattice (n+1) => z.val i) (sourceOrdered_toNatOrdered R hL b)
  have hmatrix : entryMatrix R dual w (fun x => Real.exp (-t*x))
      (toNatOrdered R hL a).val (toNatOrdered R hL b).val =
      Matrix.of (fun i j : Fin (n+1) => transition R dual t (a.val i) (b.val j)) := by
    ext i j
    simp only [entryMatrix, Matrix.of_apply, spectralEntry_heat_eq_transition hL hA hw dual t ht, ha, hb]
  rw [evolution, doobKernel_apply, hmatrix]
  have hd : (Matrix.of (fun i j : Fin (n+1) => transition R dual t (a.val i) (b.val j))).det =
      kmDet R dual t a b := rfl
  rw [hd]
  ring

#print axioms packed_evolution_eq_mass
#print axioms evolution_heat_eq_doobKernel
end KM.SpectralEvolution
