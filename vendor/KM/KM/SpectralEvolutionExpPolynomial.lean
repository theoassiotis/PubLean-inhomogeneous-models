module

public import KM.SpectralEvolutionPolynomial
public import KM.SpectralEvolutionNormalization

/-! For a polynomial multiplier the actual chamber row has finite support
and its mass is p(0) to the row length. Multiplying by the spectral heat
factor sends this finite signed row through the actual stochastic Doob
kernel. This gives the exponential-polynomial case of Lemma 9.1 directly. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.SpectralEvolution
open CoherentSpectralMass HalfLineChambers GibbsPacked
open DetStructures.KM.CountableCauchyBinet (box mem_box)

/-- Entrywise absolute composition lifts through the two determinants.
The intermediate harmonic factors cancel using their actual positivity. -/
theorem evolution_comp_of_entry_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ χ ζ : ℝ → ℝ) (n : ℕ) (a b : Chamber R.lattice (n+1))
    (he : ∀ i j : Fin (n+1), HasSum (fun k =>
      spectralEntry R dual w ψ ((toNatOrdered R hL a).val i) k *
        spectralEntry R dual w χ k ((toNatOrdered R hL b).val j))
      (spectralEntry R dual w ζ ((toNatOrdered R hL a).val i) ((toNatOrdered R hL b).val j))) :
    HasSum (fun y => evolution R hL dual w ψ n a y * evolution R hL dual w χ n y b)
      (evolution R hL dual w ζ n a b) := by
  let A : Matrix (Fin (n+1)) ℕ ℝ := Matrix.of fun i k => spectralEntry R dual w ψ (toNatOrdered R hL a |>.val i) k
  let B : Matrix ℕ (Fin (n+1)) ℝ := Matrix.of fun k j => spectralEntry R dual w χ k (toNatOrdered R hL b |>.val j)
  let C := entryMatrix R dual w ζ (toNatOrdered R hL a).val (toNatOrdered R hL b).val
  have h := (SignedCountableCauchyBinet.determinant_comp A B C he).mul_left
    (harmonic R hL dual n b / harmonic R hL dual n a)
  apply (sourceOrderedEquiv R hL (n+1)).hasSum_iff.mp
  apply h.congr_fun
  intro y
  let z := sourceOrdered R hL y
  change evolution R hL dual w ψ n a z * evolution R hL dual w χ n z b = _
  simp only [evolution, show toNatOrdered R hL z = y from toNatOrdered_sourceOrdered R hL y]
  change (harmonic R hL dual n z / harmonic R hL dual n a) *
      (entryMatrix R dual w ψ (toNatOrdered R hL a).val y.val).det *
      ((harmonic R hL dual n b / harmonic R hL dual n z) *
      (entryMatrix R dual w χ y.val (toNatOrdered R hL b).val).det) =
    (harmonic R hL dual n b / harmonic R hL dual n a) *
      ((entryMatrix R dual w ψ (toNatOrdered R hL a).val y.val).det *
      (entryMatrix R dual w χ y.val (toNatOrdered R hL b).val).det)
  field_simp [(harmonic_pos hR hL dual n z).ne']

theorem spectralEntry_polynomial_left_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (p : Polynomial ℝ) (ψ : ℝ → ℝ) (i j : ℕ)
    (hi : ∀ k ∈ (polynomialBasisCoeff R hR dual p i).support,
      Integrable (fun x => (Q R dual k).eval x * (Q R dual j).eval x * ψ x)
        (spectralMeasure R dual w)) :
    HasSum (fun k => spectralEntry R dual w (fun x => p.eval x) i k * spectralEntry R dual w ψ k j)
      (spectralEntry R dual w (fun x => p.eval x * ψ x) i j) := by
  rw [spectralEntry_mul_eq_sum_repr_left hR dual w p ψ i j hi]
  simp only [spectralEntry_polynomial_eq_repr hR hL hw]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

/-- Explicit finite box containing every target chamber with nonzero
polynomial evolution from a prescribed start. -/
def polynomialRowBox (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (a : Chamber R.lattice (n+1)) (p : Polynomial ℝ) : Finset (Chamber R.lattice (n+1)) :=
  (box (n+1) ((Finset.univ.sup (toNatOrdered R hL a).val)+p.natDegree+1)).map
    (sourceOrderedEquiv R hL (n+1)).toEmbedding

theorem evolution_polynomial_zero_off_box {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (p : Polynomial ℝ) (n : ℕ) (a b : Chamber R.lattice (n+1))
    (hb : b ∉ polynomialRowBox R hL n a p) :
    evolution R hL dual w (fun x => p.eval x) n a b = 0 := by
  classical
  let N := (Finset.univ.sup (toNatOrdered R hL a).val)+p.natDegree+1
  have hnot : toNatOrdered R hL b ∉ box (n+1) N := fun h => by
    apply hb
    exact Finset.mem_map.mpr ⟨toNatOrdered R hL b,h,sourceOrdered_toNatOrdered R hL b⟩
  obtain ⟨j,hj⟩ := not_forall.mp (fun h => hnot ((mem_box _).mpr h))
  have hz : (entryMatrix R dual w (fun x => p.eval x)
      (toNatOrdered R hL a).val (toNatOrdered R hL b).val).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    exact spectralEntry_polynomial_zero_of_lt hR hL hw dual p _ _ (by
      have ha : (toNatOrdered R hL a).val i ≤ Finset.univ.sup (toNatOrdered R hL a).val :=
        Finset.le_sup (Finset.mem_univ i)
      dsimp only [N] at hj
      omega)
  rw [evolution,hz,mul_zero]

/-- The exact mass of the finite signed polynomial row. -/
theorem evolution_polynomial_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (p : Polynomial ℝ) (n : ℕ) (a : Chamber R.lattice (n+1)) :
    HasSum (evolution R hL dual w (fun x => p.eval x) n a) ((p.eval 0)^(n+1)) := by
  apply lemma91_mass R hR hL dual w (fun x => p.eval x) n a p.coeff
  · exact coeff_zero_eq_eval_zero p
  · intro i j
    rw [← polynomialJet_mul]
    change HasSum (fun k => spectralEntry R dual w (fun x => p.eval x)
      ((toNatOrdered R hL a).val i) k * (Q R dual k).coeff j.val)
      ((Q R dual ((toNatOrdered R hL a).val i) * p).coeff j.val)
    rw [mul_comm _ p]
    exact spectralEntry_polynomial_coeff_hasSum hR hL hw dual p _ _

/-- The multiplier p times heat gives a literal finite signed mixture of
stochastic heat rows, with all coefficients furnished by the finite
polynomial chamber evolution. -/
theorem evolution_expPolynomial_finite_mixture {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ)
    (a b : Chamber R.lattice (n+1)) :
    evolution R hL dual w (fun x => Real.exp (-t*x) * p.eval x) n a b =
      ∑ y ∈ polynomialRowBox R hL n a p,
        evolution R hL dual w (fun x => p.eval x) n a y * doobKernel R hL dual n t y b := by
  have hs := evolution_comp_of_entry_hasSum hA.1 hL dual w
    (fun x => p.eval x) (fun x => Real.exp (-t*x)) (fun x => Real.exp (-t*x) * p.eval x) n a b (by
      intro i j
      rw [show (fun x => Real.exp (-t*x) * p.eval x) = (fun x => p.eval x * Real.exp (-t*x)) from
        funext (fun _ => mul_comm _ _)]
      apply spectralEntry_polynomial_left_hasSum hA.1 hL hw
      intro k _
      simpa only [eval_one,mul_one] using
        (integrable_entry_exponential_polynomial hA.1 hw dual t ht 1 k ((toNatOrdered R hL b).val j)))
  simp_rw [evolution_heat_eq_doobKernel hL hA hw dual n t ht] at hs
  apply hs.unique
  apply hasSum_sum_of_ne_finset_zero
  intro y hy
  rw [evolution_polynomial_zero_off_box hA.1 hL hw dual p n a y hy, zero_mul]

/-- Lemma 9.1 on the actual exponential-polynomial class, with summable
signed mass even when the underlying rates are unbounded. -/
theorem evolution_expPolynomial_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ)
    (a : Chamber R.lattice (n+1)) :
    HasSum (evolution R hL dual w (fun x => Real.exp (-t*x) * p.eval x) n a)
      ((p.eval 0)^(n+1)) := by
  have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
  let s := polynomialRowBox R hL n a p
  have hd (y : Chamber R.lattice (n+1)) : HasSum (doobKernel R hL dual n t y) 1 := by
    cases dual
    · exact DoobTransform.natural_original_hasSum R hA.1 hL hN n t ht y
    · exact DoobTransform.natural_lower_hasSum R hA.1 hL hN (n+1) t ht y
  have h := hasSum_sum (s := s) fun y _ => (hd y).mul_left (evolution R hL dual w (fun x => p.eval x) n a y)
  simp only [mul_one] at h
  have hs : HasSum (evolution R hL dual w (fun x => p.eval x) n a)
      (∑ y ∈ s, evolution R hL dual w (fun x => p.eval x) n a y) :=
    hasSum_sum_of_ne_finset_zero (fun y hy => evolution_polynomial_zero_off_box hA.1 hL hw dual p n a y hy)
  rw [hs.unique (evolution_polynomial_hasSum hA.1 hL hw dual p n a)] at h
  apply h.congr_fun
  intro b
  exact evolution_expPolynomial_finite_mixture hL hA hw dual t ht p n a b

theorem packed_expPolynomial_evolution_eq_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ)
    (b : Chamber R.lattice (n+1)) :
    evolution R hL dual w (fun x => Real.exp (-t*x) * p.eval x) n (packedRow R hL (n+1)) b =
      mass R hL dual w (fun x => Real.exp (-t*x) * p.eval x) n b := by
  apply packed_evolution_eq_mass hR hL dual w
  intro l j
  apply (integrable_exponential_polynomial hR hw dual t ht (p * X ^ l.val * Q R dual ((toNatOrdered R hL b).val j))).congr
  apply Filter.Eventually.of_forall
  intro x
  simp only [eval_mul,eval_pow,eval_X]
  ring

#print axioms evolution_polynomial_zero_off_box
#print axioms evolution_polynomial_hasSum
#print axioms evolution_expPolynomial_finite_mixture
#print axioms evolution_expPolynomial_hasSum
#print axioms packed_expPolynomial_evolution_eq_mass
end KM.SpectralEvolution
