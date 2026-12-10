module

public import KM.SpectralEvolutionPolynomial
public import KM.PolynomialEigenfunction
public import KM.SpectralLinearFactorTridiagonal

/-! The one-factor positivity argument of §9.2 in arXiv:1709.10444v2
on the nonnegative-parameter domain used in §10. The actual weighted
spectral entries yield the generator's tridiagonal linear factor, with
the dual killing rate at the wall retained in its diagonal. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial

namespace KM.SpectralLinearFactor
open CoherentSpectralMass PolynomialEigenfunction SpectralLinearFactorTridiagonal

/-- The live linear-factor matrix keeps the full exit rate in its
diagonal, including the down rate at zero for the killed dual. -/
def factorMatrix (R : Rates) (dual : Bool) (a : ℝ) : Matrix ℕ ℕ ℝ :=
  let S := activeRates R dual
  tridiagonal (fun i => a * S.death i)
    (fun i => 1 - a * (S.birth i + S.death i)) (fun i => a * S.birth i)

theorem active_birth_pos {R : Rates} (hR : PositiveRates R) (dual : Bool) (i : ℕ) :
    0 < (activeRates R dual).birth i := by
  cases dual
  · exact hR.birth_nat_pos i
  · exact hR.death_nat_succ_pos i

theorem active_death_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (i : ℕ) :
    0 ≤ (activeRates R dual).death i := by
  cases dual
  · cases i with
    | zero => simp [activeRates, hR.2.2 hL]
    | succ i => exact (hR.death_nat_succ_pos i).le
  · exact (hR.birth_nat_pos i).le

private theorem polynomial_factor {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (a : ℝ) (i : ℕ) :
    (1 - C a * X) * Q R dual i =
      C (1-a*((activeRates R dual).birth i + (activeRates R dual).death i)) * Q R dual i +
      C (a * (activeRates R dual).birth i) * Q R dual (i+1) +
      C (a * (activeRates R dual).death i) * lowerPolynomial R dual i := by
  simp only [map_sub, map_one, map_mul, map_add]
  linear_combination -C a * oneParticle_polynomial hR hL dual i

/-- Each entry of (86)/(87) for the linear polynomial is exactly its
birth–death generator coefficient on the live half-line. -/
theorem spectralEntry_eq_factorMatrix {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (a : ℝ) (i j : ℕ) :
    SpectralEvolution.spectralEntry R dual w (fun x => 1-a*x) i j =
      factorMatrix R dual a i j := by
  let B := PolynomialBasis.basis R hR dual
  have hb (k : ℕ) : B.repr (Q R dual k) j = if k = j then 1 else 0 := by
    rw [show Q R dual k = B k from (PolynomialBasis.basis_apply R hR dual k).symm,
      Module.Basis.repr_self_apply]
  have he : SpectralEvolution.spectralEntry R dual w (fun x => 1-a*x) i j =
      B.repr ((1-C a*X) * Q R dual i) j := by
    have heval : (fun x : ℝ => (1-C a*X).eval x) = fun x => 1-a*x := by
      funext x
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [← heval, SpectralEvolution.spectralEntry_polynomial_eq_repr hR hL hw]
    rfl
  rw [he, polynomial_factor hR hL]
  simp only [← smul_eq_C_mul, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, hb]
  unfold factorMatrix tridiagonal
  cases i with
  | zero =>
    simp only [lowerPolynomial, map_zero, Finsupp.zero_apply, mul_zero,
      add_zero, Nat.succ_ne_zero, ite_false]
    split_ifs <;> ring
  | succ i =>
    simp only [lowerPolynomial, hb]
    have hiff : j+1 = i+1 ↔ i=j := by omega
    simp only [hiff]
    split_ifs <;> ring

theorem factorMatrix_isTotallyNonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {a : ℝ} (ha : 0 ≤ a)
    (hdom : ∀ i : ℕ, 2*a*((activeRates R dual).birth i + (activeRates R dual).death i) ≤ 1) :
    (factorMatrix R dual a).IsTotallyNonneg := by
  rcases ha.eq_or_lt with rfl | ha
  · have hone : factorMatrix R dual 0 = (1 : Matrix ℕ ℕ ℝ) := by
      ext i j
      simp [factorMatrix, tridiagonal, Matrix.one_apply]
    rw [hone]
    exact Matrix.IsTotallyNonneg.one
  · apply isTotallyNonneg
    · intro i
      exact mul_nonneg ha.le (active_death_nonneg hR hL dual i)
    · intro i
      exact mul_pos ha (active_birth_pos hR dual i)
    · intro i
      linarith only [hdom i]

/-- The one-factor evolution operators in §9.2 are positive under the
sitewise sharp diagonal-dominance bound used by the source proof. -/
theorem evolution_nonneg {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (dual : Bool)
    {a : ℝ} (ha : 0 ≤ a)
    (hdom : ∀ i : ℕ, 2*a*((activeRates R dual).birth i + (activeRates R dual).death i) ≤ 1)
    (n : ℕ) (x y : Chamber R.lattice (n+1)) :
    0 ≤ SpectralEvolution.evolution R hL dual w (fun z => 1-a*z) n x y := by
  open HalfLineChambers in
  have he : SpectralEvolution.entryMatrix R dual w (fun z => 1-a*z)
      (toNatOrdered R hL x).val (toNatOrdered R hL y).val =
      (factorMatrix R dual a).submatrix (toNatOrdered R hL x).val (toNatOrdered R hL y).val := by
    ext i j
    exact spectralEntry_eq_factorMatrix hR hL hw dual a _ _
  rw [SpectralEvolution.evolution, he]
  exact mul_nonneg (div_nonneg (SpectralEvolution.harmonic_pos hR hL dual n y).le
    (SpectralEvolution.harmonic_pos hR hL dual n x).le)
    (factorMatrix_isTotallyNonneg hR hL dual ha hdom
      (HalfLineChambers.toNatOrdered R hL x).property
      (HalfLineChambers.toNatOrdered R hL y).property)

/-- Lemmas 9.8 and 9.10 with a finite upper bound on the active exit rates.
Taking the bound to be their supremum gives the source threshold. -/
theorem evolution_nonneg_of_rate_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K)
    (hrate : ∀ i : ℕ, (activeRates R dual).birth i + (activeRates R dual).death i ≤ K)
    (hbound : a ≤ 1/(2*K)) (n : ℕ) (x y : Chamber R.lattice (n+1)) :
    0 ≤ SpectralEvolution.evolution R hL dual w (fun z => 1-a*z) n x y := by
  apply evolution_nonneg hR hL hw dual ha _ n x y
  intro i
  calc
    _ ≤ (2*a)*K := mul_le_mul_of_nonneg_left (hrate i) (by positivity)
    _ = a*(2*K) := by ring
    _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < (2 : ℝ)*K)).mp hbound

/-- The paper's (C) for the original row and (hat C) for the dual. -/
def exitSupremum (R : Rates) (dual : Bool) : ℝ :=
  sSup (Set.range fun i : ℕ => (activeRates R dual).birth i + (activeRates R dual).death i)

/-- The exact supremum threshold in Lemmas 9.8 and 9.10. -/
theorem evolution_nonneg_of_exitSupremum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) {a : ℝ} (ha : 0 ≤ a)
    (hbounded : BddAbove (Set.range fun i : ℕ =>
      (activeRates R dual).birth i + (activeRates R dual).death i))
    (hbound : a ≤ 1/(2*exitSupremum R dual)) (n : ℕ)
    (x y : Chamber R.lattice (n+1)) :
    0 ≤ SpectralEvolution.evolution R hL dual w (fun z => 1-a*z) n x y := by
  have hle (i : ℕ) : (activeRates R dual).birth i + (activeRates R dual).death i ≤
      exitSupremum R dual := le_csSup hbounded ⟨i,rfl⟩
  have hpos : 0 < exitSupremum R dual :=
    (add_pos_of_pos_of_nonneg (active_birth_pos hR dual 0)
      (active_death_nonneg hR hL dual 0)).trans_le (hle 0)
  exact evolution_nonneg_of_rate_bound hR hL hw dual ha hpos hle hbound n x y

open HalfLineChambers GibbsPacked in
/-- The packed row formula (88) for a single linear factor is unconditional
on compactness. Its moments are integrable polynomial products. -/
theorem packed_evolution_eq_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (a : ℝ) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    SpectralEvolution.evolution R hL dual w (fun z => 1-a*z) n (packedRow R hL (n+1)) y =
      mass R hL dual w (fun z => 1-a*z) n y := by
  apply SpectralEvolution.packed_evolution_eq_mass hR hL dual w _ n y
  intro l j
  let q := Q R dual ((toNatOrdered R hL y).val j)
  have hp := integrable_exponential_polynomial hR hw dual 0 le_rfl
    ((1-C a*X) * X^l.val * q)
  simpa only [q, neg_zero, zero_mul, Real.exp_zero, one_mul, eval_mul, eval_pow, eval_X,
    eval_sub, eval_one, eval_C] using hp

/-- One-factor coherent masses are nonnegative by the packed specialization
of their actual spectral evolution kernel. -/
theorem coherentMass_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) {a : ℝ} (ha : 0 ≤ a)
    (hdom : ∀ i : ℕ, 2*a*((activeRates R dual).birth i + (activeRates R dual).death i) ≤ 1)
    (n : ℕ) (y : Chamber R.lattice (n+1)) :
    0 ≤ mass R hL dual w (fun z => 1-a*z) n y := by
  rw [← packed_evolution_eq_mass hR hL hw]
  exact evolution_nonneg hR hL hw dual ha hdom n _ y

                                                                       
                                                          
theorem corollary911 {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) {a b : ℝ}
    (ha : 0 ≤ a) (haC : a ≤ 1/(2*exitSupremum R false))
    (hb : 0 ≤ b) (hbC : b ≤ 1/(2*exitSupremum R true)) :
    (∀ (n : ℕ) (y : Chamber R.lattice (n+1)), 0 ≤ mass R hL false w (fun z => 1-a*z) n y) ∧
    (∀ (n : ℕ) (y : Chamber R.lattice (n+1)), 0 ≤ mass R hL true w (fun z => 1-b*z) n y) := by
  obtain ⟨K, _, hK, hKd⟩ := exists_common_rate_bound_of_isCompact_support hR hL hw hc
  constructor
  · intro n y
    rw [← packed_evolution_eq_mass hR hL hw]
    apply evolution_nonneg_of_exitSupremum hR hL hw false ha _ haC n _ y
    refine ⟨K, ?_⟩
    intro z hz
    obtain ⟨i, hi⟩ := hz
    rw [← hi]
    exact hK i
  · intro n y
    rw [← packed_evolution_eq_mass hR hL hw]
    apply evolution_nonneg_of_exitSupremum hR hL hw true hb _ hbC n _ y
    refine ⟨K, ?_⟩
    intro z hz
    obtain ⟨i, hi⟩ := hz
    rw [← hi]
    exact hKd i

end KM.SpectralLinearFactor
