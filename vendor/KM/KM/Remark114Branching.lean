module

public import KM.Remark114Injectivity
public import KM.FullPolynomialBranching
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! The two actual normalized links in the original-to-original
branching rule of Remark 11.1. No Fourier positivity is required
for the intermediate even rows. -/

@[expose] public section

noncomputable section

open Finset Set
open scoped ENNReal BigOperators

namespace KM.Remark114

open HalfLineChambers CoherentSpectralMass FactorizationExtremality PrefixProbability
open TorusCharacteristic PolynomialBranching
open DetStructures.KM.CountableCauchyBinet (Ordered)

private theorem expectation_bind {A B : Type*} (p : PMF A) (k : A → PMF B)
    (f : B → ℝ) (hf : ∀ y, ‖f y‖ ≤ 1) :
    (∑' a, (p a).toReal * ∑' b, (k a b).toReal * f b) =
      ∑' b, (p.bind k b).toReal * f b := by
  let g (ab : B × A) := (p ab.2).toReal * (k ab.2 ab.1).toReal * f ab.1
  have hprob := DetStructures.countingProbability_joint
    (DetStructures.pmf_toReal_countingProbability p)
    (fun a => DetStructures.pmf_toReal_countingProbability (k a))
  have hsum : Summable g := Summable.of_norm_bounded hprob.2.1 fun x => by
    simp only [g, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf x.1) (by positivity) |>.trans_eq (mul_one _)
  calc
    _ = ∑' a, ∑' b, g (b,a) := by
      apply tsum_congr
      intro a
      rw [← tsum_mul_left]
      apply tsum_congr
      intro b
      exact (mul_assoc _ _ _).symm
    _ = ∑' b, ∑' a, g (b,a) := Summable.tsum_comm (f := fun b a => g (b,a)) hsum
    _ = _ := by
      apply tsum_congr
      intro b
      change (∑' a, ((p a).toReal * (k a b).toReal) * f b) = _
      rw [tsum_mul_right]
      congr 1
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
      · simp only [ENNReal.toReal_mul]
      · intro a
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem map_equiv_apply {A B : Type*} (p : PMF A) (e : A ≃ B) (b : B) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    exact ite_eq_right (fun he => ha
      (by simpa only [Equiv.symm_apply_apply] using congrArg e.symm he.symm))

def upOrderedPMF {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Ordered (n+2)) : PMF (Ordered (n+1)) :=
  (NormalizedLinks.upPMF hR hL (sourceOrdered R hL x)).map (sourceOrderedEquiv R hL (n+1)).symm

def sameOrderedPMF {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (y : Ordered (n+1)) : PMF (Ordered (n+1)) :=
  (NormalizedLinks.samePMF hR hL (sourceOrdered R hL y)).map (sourceOrderedEquiv R hL (n+1)).symm

private theorem upOrdered_toReal {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Ordered (n+2)) (y : Ordered (n+1)) :
    (upOrderedPMF hR hL x y).toReal = NormalizedLinks.up R hL
      (sourceOrdered R hL x) (sourceOrdered R hL y) := by
  rw [upOrderedPMF, map_equiv_apply, Equiv.symm_symm, NormalizedLinks.upPMF_apply,
    ENNReal.toReal_ofReal (NormalizedLinks.up_nonneg hR hL _ _)]
  rfl

private theorem sameOrdered_toReal {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (y κ : Ordered (n+1)) :
    (sameOrderedPMF hR hL y κ).toReal = NormalizedLinks.same R hL
      (sourceOrdered R hL y) (sourceOrdered R hL κ) := by
  rw [sameOrderedPMF, map_equiv_apply, Equiv.symm_symm, NormalizedLinks.samePMF_apply,
    ENNReal.toReal_ofReal (NormalizedLinks.same_nonneg hR hL _ _)]
  rfl

/-- The link in Remark 11.1 is the up link followed by the same-size link. -/
def collapsedLink {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Ordered (n+2)) : PMF (Ordered (n+1)) :=
  (upOrderedPMF hR hL x).bind (sameOrderedPMF hR hL)

private theorem basis_up {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (ν : Ordered (n+2)) (u : Fin (n+1) → ℝ) :
    generatingWeight R hL false (n+1) ν (Fin.cons 0 u) =
      ∑' y : Ordered (n+1), (upOrderedPMF hR hL ν y).toReal *
        generatingWeight R hL true n y u := by
  let H := RecursiveHarmonic.original R hL (n+1) (sourceOrdered R hL ν)
  have hsum :
      (∑' y : Ordered (n+1), linkUp R (sourceOrdered R hL ν) (sourceOrdered R hL y) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R true y.val)) =
        MvPolynomial.eval (Fin.cons 0 u) (MultivariatePolynomial.normalizedQExtension R false ν.val) := by
    simp_rw [linkUp_sourceOrdered_piFinset, ite_mul, zero_mul]
    change (∑' y : LinkIntertwining.NatOrdered (n+1), if y.val ∈ upRows ν.val then
      (∏ i, dualWeight R (y.val i : ℤ)) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R true y.val) else 0) = _
    rw [tsum_ordered_eq_sum (upRows ν.val) (fun y hy => upRows_strictMono ν.prop hy)
      (fun y => (∏ i, dualWeight R (y i : ℤ)) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R true y))]
    exact (FullPolynomialBranching.original_branching_evaluation hR hL ν.val ν.prop u).symm
  calc
    _ = (∑' y : Ordered (n+1), (linkUp R (sourceOrdered R hL ν) (sourceOrdered R hL y) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R true y.val)) / H) := by
      rw [tsum_div_const, hsum]
      rfl
    _ = _ := by
      apply tsum_congr
      intro y
      rw [upOrdered_toReal]
      have hh := ((RecursiveHarmonic.positive hR hL n).2 (sourceOrdered R hL y)).ne'
      simp only [NormalizedLinks.up, NormalizedLinks.lower, generatingWeight, harmonic, ite_true]
      unfold H
      field_simp

private theorem basis_same {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (ν : Ordered (n+1)) (u : Fin (n+1) → ℝ) :
    generatingWeight R hL true n ν u =
      ∑' y : Ordered (n+1), (sameOrderedPMF hR hL ν y).toReal *
        generatingWeight R hL false n y u := by
  let H := RecursiveHarmonic.dual R hL n (sourceOrdered R hL ν)
  have hsum :
      (∑' y : Ordered (n+1), linkSame R (sourceOrdered R hL ν) (sourceOrdered R hL y) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R false y.val)) =
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R true ν.val) := by
    simp_rw [linkSame_sourceOrdered_piFinset, ite_mul, zero_mul]
    change (∑' y : LinkIntertwining.NatOrdered (n+1), if y.val ∈ sameRows ν.val then
      (∏ i, weight R (y.val i : ℤ)) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R false y.val) else 0) = _
    rw [tsum_ordered_eq_sum (sameRows ν.val) (fun y hy => sameRows_strictMono hy)
      (fun y => (∏ i, weight R (y i : ℤ)) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R false y))]
    exact (FullPolynomialBranching.dual_branching_evaluation hR hL ν.val ν.prop u).symm
  calc
    _ = (∑' y : Ordered (n+1), (linkSame R (sourceOrdered R hL ν) (sourceOrdered R hL y) *
        MvPolynomial.eval u (MultivariatePolynomial.normalizedQExtension R false y.val)) / H) := by
      rw [tsum_div_const, hsum]
      rfl
    _ = _ := by
      apply tsum_congr
      intro y
      rw [sameOrdered_toReal]
      have hh := ((RecursiveHarmonic.positive hR hL n).1 (sourceOrdered R hL y)).ne'
      simp only [NormalizedLinks.same, generatingWeight, harmonic, Bool.false_eq_true, ite_false]
      unfold H
      field_simp

private theorem generatingWeight_snoc {R : Rates} (hL : R.lattice = .halfLine)
    {n : ℕ} (ν : Ordered (n+2)) (u : Fin (n+1) → ℝ) :
    generatingWeight R hL false (n+1) ν (Fin.snoc u 0) =
      generatingWeight R hL false (n+1) ν (Fin.cons 0 u) := by
  let p := MultivariatePolynomial.normalizedQExtension R false ν.val
  have hp : MvPolynomial.IsSymmetric p :=
    (MvPolynomial.IsSymmetric.C _).mul (MultivariatePolynomial.QExtension_isSymmetric R false ν.val)
  have h := congrArg (fun q => MvPolynomial.eval (Fin.cons 0 u) q) (hp (finRotate (n+2)))
  rw [MvPolynomial.eval_rename] at h
  change MvPolynomial.eval (fun i => Fin.cons (α := fun _ => ℝ) 0 u (finRotate (n+2) i)) p = _ at h
  rw [← Fin.snoc_eq_cons_rotate] at h
  exact congrArg (fun x : ℝ => x / harmonic R hL false (n+1) (sourceOrdered R hL ν)) h

theorem padded_tuple (Iplus : ℝ) (n : ℕ) (z : Prefix Circle n) :
    (fun i => spectralCoordinate Iplus (pad (nextIndex n) z (rankIndex (n+1) i))) =
      Fin.snoc (fun i => spectralCoordinate Iplus (z (rankIndex n i))) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, pad_apply_of_not_mem, spectralCoordinate_one]
    rintro ⟨j, hj⟩
    have e : j.val = n+1 := congrArg Subtype.val hj
    have hle := mem_Iic.mp j.prop
    omega
  · rw [Fin.snoc_castSucc]
    change spectralCoordinate Iplus (pad (nextIndex n) z (nextIndex n (rankIndex n j))) = _
    rw [pad_apply]

/-- The actual normalized original-row basis branches through the two
alternating links when the last torus coordinate is set to one. -/
theorem basis_branching {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {Iplus : ℝ} (hI : 0 < Iplus) (hP : LaurentPositive R hL Iplus)
    (n : ℕ) (ν : Ordered (n+2)) (z : Prefix Circle n) :
    basisValue R hL Iplus (n+1) ν (pad (nextIndex n) z) =
      mixture (positiveBasis R hL Iplus hP) n (collapsedLink hR hL ν) z := by
  rw [torusMixture_eq_realMixture]
  unfold basisValue
  rw [padded_tuple, generatingWeight_snoc, basis_up hR hL]
  congr 1
  simp_rw [basis_same hR hL]
  unfold realMixture collapsedLink
  exact expectation_bind (upOrderedPMF hR hL ν) (sameOrderedPMF hR hL) _
    (fun y => norm_generatingWeight_le_one R hL hI hP n y _ fun i =>
      spectralCoordinate_mem hI.le (z (rankIndex n i)))

/-- Descend an arbitrary probability mixture through the source link. -/
theorem mixture_branching {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {Iplus : ℝ} (hI : 0 < Iplus) (hP : LaurentPositive R hL Iplus)
    (n : ℕ) (p : PMF (Ordered (n+2))) (z : Prefix Circle n) :
    mixture (positiveBasis R hL Iplus hP) (n+1) p (pad (nextIndex n) z) =
      mixture (positiveBasis R hL Iplus hP) n (p.bind (collapsedLink hR hL)) z := by
  let u (i : Fin (n+1)) := spectralCoordinate Iplus (z (rankIndex n i))
  unfold mixture
  simp only [positiveBasis]
  simp_rw [basis_branching hR hL hI hP n, torusMixture_eq_realMixture]
  change (∑' ν, (p ν).toReal • (realMixture R hL n (collapsedLink hR hL ν) u : ℂ)) =
    ∑' ν, (p.bind (collapsedLink hR hL) ν).toReal • (generatingWeight R hL false n ν u : ℂ)
  simp only [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_tsum]
  apply congrArg Complex.ofReal
  exact expectation_bind p (collapsedLink hR hL) (fun ν => generatingWeight R hL false n ν u)
    (fun ν => norm_generatingWeight_le_one R hL hI hP n ν u
      (fun i => spectralCoordinate_mem hI.le (z (rankIndex n i))))

end KM.Remark114
