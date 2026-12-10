module

public import KM.Remark114GeneratingProduct
public import KM.Remark114Branching
public import KM.CoherentFactorLaw
public import DetStructures.Multilevel.InitialPrefix.Tower

/-! Extremality of the actual original-row coherent mass family in
Remark 11.4. Probability of the coefficients is a source premise.
The normalization of the spectral masses is proved from the checked
exponential-polynomial total-mass theorem. -/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Finset Set
open scoped ENNReal BigOperators

namespace KM.Remark114

open CoherentSpectralMass HalfLineChambers FactorizationExtremality PrefixProbability
open SpectralEvolution TorusCharacteristic
open DetStructures.KM.CountableCauchyBinet (Ordered)
open DetStructures.Multilevel.InitialPrefix (countingPMF)

abbrev CoefficientFamily := (n : ℕ) → Ordered (n+1) → ℝ
abbrev ProbabilityFamily := (n : ℕ) → PMF (Ordered (n+1))

/-- Coherence for the original rows and the composed link of Remark 11.1. -/
def Coherent {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (p : ProbabilityFamily) : Prop :=
  ∀ n, (p (n+1)).bind (collapsedLink hR hL) = p n

def coefficientFamily (p : ProbabilityFamily) : CoefficientFamily :=
  fun n ν => (p n ν).toReal

/-- The convex set of coherent probability masses on the original rows. -/
def coherentMassClass {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) :
    Set CoefficientFamily :=
  coefficientFamily '' {p | Coherent hR hL p}

def transformFamily {R : Rates} (hL : R.lattice = .halfLine)
    {Iplus : ℝ} (hP : LaurentPositive R hL Iplus) (p : ProbabilityFamily) : Family :=
  fun n => mixture (positiveBasis R hL Iplus hP) n (p n)

theorem transformFamily_mem {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {Iplus : ℝ} (hI : 0 < Iplus)
    (hP : LaurentPositive R hL Iplus) {p : ProbabilityFamily} (hp : Coherent hR hL p) :
    transformFamily hL hP p ∈ coherentFamily (positiveBasis R hL Iplus hP) := by
  refine ⟨fun n => ⟨p n, rfl⟩, fun n z => ?_⟩
  unfold transformFamily
  rw [mixture_branching hR hL hI hP, hp n]

private theorem transformFamily_affine {R : Rates} (hL : R.lattice = .halfLine)
    {Iplus : ℝ} (hI : 0 < Iplus) (hP : LaurentPositive R hL Iplus)
    (p q r : ProbabilityFamily) (a b : ℝ)
    (h : a • coefficientFamily p + b • coefficientFamily q = coefficientFamily r) :
    a • transformFamily hL hP p + b • transformFamily hL hP q = transformFamily hL hP r := by
  funext n z
  simp only [Pi.add_apply, Pi.smul_apply, transformFamily, torusMixture_eq_realMixture,
    Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  let x (i : Fin (n+1)) := spectralCoordinate Iplus (z (rankIndex n i))
  let f (ν : Ordered (n+1)) := generatingWeight R hL false n ν x
  have hsum (s : ProbabilityFamily) : Summable (fun ν => (s n ν).toReal * f ν) :=
    Summable.of_norm_bounded (DetStructures.pmf_toReal_countingProbability (s n)).2.1
      (fun ν => by
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (norm_generatingWeight_le_one R hL hI hP n ν x fun i => spectralCoordinate_mem hI.le _))
  change a * (∑' ν, (p n ν).toReal * f ν) + b * (∑' ν, (q n ν).toReal * f ν) =
    ∑' ν, (r n ν).toReal * f ν
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((hsum p).mul_left a).tsum_add ((hsum q).mul_left b)]
  apply tsum_congr
  intro ν
  have hcoef : a * (p n ν).toReal + b * (q n ν).toReal = (r n ν).toReal :=
    congrFun (congrFun h n) ν
  rw [← hcoef]
  ring

theorem coherentMass_extreme_of_transform {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {Iplus : ℝ} (hI : 0 < Iplus) (hS : w.support ⊆ Icc 0 Iplus)
    (hP : LaurentPositive R hL Iplus) {r : ProbabilityFamily} (hr : Coherent hR hL r)
    (hE : transformFamily hL hP r ∈ (coherentFamily (positiveBasis R hL Iplus hP)).extremePoints ℝ) :
    coefficientFamily r ∈ (coherentMassClass hR hL).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨⟨r, hr, rfl⟩, ?_⟩
  intro F hF G hG hs
  obtain ⟨p, hp, rfl⟩ := hF
  obtain ⟨q, hq, rfl⟩ := hG
  obtain ⟨a,b,ha,hb,hab,he⟩ := hs
  have hseg : transformFamily hL hP r ∈ openSegment ℝ
      (transformFamily hL hP p) (transformFamily hL hP q) :=
    ⟨a,b,ha,hb,hab,transformFamily_affine hL hI hP p q r a b he⟩
  have hm := (mem_extremePoints_iff_left.mp hE).2 _
    (transformFamily_mem hR hL hI hP hp) _ (transformFamily_mem hR hL hI hP hq) hseg
  congr 1
  funext n
  exact mixture_injective R hR hL hw hI hS hP n (congrFun hm n)

theorem spectralMass_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (h₀ : p.eval 0 = 1) (n : ℕ) :
    HasSum (mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n) 1 := by
  have h := SpectralEvolution.evolution_expPolynomial_hasSum hL hA hw false t ht p n
    (GibbsPacked.packedRow R hL (n+1))
  rw [funext (SpectralEvolution.packed_expPolynomial_evolution_eq_mass hA.1 hL hw false t ht p n),
    h₀, one_pow] at h
  exact h

/-- The actual normalized spectral masses, when the original-row masses
are nonnegative. -/
def spectralMassFamily {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (h₀ : p.eval 0 = 1)
    (hn : ∀ n y, 0 ≤ mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n y) :
    ProbabilityFamily :=
  fun n => countingPMF
    (fun ν => mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n (sourceOrdered R hL ν))
    (by
      have hs := (sourceOrderedEquiv R hL (n+1)).hasSum_iff.mpr (spectralMass_hasSum hL hA hw t ht p h₀ n)
      exact ⟨fun ν => hn n _, hs.summable, hs.tsum_eq⟩)

theorem spectralMassFamily_apply {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (h₀ : p.eval 0 = 1)
    (hn : ∀ n y, 0 ≤ mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n y)
    (n : ℕ) (ν : Ordered (n+1)) :
    (spectralMassFamily hL hA hw t ht p h₀ hn n ν).toReal =
      mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n (sourceOrdered R hL ν) :=
  ENNReal.toReal_ofReal (hn n _)

private theorem productFamily_rankIndex {Iplus : ℝ} (ψ : ℝ → ℝ) (n : ℕ)
    (z : Prefix Circle n) :
    productFamily Iplus ψ n z =
      ((∏ i : Fin (n+1), ψ (spectralCoordinate Iplus (z (rankIndex n i)))) : ℝ) := by
  unfold productFamily
  rw [Complex.ofReal_prod]
  exact (Equiv.prod_comp (rankIndex n)
    (fun i => (ψ (spectralCoordinate Iplus (z i)) : ℂ))).symm

private theorem productFamily_pad {Iplus : ℝ} (ψ : ℝ → ℝ) (hψ : ψ 0 = 1)
    (n : ℕ) (z : Prefix Circle n) :
    productFamily Iplus ψ (n+1) (pad (nextIndex n) z) = productFamily Iplus ψ n z := by
  rw [productFamily_rankIndex, productFamily_rankIndex]
  apply congrArg Complex.ofReal
  let u : Fin (n+1) → ℝ := fun j => spectralCoordinate Iplus (z (rankIndex n j))
  let a : Fin (n+2) → ℝ := fun i =>
    spectralCoordinate Iplus (pad (nextIndex n) z (rankIndex (n+1) i))
  have h : a = Fin.snoc (α := fun _ => ℝ) u 0 := padded_tuple Iplus n z
  change (∏ i, ψ (a i)) = ∏ i, ψ (u i)
  rw [h, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hψ, mul_one]

/-- Remark 11.4 for the displayed coherent spectral masses. The polynomial
is arbitrary subject to the normalization and probability premisses.
Laurent positivity is asserted only for the normalized original basis. -/
theorem remark114 {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {Iplus : ℝ} (hI : 0 < Iplus) (hS : w.support ⊆ Icc 0 Iplus)
    (hP : LaurentPositive R hL Iplus) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (h₀ : p.eval 0 = 1)
    (hn : ∀ n y, 0 ≤ mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n y) :
    (fun n ν => mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n
      (sourceOrdered R hL ν)) ∈ (coherentMassClass hA.1 hL).extremePoints ℝ := by
  let r := spectralMassFamily hL hA hw t ht p h₀ hn
  let ψ (x : ℝ) := Real.exp (-t*x)*p.eval x
  have hψ : ψ 0 = 1 := by simp [ψ, h₀]
  have hprod : transformFamily hL hP r = productFamily Iplus ψ := by
    funext n z
    rw [transformFamily, torusMixture_eq_realMixture, productFamily_rankIndex]
    apply congrArg Complex.ofReal
    exact generatingProduct hL hA hw hI hS hP t ht p n (r n)
      (spectralMassFamily_apply hL hA hw t ht p h₀ hn n) _
      (fun i => spectralCoordinate_mem hI.le (z (rankIndex n i)))
  have hr : Coherent hA.1 hL r := by
    intro n
    apply mixture_injective R hA.1 hL hw hI hS hP n
    funext z
    rw [← mixture_branching hA.1 hL hI hP]
    change transformFamily hL hP r (n+1) (pad (nextIndex n) z) =
      transformFamily hL hP r n z
    rw [hprod, productFamily_pad ψ hψ]
  have hG := transformFamily_mem hA.1 hL hI hP hr
  rw [hprod] at hG
  have he := productFamily_extreme R hL Iplus hP ψ hG
  rw [← hprod] at he
  have he' := coherentMass_extreme_of_transform hA.1 hL hw hI hS hP hr he
  have hcoef : coefficientFamily r = fun n ν =>
      mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n (sourceOrdered R hL ν) := by
    funext n ν
    exact spectralMassFamily_apply hL hA hw t ht p h₀ hn n ν
  rwa [hcoef] at he'

/-- The paper's coherent factor laws satisfy the probability premiss of
Remark 11.4 for both the pure heat and the finite-factor multipliers. -/
theorem remark114_factor {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {Iplus : ℝ} (hI : 0 < Iplus) (hS : w.support ⊆ Icc 0 Iplus)
    (hP : LaurentPositive R hL Iplus) (P : CoherentFactorLaw.Parameters R) :
    (fun n ν => mass R hL false w (CoherentFactorLaw.multiplier P) n
      (sourceOrdered R hL ν)) ∈ (coherentMassClass hA.1 hL).extremePoints ℝ :=
  remark114 hL hA hw hI hS hP P.time P.time_nonneg
    (CoherentFactorLaw.factorPolynomial P.factors)
    (CoherentFactorLaw.eval_zero_factorPolynomial P.factors)
    (fun n => (CoherentFactorLaw.mass_countingProbability hL hA hw P false n).1)

end KM.Remark114
