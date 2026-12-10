module

public import KM.SpectralLinearFactor
public import KM.SpectralEvolutionComposition
public import KM.NaturalCoherentIntertwining
public import KM.GibbsCoherence

/-! The probability rows for the finite products of linear factors in (91).
The sitewise dominance bound includes equality and is required in each
active parity. The actual coherent masses form the top-row PMFs. The
normalized interlacing links give their adjacent coherence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators ENNReal
namespace KM.CoherentFactorLaw
open CoherentSpectralMass (mass proposition84_same proposition84_up)
open ConcreteSpectralTails (testFunction)
open SpectralEvolution (evolution)

/-- The original total rate, or the dual total rate including wall killing. -/
def exitRate (R : Rates) (dual : Bool) (i : ℕ) : ℝ :=
  (activeRates R dual).birth i + (activeRates R dual).death i

/-- The weak linear-factor range, expressed separately at each live site. -/
structure Parameters (R : Rates) where
  time : ℝ
  time_nonneg : 0 ≤ time
  factors : List ℝ
  factor_nonneg : ∀ a ∈ factors, 0 ≤ a
  factor_dominates : ∀ a ∈ factors, ∀ dual : Bool, ∀ i : ℕ, 2*a*exitRate R dual i ≤ 1

def linearPolynomial (a : ℝ) : Polynomial ℝ := 1 - C a * X

def factorPolynomial (factors : List ℝ) : Polynomial ℝ :=
  (factors.map linearPolynomial).prod

theorem eval_linearPolynomial (a x : ℝ) : (linearPolynomial a).eval x = 1-a*x := by
  simp [linearPolynomial]

theorem eval_factorPolynomial (factors : List ℝ) (x : ℝ) :
    (factorPolynomial factors).eval x = (factors.map fun a => 1-a*x).prod := by
  induction factors with
  | nil => simp [factorPolynomial]
  | cons a factors ih =>
    change ((linearPolynomial a) * factorPolynomial factors).eval x = _
    simp [eval_linearPolynomial, ih]

@[simp] theorem eval_zero_factorPolynomial (factors : List ℝ) :
    (factorPolynomial factors).eval 0 = 1 := by
  induction factors with
  | nil => simp [factorPolynomial]
  | cons a factors ih =>
    change ((linearPolynomial a) * factorPolynomial factors).eval 0 = _
    simp [eval_linearPolynomial, ih]

/-- The literal polynomial product times the heat multiplier. -/
def multiplier {R : Rates} (P : Parameters R) : ℝ → ℝ :=
  testFunction P.time (factorPolynomial P.factors)

theorem multiplier_apply {R : Rates} (P : Parameters R) (x : ℝ) :
    multiplier P x = Real.exp (-P.time*x) * (P.factors.map fun a => 1-a*x).prod := by
  rw [multiplier, testFunction, eval_factorPolynomial]

@[simp] theorem multiplier_zero {R : Rates} (P : Parameters R) : multiplier P 0 = 1 := by
  simp [multiplier, testFunction]

private theorem evolution_factorPolynomial_nonneg {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (factors : List ℝ)
    (hnonneg : ∀ a ∈ factors, 0 ≤ a)
    (hbound : ∀ a ∈ factors, ∀ i : ℕ, 2*a*exitRate R dual i ≤ 1)
    (x y : Chamber R.lattice (n+1)) :
    0 ≤ evolution R hL dual w (testFunction t (factorPolynomial factors)) n x y := by
  induction factors generalizing x y with
  | nil =>
    have he : testFunction t (factorPolynomial []) = fun z => Real.exp (-t*z) := by
      funext z
      simp [testFunction, factorPolynomial]
    rw [he, SpectralEvolution.evolution_heat_eq_doobKernel hL hA hw dual n t ht]
    have hn : NaturalHalfLine R := by simpa only [hL] using hA.2
    cases dual
    · exact (DoobTransform.natural_original_countingProbability R hA.1 hL hn n t ht x).1 y
    · exact (DoobTransform.natural_lower_countingProbability R hA.1 hL hn (n+1) t ht x).1 y
  | cons a factors ih =>
    have htail (b) (hb : b ∈ factors) : 0 ≤ b := hnonneg b (List.mem_cons_of_mem a hb)
    have htailBounds (b) (hb : b ∈ factors) (i : ℕ) : 2*b*exitRate R dual i ≤ 1 :=
      hbound b (List.mem_cons_of_mem a hb) i
    have hl (z : Chamber R.lattice (n+1)) :
        0 ≤ evolution R hL dual w (testFunction t (factorPolynomial factors)) n x z :=
      ih htail htailBounds x z
    have hr (z : Chamber R.lattice (n+1)) :
        0 ≤ evolution R hL dual w (fun u => 1-a*u) n z y :=
      SpectralLinearFactor.evolution_nonneg hA.1 hL hw dual
        (hnonneg a List.mem_cons_self) (hbound a List.mem_cons_self) n z y
    have he : (fun u : ℝ => Real.exp (-t*u) * (factorPolynomial factors).eval u *
        (Real.exp (-0*u) * (linearPolynomial a).eval u)) =
        testFunction t (factorPolynomial (a::factors)) := by
      funext u
      change Real.exp (-t*u) * (factorPolynomial factors).eval u *
        (Real.exp (-0*u) * (linearPolynomial a).eval u) =
        Real.exp (-t*u) * ((linearPolynomial a) * factorPolynomial factors).eval u
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, eval_mul]
      ring
    have hs := SpectralEvolution.expPolynomial_evolution_comp_hasSum hL hA hw dual t 0 ht
      le_rfl (factorPolynomial factors) (linearPolynomial a) n x y
    have hzero : (fun u : ℝ => Real.exp (-(0 : ℝ)*u) * (linearPolynomial a).eval u) =
        fun u => 1-a*u := by
      funext u
      simp [eval_linearPolynomial]
    rw [he, hzero] at hs
    have hs' : HasSum (fun z : Chamber R.lattice (n+1) =>
        evolution R hL dual w (testFunction t (factorPolynomial factors)) n x z *
        evolution R hL dual w (fun u => 1-a*u) n z y)
        (evolution R hL dual w (testFunction t (factorPolynomial (a::factors))) n x y) := hs
    exact hs'.tsum_eq ▸ tsum_nonneg (fun z => mul_nonneg (hl z) (hr z))

/-- Weak-range product-factor positivity of the actual evolution matrices. -/
theorem evolution_nonneg {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (P : Parameters R) (dual : Bool) (n : ℕ) (x y : Chamber R.lattice (n+1)) :
    0 ≤ evolution R hL dual w (multiplier P) n x y :=
  evolution_factorPolynomial_nonneg hL hA hw dual P.time P.time_nonneg n P.factors
    P.factor_nonneg (fun a ha => P.factor_dominates a ha dual) x y

/-- Both parity masses are the normalized, nonnegative packed evolution rows. -/
theorem mass_countingProbability {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (P : Parameters R) (dual : Bool) (n : ℕ) :
    DetStructures.CountingProbability (mass R hL dual w (multiplier P) n) := by
  have hpack (y : Chamber R.lattice (n+1)) :
      evolution R hL dual w (multiplier P) n (GibbsPacked.packedRow R hL (n+1)) y =
        mass R hL dual w (multiplier P) n y :=
    SpectralEvolution.packed_expPolynomial_evolution_eq_mass hA.1 hL hw dual P.time
      P.time_nonneg (factorPolynomial P.factors) n y
  have hs := SpectralEvolution.evolution_expPolynomial_hasSum hL hA hw dual P.time
    P.time_nonneg (factorPolynomial P.factors) n (GibbsPacked.packedRow R hL (n+1))
  have hm : HasSum (mass R hL dual w (multiplier P) n) 1 := by
    change HasSum (evolution R hL dual w (multiplier P) n (GibbsPacked.packedRow R hL (n+1)))
      ((factorPolynomial P.factors).eval 0 ^ (n+1)) at hs
    rw [← funext hpack]
    simpa only [eval_zero_factorPolynomial, one_pow] using hs
  exact ⟨fun y => (hpack y) ▸ evolution_nonneg hL hA hw P dual n _ y, hm.summable, hm.tsum_eq⟩

variable {R : Rates} (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
  {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (P : Parameters R)

/-- The actual top marginal at either row parity, as a PMF. -/
def top (dual : Bool) (n : ℕ) : PMF (Chamber R.lattice (n+1)) :=
  ⟨fun y => ENNReal.ofReal (mass R hL dual w (multiplier P) n y), by
    let h := mass_countingProbability hL hA hw P dual n
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg h.1 h.2.1, h.2.2, ENNReal.ofReal_one]⟩

theorem top_apply (dual : Bool) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    top hL hA hw P dual n y = ENNReal.ofReal (mass R hL dual w (multiplier P) n y) := rfl

/-- The fixed-level top masses alternate consistently through the same-size link. -/
theorem top_bind_same (n : ℕ) :
    (top hL hA hw P true n).bind (NormalizedLinks.samePMF hA.1 hL) =
      top hL hA hw P false n := by
  apply PMF.ext
  intro y
  have hs := proposition84_same R hL hA hw P.time P.time_nonneg (factorPolynomial P.factors) n y
  change HasSum (fun x => mass R hL true w (multiplier P) n x * NormalizedLinks.same R hL x y)
    (mass R hL false w (multiplier P) n y) at hs
  have hm := (mass_countingProbability hL hA hw P true n).1
  simp only [PMF.bind_apply, top_apply, NormalizedLinks.samePMF_apply]
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg (hm x) (NormalizedLinks.same_nonneg hA.1 hL x y)) hs.summable]
  exact tsum_congr fun x => (ENNReal.ofReal_mul (hm x)).symm

/-- The original top row at the next size projects to the dual top row. -/
theorem top_bind_up (n : ℕ) :
    (top hL hA hw P false (n+1)).bind (NormalizedLinks.upPMF hA.1 hL) =
      top hL hA hw P true n := by
  apply PMF.ext
  intro y
  have hψ : testFunction P.time (factorPolynomial P.factors) 0 = 1 :=
    multiplier_zero P
  have hs := proposition84_up R hL hA hw P.time P.time_nonneg (factorPolynomial P.factors) hψ n y
  change HasSum (fun x => mass R hL false w (multiplier P) (n+1) x * NormalizedLinks.up R hL x y)
    (mass R hL true w (multiplier P) n y) at hs
  have hm := (mass_countingProbability hL hA hw P false (n+1)).1
  simp only [PMF.bind_apply, top_apply, NormalizedLinks.upPMF_apply]
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg (hm x) (NormalizedLinks.up_nonneg hA.1 hL x y)) hs.summable]
  exact tsum_congr fun x => (ENNReal.ofReal_mul (hm x)).symm

/-- The actual Gibbs square law with an original top row. -/
def original (n : ℕ) : PMF (State (2*n+1)) :=
  GibbsState.originalStateLaw hA.1 hL n (top hL hA hw P false n)

/-- The actual Gibbs square law with a dual top row. -/
def dual (n : ℕ) : PMF (State (2*n+2)) :=
  GibbsState.dualStateLaw hA.1 hL n (top hL hA hw P true n)

theorem original_apply (n : ℕ) (x : GibbsTower.OriginalTower R n) :
    original hL hA hw P n (GibbsState.originalState R hL n x) =
      ENNReal.ofReal (mass R hL false w (multiplier P) n (GibbsTower.originalTop R n x)) *
        GibbsTower.originalWeight R hL n x :=
  GibbsState.originalStateLaw_apply hA.1 hL n (top hL hA hw P false n) x

theorem dual_apply (n : ℕ) (x : GibbsTower.DualTower R n) :
    dual hL hA hw P n (GibbsState.dualState R hL n x) =
      ENNReal.ofReal (mass R hL true w (multiplier P) n (GibbsTower.dualTop R n x)) *
        GibbsTower.dualWeight R hL n x :=
  GibbsState.dualStateLaw_apply hA.1 hL n (top hL hA hw P true n) x

theorem dual_map_dropTop (n : ℕ) :
    (dual hL hA hw P n).map GibbsState.dropTop = original hL hA hw P n := by
  rw [dual, GibbsCoherence.dualStateLaw_map_dropTop, top_bind_same, original]

theorem original_map_dropTop (n : ℕ) :
    (original hL hA hw P (n+1)).map GibbsState.dropTop = dual hL hA hw P n := by
  rw [original, GibbsCoherence.originalStateLaw_map_dropTop, top_bind_up, dual]

#print axioms evolution_nonneg
#print axioms mass_countingProbability
#print axioms top_bind_same
#print axioms top_bind_up
#print axioms original_apply
#print axioms dual_apply
#print axioms dual_map_dropTop
#print axioms original_map_dropTop
end KM.CoherentFactorLaw
