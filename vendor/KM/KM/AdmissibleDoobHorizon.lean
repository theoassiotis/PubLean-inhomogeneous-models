module

public import KM.Graphical.AdmissibleKilledKM
public import KM.Graphical.AdmissibleKilledMarkov
public import KM.NaturalHarmonicSemigroups
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The terminal-density change of the actual killed path law for a positive
semigroup eigenfunction (§2.3). The density uses the source scalar
exp(−ct) h(y)/h(x), with zero weight at the cemetery. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace KM.AdmissibleDoobHorizon
open Graphical AdmissibleKilledProcess

abbrev Sample (R : Rates) (n : ℕ) := PathSpace.Space (AdmissibleKilledProcess.State R n)

def Eigenfunction (R : Rates) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) : Prop :=
  (∀ x, 0 < h x) ∧ ∀ (t : ℝ), 0 ≤ t → ∀ x,
    HasSum (fun y => kmDet R dual t x y * h y) (Real.exp (c * t) * h x)

def coeff {R : Rates} {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x y : Chamber R.lattice n) : ℝ :=
  ((Real.exp (-c * t)) / h x) * h y

def kernel (R : Rates) (dual : Bool) {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x y : Chamber R.lattice n) : ℝ :=
  kmDet R dual t x y * coeff h c t x y

theorem coeff_pos {R : Rates} {dual : Bool} {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (t : ℝ) (x y : Chamber R.lattice n) : 0 < coeff h c t x y :=
  mul_pos (div_pos (Real.exp_pos _) (he.1 x)) (he.1 y)

theorem coeff_mul {R : Rates} {dual : Bool} {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (s t : ℝ) (x z y : Chamber R.lattice n) :
    coeff h c s x z * coeff h c t z y = coeff h c (s+t) x y := by
  unfold coeff
  rw [mul_add, Real.exp_add]
  field_simp [(he.1 x).ne', (he.1 z).ne']

theorem kernel_hasSum {R : Rates} {dual : Bool} {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) :
    HasSum (kernel R dual h c t x) 1 := by
  have hs := (he.2 t ht x).mul_left (Real.exp (-c * t) / h x)
  have hv : (Real.exp (-c * t) / h x) * (Real.exp (c * t) * h x) = 1 := by
    rw [show -c * t = -(c*t) by ring, Real.exp_neg]
    field_simp [(he.1 x).ne', (Real.exp_pos (c*t)).ne']
  rw [hv] at hs
  convert hs using 1
  funext y
  unfold kernel coeff
  ring

theorem canonicalDual_eigenfunction (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) :
    Eigenfunction R true (NormalizedLinks.lower R hL n) 0 := by
  refine ⟨NormalizedLinks.lower_pos hR hL n, ?_⟩
  intro t ht x
  have hs := (DoobTransform.natural_lower_hasSum R hR hL hN n t ht x).mul_right
    (NormalizedLinks.lower R hL n x)
  simpa only [DoobTransform.lower, DoobTransform.scale,
    div_mul_cancel₀ _ (NormalizedLinks.lower_pos hR hL n x).ne',
    zero_mul, Real.exp_zero, one_mul] using hs

def stateDensity {R : Rates} {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x : Chamber R.lattice n) : AdmissibleKilledProcess.State R n → ℝ≥0∞
  | none => 0
  | some z => ENNReal.ofReal (coeff h c t x (liveChamber z))

def density {R : Rates} {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x : Chamber R.lattice n) (f : Sample R n) : ℝ≥0∞ :=
  stateDensity h c t x (PathSpace.eval t f)

theorem density_measurable {R : Rates} {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x : Chamber R.lattice n) : Measurable (density h c t x) :=
  (measurable_of_countable (stateDensity h c t x)).comp (PathSpace.measurable_eval t)

/-- Actual tilted law on killed paths. Only the horizon inspected by the
terminal density is used in the source transform. -/
def law (R : Rates) (dual : Bool) {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x : Chamber R.lattice n) : Measure (Sample R n) :=
  (cadlagLaw R dual x).withDensity (density h c t x)

def atLive {R : Rates} {n : ℕ} (t : ℝ) (y : Chamber R.lattice n) : Set (Sample R n) :=
  {f | PathSpace.eval t f = some (chamberLive y)}

theorem measurableSet_atLive {R : Rates} {n : ℕ} (t : ℝ) (y : Chamber R.lattice n) :
    MeasurableSet (atLive t y) :=
  measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const

@[simp] theorem density_atLive {R : Rates} {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x y : Chamber R.lattice n) (f : Sample R n) (hf : f ∈ atLive t y) :
    density h c t x f = ENNReal.ofReal (coeff h c t x y) := by
  change PathSpace.eval t f = some (chamberLive y) at hf
  simp [density, hf, stateDensity]

theorem density_eq_tsum {R : Rates} {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (c t : ℝ) (x : Chamber R.lattice n) (f : Sample R n) :
    density h c t x f = ∑' y : Chamber R.lattice n,
      (atLive t y).indicator (fun _ => ENNReal.ofReal (coeff h c t x y)) f := by
  classical
  cases he : PathSpace.eval t f with
  | none => simp [density, he, stateDensity, atLive]
  | some z =>
    rw [tsum_eq_single (liveChamber z)]
    · have hz : f ∈ atLive t (liveChamber z) := by simp [atLive, he]
      rw [indicator_of_mem hz, density_atLive h c t x (liveChamber z) f hz]
    · intro y hy
      apply indicator_of_notMem
      intro hf
      have hh : chamberLive (R := R) y = z := Option.some.inj (hf.symm.trans he)
      exact hy (by rw [← hh, liveChamber_chamberLive])

theorem law_apply_eq_tsum (R : Rates) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c t : ℝ) (x : Chamber R.lattice n)
    (D : Set (Sample R n)) (hD : MeasurableSet D) :
    law R dual h c t x D = ∑' y : Chamber R.lattice n,
      ENNReal.ofReal (coeff h c t x y) * cadlagLaw R dual x (D ∩ atLive t y) := by
  rw [law, withDensity_apply _ hD]
  simp_rw [density_eq_tsum]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro y
    rw [lintegral_indicator (measurableSet_atLive t y), Measure.restrict_restrict
      (measurableSet_atLive t y), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, inter_comm, mul_comm]
  · intro y
    exact (measurable_const.indicator (measurableSet_atLive t y)).aemeasurable

/-- Exact weighting of every measurable event in one live terminal fibre. -/
theorem law_inter_atLive (R : Rates) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c t : ℝ) (x y : Chamber R.lattice n)
    (D : Set (Sample R n)) (hD : MeasurableSet D) :
    law R dual h c t x (D ∩ atLive t y) =
      ENNReal.ofReal (coeff h c t x y) * cadlagLaw R dual x (D ∩ atLive t y) := by
  have hS := hD.inter (measurableSet_atLive t y)
  rw [law, withDensity_apply _ hS,
    setLIntegral_congr_fun hS (fun f hf => density_atLive h c t x y f hf.2),
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]

def HorizonLive {R : Rates} {n : ℕ} (t : ℝ) (f : Sample R n) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ t → PathSpace.eval u f ≠ none

theorem measurableSet_horizonLive (R : Rates) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSet {f : Sample R n | HorizonLive t f} :=
  RationalSafety.measurableSet_safety (fun z : AdmissibleKilledProcess.State R n => z ≠ none)
    (measurableSet_singleton none).compl t ht

theorem base_ae_terminal_live (R : Rates) (dual : Bool) {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) :
    ∀ᵐ f ∂cadlagLaw R dual x, PathSpace.eval t f ≠ none → HorizonLive t f := by
  have hm : MeasurableSet {f : Sample R n |
      PathSpace.eval t f ≠ none → HorizonLive t f} := by
    convert (measurableSet_eq_fun (PathSpace.measurable_eval t)
      (measurable_const (a := (none : AdmissibleKilledProcess.State R n)))).union
      (measurableSet_horizonLive R n t ht) using 1
    ext f
    simp only [mem_ofPred_eq, mem_union]
    tauto
  rw [cadlagLaw, PathSpace.processLaw,
    ae_map_iff (PathSpace.measurable_pathMap _ _ (process_measurable R)).aemeasurable hm]
  apply ae_of_all
  intro f hf u _ hut hu
  exact hf (process_absorbing f hut hu)

theorem ae_horizonLive (R : Rates) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) :
    ∀ᵐ f ∂law R dual h c t x, HorizonLive t f := by
  rw [law, ae_withDensity_iff (density_measurable h c t x)]
  filter_upwards [base_ae_terminal_live R dual t ht x] with f hf hd
  apply hf
  intro hn
  apply hd
  simp [density, hn, stateDensity]

theorem kernel_nonneg (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    0 ≤ kernel R dual h c t x y := by
  apply mul_nonneg _ (coeff_pos he t x y).le
  cases hL : R.lattice with
  | halfLine => exact (UnboundedKarlinMcGregor.killedKMIdentity hA.1 hL dual n t ht x y).1
  | bilateral => exact
      (BilateralKilledKarlinMcGregor.killedKMIdentity hA.1 hL
        (by simpa only [hL] using hA.2) dual n t ht x y).1

theorem terminal_endpoint (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    law R dual h c t x (atLive t y) = ENNReal.ofReal (kernel R dual h c t x y) := by
  have hterm := law_inter_atLive R dual h c t x y univ MeasurableSet.univ
  simp only [univ_inter] at hterm
  rw [hterm]
  change ENNReal.ofReal (coeff h c t x y) *
    cadlagLaw R dual x {f | PathSpace.eval t f = some (chamberLive y)} = _
  rw [AdmissibleKilledKM.cadlagLaw_liveEndpoint_eq_kmDet R hA dual x y t ht,
    ← ENNReal.ofReal_mul (coeff_pos he t x y).le]
  simp only [kernel, mul_comm]

theorem law_probability (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) :
    IsProbabilityMeasure (law R dual h c t x) := by
  constructor
  rw [law_apply_eq_tsum R dual h c t x univ MeasurableSet.univ]
  simp only [univ_inter]
  calc
    _ = ∑' y, ENNReal.ofReal (kernel R dual h c t x y) := by
      apply tsum_congr
      intro y
      rw [← terminal_endpoint R hA dual he t ht x y]
      simpa only [univ_inter] using (law_inter_atLive R dual h c t x y univ MeasurableSet.univ).symm
    _ = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (kernel_nonneg R hA dual he t ht x)
        (kernel_hasSum he t ht x).summable,
        (kernel_hasSum he t ht x).tsum_eq, ENNReal.ofReal_one]

theorem base_ae_initial (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x : Chamber R.lattice n) :
    ∀ᵐ f ∂cadlagLaw R dual x, PathSpace.eval 0 f = some (chamberLive x) := by
  rw [AdmissibleKilledMarkov.cadlagLaw_eq_map]
  apply (ae_map_iff (AdmissibleKilledMarkov.killedMap_measurable R dual x).aemeasurable
    (measurableSet_atLive 0 x)).mpr
  filter_upwards [AdmissibleIndependentPaths.ae_joint_agreement R hA dual
    (UnboundedKilledPaths.chamberIntegers x)] with ω hω
  change process R 0 (AdmissibleIndependentPaths.cadlagPathMap R dual
    (UnboundedKilledPaths.chamberIntegers x) ω) = some (chamberLive x)
  rw [process_eq_some_iff, max_self]
  have h0 : PathSpace.eval 0 (AdmissibleIndependentPaths.cadlagPathMap R dual
    (UnboundedKilledPaths.chamberIntegers x) ω) = UnboundedKilledPaths.chamberIntegers x := by
    rw [hω]
    exact funext (AdmissibleIndependentPaths.process_zero R dual _ ω)
  refine ⟨h0, fun u hu hut => ?_⟩
  have h : u = 0 := le_antisymm (by simpa using hut) hu
  rw [h, h0]
  exact AdmissibleKilledLocalization.chamber_valid x

theorem ae_initial (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c t : ℝ) (x : Chamber R.lattice n) :
    ∀ᵐ f ∂law R dual h c t x, PathSpace.eval 0 f = some (chamberLive x) := by
  rw [law, ae_withDensity_iff (density_measurable h c t x)]
  exact (base_ae_initial R hA dual x).mono (fun _ hf _ => hf)

#print axioms terminal_endpoint
#print axioms law_probability
#print axioms ae_horizonLive

end KM.AdmissibleDoobHorizon
