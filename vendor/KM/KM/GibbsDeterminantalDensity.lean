module

public import KM.CanonicalGibbsLaw

/-! Telescoping of the actual alternating Gibbs densities. Raw links retain
their source rate weights and directions. The constructed finite-state PMFs
have the resulting monomial-moment determinant density. No dynamic-law or
correlation assertion is assumed here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal
namespace KM.GibbsDeterminantalDensity
open GibbsTower

def originalRawWeight (R : Rates) : (n : ℕ) → OriginalTower R n → ℝ
  | 0, _ => 1
  | n + 1, p => linkUp R p.2 p.1.2 *
      (linkSame R p.1.2 (originalTop R n p.1.1) * originalRawWeight R n p.1.1)

def dualRawWeight (R : Rates) (n : ℕ) (p : DualTower R n) : ℝ :=
  linkSame R p.2 (originalTop R n p.1) * originalRawWeight R n p.1

theorem originalRawWeight_nonneg {R : Rates} (hR : PositiveRates R)
    (n : ℕ) (p : OriginalTower R n) : 0 ≤ originalRawWeight R n p := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    exact mul_nonneg (UpIntertwining.linkUp_nonneg R hR _ _)
      (mul_nonneg (LinkIntertwining.linkSame_nonneg R hR _ _) (ih _))

theorem dualRawWeight_nonneg {R : Rates} (hR : PositiveRates R)
    (n : ℕ) (p : DualTower R n) : 0 ≤ dualRawWeight R n p :=
  mul_nonneg (LinkIntertwining.linkSame_nonneg R hR _ _) (originalRawWeight_nonneg hR n p.1)

theorem originalWeight_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (p : OriginalTower R n) :
    GibbsTower.originalWeight R hL n p = ENNReal.ofReal
      (originalRawWeight R n p / RecursiveHarmonic.original R hL n (originalTop R n p)) := by
  induction n with
  | zero => simp [GibbsTower.originalWeight, originalRawWeight, originalTop]
  | succ n ih =>
    rw [GibbsTower.originalWeight, ih]
    rw [← ENNReal.ofReal_mul (NormalizedLinks.same_nonneg hR hL _ _),
      ← ENNReal.ofReal_mul (NormalizedLinks.up_nonneg hR hL _ _)]
    congr 1
    simp only [NormalizedLinks.up, NormalizedLinks.same, NormalizedLinks.lower,
      originalRawWeight, originalTop]
    field_simp [((RecursiveHarmonic.positive hR hL n).1 _).ne',
      ((RecursiveHarmonic.positive hR hL n).2 _).ne',
      ((RecursiveHarmonic.positive hR hL (n + 1)).1 _).ne']

theorem dualWeight_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (p : DualTower R n) :
    GibbsTower.dualWeight R hL n p = ENNReal.ofReal
      (dualRawWeight R n p / RecursiveHarmonic.dual R hL n (dualTop R n p)) := by
  rw [GibbsTower.dualWeight, originalWeight_eq hR hL,
    ← ENNReal.ofReal_mul (NormalizedLinks.same_nonneg hR hL _ _)]
  congr 1
  simp only [NormalizedLinks.same, dualRawWeight, dualTop]
  field_simp [((RecursiveHarmonic.positive hR hL n).1 _).ne',
    ((RecursiveHarmonic.positive hR hL n).2 _).ne']

theorem canonical_original_density (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : OriginalTower E.rates n) :
    CanonicalGibbsLaw.original E n t ht (GibbsState.originalState E.rates E.halfLine n p) =
      ENNReal.ofReal (originalRawWeight E.rates n p *
        (PackedSpectralLaw.momentMatrix E false (BoundedSpectralMeasure.measure E) t
          (HalfLineChambers.toNatOrdered E.rates E.halfLine (originalTop E.rates n p)).val).det /
        PackedPolynomial.scalar E.rates (n + 1)) := by
  rw [CanonicalGibbsLaw.original_apply, originalWeight_eq E.positive E.halfLine]
  have hp := (PackedSpectralLaw.spectralRow_countingProbability E false
    (BoundedSpectralMeasure.specification E) (BoundedSpectralMeasure.isCompact_support E)
    n t ht).1 (originalTop E.rates n p)
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  simp only [PackedSpectralLaw.spectralRow, PackedSpectralLaw.harmonic, Bool.false_eq_true, ite_false]
  field_simp [((RecursiveHarmonic.positive E.positive E.halfLine n).1 _).ne',
    PackedSpectralLaw.scalar_ne_zero E (n + 1)]

theorem canonical_dual_density (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (p : DualTower E.rates n) :
    CanonicalGibbsLaw.dual E n t ht (GibbsState.dualState E.rates E.halfLine n p) =
      ENNReal.ofReal (dualRawWeight E.rates n p *
        (PackedSpectralLaw.momentMatrix E true (BoundedSpectralMeasure.dualMeasure E) t
          (HalfLineChambers.toNatOrdered E.rates E.halfLine (dualTop E.rates n p)).val).det /
        PackedPolynomial.scalar E.rates (n + 1)) := by
  rw [CanonicalGibbsLaw.dual_apply, dualWeight_eq E.positive E.halfLine]
  have hp := (PackedSpectralLaw.spectralRow_countingProbability E true
    (BoundedSpectralMeasure.dual_specification E)
    (BoundedSpectralMeasure.isCompact_support_dualMeasure E) n t ht).1 (dualTop E.rates n p)
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  simp only [PackedSpectralLaw.spectralRow, PackedSpectralLaw.harmonic, ite_true]
  field_simp [((RecursiveHarmonic.positive E.positive E.halfLine n).2 _).ne',
    PackedSpectralLaw.scalar_ne_zero E (n + 1)]

end KM.GibbsDeterminantalDensity
