module

public import InhomogeneousModels.ConditionedDiscreteDeterminant
public import InhomogeneousModels.ConditionedDiscreteDeterminantScalar
public import InhomogeneousModels.EdgeIntervalAdapters

/-! Explicit contour adapters for the discrete Section 8 determinant. Both
actual scalar time powers are identified locally on a half-plane containing
the contour, with no spread bound. A concrete valid contour exists for every
Rates environment, and the generic analytic input remains available. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators ENNReal
namespace InhomogeneousModels.ConditionedDiscrete

/-- Integer times in the corresponding source model. -/
def Kind.time : (kind : Kind) → ℕ → kind.levelKind.Time
  | .bernoulli,t => t
  | .geometric,t => t

theorem baseTimeMass_eq_levelBaseMass (a : Rates) (kind : Kind) (t x y : ℕ) :
    baseTimeMass a kind t x y=levelBaseMass kind.levelKind a (kind.time t) x y := by
  cases kind <;> rfl

theorem scalarPower_eq_levelTiltMass (a : Rates) (kind : Kind) {γ : ℝ}
    (hγ : kind.levelKind.admissible γ) (t x y : ℕ) :
    kernelPower (scalar a kind γ hγ) t x y=levelTiltMass kind.levelKind a γ hγ (kind.time t) x y := by
  cases kind <;> rfl

/-- Exact scalar analytic input; it concerns actual unshifted one-body
powers, without assuming a row determinant or a probability law. -/
def ScalarContourEquality (a : Rates) (kind : Kind) (C : Contour) (t : ℕ) : Prop :=
  ∀ x y, (baseTimeMass a kind t x y : ℂ)=
    toeplitz a C (kind.levelKind.symbol (kind.time t)) x y

/-- The local multiplication/resolvent proof discharges the scalar contour
input without any spatial spread bound. -/
theorem scalarContourEquality_of_halfPlane (a : Rates) (kind : Kind) {R : ℝ} {C : Contour}
    (hR : 0<R) (hC : RateContour a R C) (hgeom : kind=.geometric → R≤1) (t : ℕ) :
    ScalarContourEquality a kind C t := by
  cases kind with
  | bernoulli => exact Determinant.bernoulliPower_eq_toeplitz hR hC t
  | geometric => exact Determinant.geometricPower_eq_toeplitz hR (hgeom rfl) hC t

/-- Scalar contour equality alone transports the finite-time killed
probability determinant into the literal row minor in (15). -/
theorem baseKilledPower_coe_eq_rowMinor (a : Rates) (kind : Kind) (C : Contour) (t : ℕ)
    (hscalar : ScalarContourEquality a kind C t) {n : ℕ} (x y : W n) :
    ((kernelPower (fun z w : W n => KilledDiscrete.killedMass a kind.step z.val w.val) t x y : ℝ) : ℂ)=
      rowMinor a C (kind.levelKind.symbol (kind.time t)) x y := by
  rw [baseKilledPower_eq_det]
  have hm : Complex.ofRealHom.mapMatrix (Matrix.of (fun i j : Fin n => baseTimeMass a kind t (x.val i) (y.val j)))=
      (fun i j : Fin n => toeplitz a C (kind.levelKind.symbol (kind.time t)) (x.val i) (y.val j)) := by
    ext i j
    exact hscalar _ _
  have hd := Complex.ofRealHom.map_det
    (Matrix.of (fun i j : Fin n => baseTimeMass a kind t (x.val i) (y.val j)))
  simp only [Complex.ofRealHom_eq_coe] at hd
  rw [hd,hm]
  rfl

/-- The source §8 finite-time probability formula on any contour for which
the explicit scalar equality has been proved. -/
theorem particlePathProduct_nonintersection_contour (a : Rates) (kind : Kind) (C : Contour)
    {n : ℕ} (γ : Fin n → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ) (t : ℕ) (hscalar : ScalarContourEquality a kind C t)
    (x y : W n) :
    (((particlePathProduct a kind γ hγ hp x.val)
      (pathRows ⁻¹' NonintersectionEvent kind t y.val)).toReal : ℂ)=
      (∏ i, (kind.eigenvalue t (γ i) : ℂ)⁻¹) *
        ((∏ i, p a (y.val i) (kind.levelKind.node (γ i) : ℂ)) /
          (∏ i, p a (x.val i) (kind.levelKind.node (γ i) : ℂ))) *
        rowMinor a C (kind.levelKind.symbol (kind.time t)) x y := by
  rw [particlePathProduct_nonintersection_gauge]
  push_cast
  rw [baseKilledPower_coe_eq_rowMinor a kind C t hscalar]
  simp only [potential,Complex.ofReal_prod,levelEigenfunction_coe_eq_p]

/-- A rate contour in Re z>-R, R≤1 excludes the geometric pole -1. -/
theorem neg_one_outside_of_halfPlane {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (hR1 : R≤1) : (-1 : ℂ) ∈ C.outside := by
  have hn : (-1 : ℂ) ∉ C.trace ∪ C.inside := by
    intro h
    have hh := hC.1 h
    change -R<(-1 : ℂ).re at hh
    norm_num at hh
    linarith
  have ht : (-1 : ℂ) ∉ C.trace := fun h => hn (Or.inl h)
  refine ⟨ht,?_⟩
  rcases C.positive (-1) ht with h | h
  · exact h
  · exact False.elim (hn (Or.inr ⟨ht,h⟩))

/-- A concrete allowed original contour exists for both discrete models and
EVERY Rates environment. It encloses all rates and zero, excludes -1, and
identifies all scalar time powers. No spread hypothesis is imposed. -/
theorem exists_scalarContourEquality (a : Rates) (kind : Kind) :
    ∃ C : Contour, RateContour a (1/2) C ∧ (0 : ℂ) ∈ C.inside ∧
      (-1 : ℂ) ∈ C.outside ∧ ∀ t, ScalarContourEquality a kind C t := by
  obtain ⟨C,r,hC,hzero,hr,hr',hdist⟩ := exists_newtonContour_at_zero a (1/2) (by norm_num)
  exact ⟨C,hC,hzero,neg_one_outside_of_halfPlane hC (by norm_num),
    fun t => scalarContourEquality_of_halfPlane a kind (by norm_num) hC (fun _ => by norm_num) t⟩

/-- Transfer the scalar symbol powers between arbitrary source contours.
Only the rate winding numbers and the exterior geometric pole matter; the
curves need not lie in any common half-plane or enclose zero. -/
theorem toeplitz_symbol_contour_eq_source (a : Rates) (kind : Kind) (C D : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside)
    (hgeom : kind=.geometric → (-1 : ℂ) ∈ C.outside ∧ (-1 : ℂ) ∈ D.outside)
    (t x y : ℕ) :
    toeplitz a C (kind.levelKind.symbol (kind.time t)) x y=
      toeplitz a D (kind.levelKind.symbol (kind.time t)) x y := by
  let α : List ℝ := match kind with | .bernoulli => List.replicate t 1 | .geometric => []
  let β : List ℝ := match kind with | .bernoulli => [] | .geometric => List.replicate t 1
  have hs : kind.levelKind.symbol (kind.time t)=packedSymbol α β 0 := by
    cases kind <;> funext z <;> simp [Kind.levelKind,Kind.time,LevelTiltKind.symbol,α,β,packedSymbol,birthSymbol]
  rw [hs]
  apply toeplitz_packedSymbol_scalarContour_eq hC hD α β 0
  intro z hz
  cases kind with
  | bernoulli => simp [β,geometricPoles] at hz
  | geometric =>
    change z ∈ ((List.replicate t (1 : ℝ)).filter (fun r => r≠0)).map (fun r : ℝ => -(r : ℂ)⁻¹) at hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have he : r=1 := List.eq_of_mem_replicate (List.mem_filter.mp hr).1
    subst r
    simpa only [Complex.ofReal_one,inv_one] using hgeom rfl

/-- The exact source contour prescription identifies all actual scalar time
powers. This removes the artificial geometric spread/half-plane-shape
restriction from the contour bridge as well as from the determinant law. -/
theorem scalarContourEquality_of_sourceContour (a : Rates) (kind : Kind) (C : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside)
    (hgeom : kind=.geometric → (-1 : ℂ) ∈ C.outside) (t : ℕ) :
    ScalarContourEquality a kind C t := by
  obtain ⟨D,hD,h0D,hpoleD,hs⟩ := exists_scalarContourEquality a kind
  intro x y
  exact (hs t x y).trans
    (toeplitz_symbol_contour_eq_source a kind C D hC hD.2 (fun h => ⟨hgeom h,hpoleD⟩) t x y).symm

end InhomogeneousModels.ConditionedDiscrete
