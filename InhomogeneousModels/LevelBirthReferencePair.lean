module

public import InhomogeneousModels.LevelBirthReference
public import DetStructures.TwoLevel.InitialDeterminant

@[expose] public section
open scoped BigOperators Topology
open Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

/-- The checked homogeneous block determinant, used only as the reference
semigroup before differentiating its actual literal clock law. -/
def birthPairKernel (a : Rates) (t : ℝ) {n : ℕ} (x x' : W n) (y y' : W (n+1)) : ℝ :=
  DetStructures.twoKernel a.toDetEnvironment n t x.val x'.val y.val y'.val

/-- The literal killed upper/lower clock generator. Upper clocks block at
the OLD lower row; lower clocks push their upper neighbour and kill when
the lower row collides. This definition contains no determinant. -/
def birthPairGenerator (a : Rates) {n : ℕ} (x x' : W n) (y y' : W (n+1)) : ℝ :=
  let q : DetStructures.TwoDynamics.Raw n := (x.val,y.val)
  let r : DetStructures.TwoDynamics.Raw n := (x'.val,y'.val)
  (∑ j : Fin (n+1), a.atSite (y.val j) *
    ((if DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.upperBirth q j) then
      (delta (DetStructures.TwoDynamics.upperBirth q j) r : ℝ) else 0) - delta q r)) +
  ∑ i : Fin n, a.atSite (x.val i) *
    ((if DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.lowerBirth q i) then
      (delta (DetStructures.TwoDynamics.lowerBirth q i) r : ℝ) else 0) - delta q r)

private def pairOfRaw {n : ℕ} (q : DetStructures.TwoDynamics.Raw n)
    (hq : DetStructures.TwoDynamics.Legal q) : DetStructures.TwoLevel n :=
  ⟨(⟨q.1,hq.1⟩,⟨q.2,hq.2.1⟩),hq.2.2⟩

private theorem twoKernel_zero_raw (a : Rates) {n : ℕ}
    (q r : DetStructures.TwoDynamics.Raw n)
    (hq : DetStructures.TwoDynamics.Legal q) (hr : DetStructures.TwoDynamics.Legal r) :
    DetStructures.twoKernel a.toDetEnvironment n 0 q.1 r.1 q.2 r.2 = (delta q r : ℝ) := by
  have h := DetStructures.twoKernel_zero a.toDetEnvironment n (pairOfRaw q hq) (pairOfRaw r hr)
  have heq : pairOfRaw q hq = pairOfRaw r hr ↔ q = r := by
    constructor
    · intro he
      exact congrArg DetStructures.TwoDynamics.rawState he
    · intro he
      subst r
      rfl
  by_cases he : q = r
  · simp only [DetStructures.delta,ite_eq_left (heq.mpr he)] at h
    simpa only [pairOfRaw,DetStructures.lowerRow,DetStructures.upperRow,delta,ite_eq_left he] using h
  · have hn : pairOfRaw q hq ≠ pairOfRaw r hr := fun hh => he (heq.mp hh)
    simp only [DetStructures.delta,ite_eq_right hn] at h
    simpa only [pairOfRaw,DetStructures.lowerRow,DetStructures.upperRow,delta,ite_eq_right he] using h

/-- The time-zero derivative is the independently specified literal clock
sum, with all illegal lower targets explicitly killed. -/
theorem birthPairKernel_hasDerivAt_zero (a : Rates) {n : ℕ}
    (x x' : W n) (y y' : W (n+1)) (hxy : Interlaces x.val y.val)
    (hxy' : Interlaces x'.val y'.val) :
    HasDerivAt (fun t => birthPairKernel a t x x' y y') (birthPairGenerator a x x' y y') 0 := by
  let q : DetStructures.TwoDynamics.Raw n := (x.val,y.val)
  let r : DetStructures.TwoDynamics.Raw n := (x'.val,y'.val)
  have hq : DetStructures.TwoDynamics.Legal q := ⟨x.property,y.property,hxy⟩
  have hr : DetStructures.TwoDynamics.Legal r := ⟨x'.property,y'.property,hxy'⟩
  have h := DetStructures.TwoDynamics.Backward.twoKernel_killed_hasDerivAt
    a.toDetEnvironment n 0 (le_refl 0) (pairOfRaw q hq) (pairOfRaw r hr)
  change HasDerivAt (fun t => birthPairKernel a t x x' y y') _ 0 at h
  apply h.congr_deriv
  have hz (c : DetStructures.TwoDynamics.Clock n) :
      (if DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.move q c) then
        DetStructures.twoKernel a.toDetEnvironment n 0 (DetStructures.TwoDynamics.move q c).1 r.1
          (DetStructures.TwoDynamics.move q c).2 r.2 else 0) =
      (if DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.move q c) then
        (delta (DetStructures.TwoDynamics.move q c) r : ℝ) else 0) := by
    by_cases hc : DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.move q c)
    · rw [ite_eq_left hc,ite_eq_left hc,twoKernel_zero_raw a _ r hc hr]
    · rw [ite_eq_right hc,ite_eq_right hc]
  change (∑ c : DetStructures.TwoDynamics.Clock n, DetStructures.TwoDynamics.rate a.toDetEnvironment q c *
    ((if DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.move q c) then
      DetStructures.twoKernel a.toDetEnvironment n 0 (DetStructures.TwoDynamics.move q c).1 r.1
        (DetStructures.TwoDynamics.move q c).2 r.2 else 0) -
      DetStructures.twoKernel a.toDetEnvironment n 0 q.1 r.1 q.2 r.2)) = _
  simp_rw [hz,twoKernel_zero_raw a q r hq hr]
  rw [Fintype.sum_sum_type]
  rfl

/-- The actual finite entering-link semigroup identity. No derivative or
countable sum interchange is used in its infinitesimal application. -/
theorem birth_reference_link_finite (a : Rates) (t : ℝ) (ht : 0 ≤ t) {n : ℕ}
    (y y' : W (n+1)) (x' : W n) (hfinal : Interlaces x'.val y'.val) :
    (∑ x ∈ interlacingRows y, weightedLink a y x * birthPairKernel a t x x' y y') =
      birthKilledMinor a t y y' * weightedLink a y' x' := by
  let r : DetStructures.TwoLevel n := ⟨(x',y'),hfinal⟩
  have hs := DetStructures.TL.link_twoKernel_hasSum a.toDetEnvironment t ht y r
  have he : (∑' x : W n, weightedLink a y x * birthPairKernel a t x x' y y') =
      birthKilledMinor a t y y' * weightedLink a y' x' := by
    simpa only [r,DetStructures.lowerRow,DetStructures.upperRow,detLink_eq_weightedLink,
      detKarlinMcGregor_eq_birthKilledMinor a t ht,birthPairKernel] using hs.tsum_eq
  rw [← he]
  symm
  apply tsum_eq_sum
  intro x hx
  simp [weightedLink,(mem_interlacingRows y x).not.mp hx]

/-- The homogeneous two-level reference generator intertwining, obtained by
differentiating the checked semigroup identity on the finite entering link.
The derivative at zero uses the right half-line, where the laws are defined. -/
theorem birth_reference_link_hasSum (a : Rates) {n : ℕ}
    (y y' : W (n+1)) (x' : W n) (hfinal : Interlaces x'.val y'.val) :
    HasSum (fun x : W n => weightedLink a y x * birthPairGenerator a x x' y y')
      (birthKilledGenerator a y y' * weightedLink a y' x') := by
  have hleft : HasDerivAt (fun t => ∑ x ∈ interlacingRows y,
      weightedLink a y x * birthPairKernel a t x x' y y')
      (∑ x ∈ interlacingRows y, weightedLink a y x * birthPairGenerator a x x' y y') 0 := by
    apply HasDerivAt.fun_sum
    intro x hx
    exact (birthPairKernel_hasDerivAt_zero a x x' y y' ((mem_interlacingRows y x).mp hx) hfinal).const_mul _
  have hright := (birthKilledMinor_hasDerivAt_zero a y y').mul_const (weightedLink a y' x')
  have hr := hright.hasDerivWithinAt.congr
    (fun t ht => birth_reference_link_finite a t ht y y' x' hfinal)
    (birth_reference_link_finite a 0 (le_refl 0) y y' x' hfinal)
  have hder : (∑ x ∈ interlacingRows y, weightedLink a y x * birthPairGenerator a x x' y y') =
      birthKilledGenerator a y y' * weightedLink a y' x' :=
    (hleft.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hr.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [← hder]
  apply (summable_of_ne_finset_zero (s := interlacingRows y) ?_).hasSum_iff.mpr
  · apply tsum_eq_sum
    intro x hx
    simp [weightedLink,(mem_interlacingRows y x).not.mp hx]
  · intro x hx
    simp [weightedLink,(mem_interlacingRows y x).not.mp hx]

end InhomogeneousModels
