module

public import InhomogeneousModels.LevelDiscreteLaw
public import DetStructures.KarlinMcGregor.Delta

/-! The scalar symbol semigroup and Proposition 4.4 give the semigroup
property of the Vandermonde-normalized kernel in (15). -/
@[expose] public section

open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

def LevelTiltKind.zeroTime : (kind : LevelTiltKind) → kind.Time
  | .pureBirth => 0
  | .bernoulli => 0
  | .geometric => 0

def LevelTiltKind.addTime : (kind : LevelTiltKind) → kind.Time → kind.Time → kind.Time
  | .pureBirth, s, t => s + t
  | .bernoulli, s, t => s + t
  | .geometric, s, t => s + t

theorem LevelTiltKind.symbol_zeroTime (kind : LevelTiltKind) :
    kind.symbol kind.zeroTime = fun _ => 1 := by
  cases kind <;> funext z <;>
    simp [LevelTiltKind.zeroTime, LevelTiltKind.symbol, birthSymbol]

theorem LevelTiltKind.eigenvalue_zeroTime (kind : LevelTiltKind) (γ : ℝ) :
    kind.eigenvalue kind.zeroTime γ = 1 := by
  cases kind <;> simp [LevelTiltKind.zeroTime, LevelTiltKind.eigenvalue]

theorem LevelTiltKind.symbol_addTime (kind : LevelTiltKind) (s t : kind.Time) :
    kind.symbol (kind.addTime s t) = fun z => kind.symbol s z * kind.symbol t z := by
  cases kind with
  | pureBirth =>
    funext z
    simp only [LevelTiltKind.symbol, LevelTiltKind.addTime, birthSymbol, NNReal.coe_add,
      Complex.ofReal_add]
    rw [← Complex.exp_add]
    congr 1
    ring
  | bernoulli => funext z; exact pow_add _ _ _
  | geometric => funext z; exact pow_add _ _ _

theorem LevelTiltKind.eigenvalue_addTime (kind : LevelTiltKind) (s t : kind.Time) (γ : ℝ) :
    kind.eigenvalue (kind.addTime s t) γ = kind.eigenvalue s γ * kind.eigenvalue t γ := by
  cases kind with
  | pureBirth => simp [LevelTiltKind.eigenvalue, LevelTiltKind.addTime, add_mul, Real.exp_add]
  | bernoulli => simp [LevelTiltKind.eigenvalue, LevelTiltKind.addTime, pow_add, mul_inv_rev, mul_comm]
  | geometric => exact pow_add _ _ _

theorem LevelTiltKind.differentiableOn_symbol (kind : LevelTiltKind) {R : ℝ}
    (hgeom : kind = .geometric → R ≤ 1) (t : kind.Time) :
    DifferentiableOn ℂ (kind.symbol t) (halfPlane R) := by
  cases kind with
  | pureBirth => exact (differentiable_birthSymbol t).differentiableOn
  | bernoulli => exact (differentiable_bernoulliSymbol 1).differentiableOn.pow t
  | geometric =>
    exact (differentiableOn_geometricSymbol zero_le_one (by simpa only [one_mul] using hgeom rfl)).pow t

private theorem rowMinor_one {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ} (x y : W n) :
    rowMinor a C (fun _ => 1) x y = (delta x y : ℂ) := by
  have hm (i j : Fin n) : toeplitz a C (fun _ => 1) (x.val i) (y.val j) =
      ((if x.val i = y.val j then 1 else 0 : ℝ) : ℂ) := by
    have h := lemma314 a R C hR hC 0 (x.val i) (y.val j)
    change toeplitz a C (birthSymbol 0) (x.val i) (y.val j) =
      (birthMass a 0 (x.val i) (y.val j) : ℂ) at h
    rw [show birthSymbol 0 = (fun _ : ℂ => 1) by funext z; simp [birthSymbol],
      birthMass_zero] at h
    exact h
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if x.val i = y.val j then 1 else 0
  have hM : (fun i j => toeplitz a C (fun _ => 1) (x.val i) (y.val j)) =
      Complex.ofRealHom.mapMatrix M := by
    funext i j
    exact hm i j
  rw [rowMinor, hM, ← Complex.ofRealHom.map_det,
    show M.det = if x.val = y.val then 1 else 0 from
      DetStructures.KM.det_delta x.val y.val x.property y.property]
  by_cases h : x = y
  · subst y; simp [delta]
  · have hv : x.val ≠ y.val := fun he => h (Subtype.ext he)
    simp [delta, h, hv]

theorem levelRowKernel_zero {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (kind : LevelTiltKind)
    {n : ℕ} {γ : Fin n → ℝ} (hγ : ∀ i, kind.admissible (γ i)) (x y : W n) :
    levelRowKernel a C kind kind.zeroTime γ x y = (delta x y : ℂ) := by
  unfold levelRowKernel
  rw [kind.symbol_zeroTime, rowMinor_one hR hC]
  have hx := levelAlternant_ne_zero a x (u := fun i => -kind.node (γ i))
    (fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i)))
  simp only [Complex.ofReal_neg] at hx
  by_cases h : x = y
  · subst y
    simp [delta, kind.eigenvalue_zeroTime, div_self hx]
  · simp [delta, h]

theorem levelRowKernel_compose {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (kind : LevelTiltKind)
    (hgeom : kind = .geometric → R ≤ 1) (s t : kind.Time)
    {n : ℕ} {γ : Fin n → ℝ} (hγ : ∀ i, kind.admissible (γ i)) (x y : W n) :
    compose (levelRowKernel a C kind s γ) (levelRowKernel a C kind t γ) x y =
      levelRowKernel a C kind (kind.addTime s t) γ x y := by
  let B (z : W n) := levelAlternant a z (fun i => -(kind.node (γ i) : ℂ))
  let E (r : kind.Time) := ∏ i : Fin n, (kind.eigenvalue r (γ i) : ℂ)⁻¹
  have hB (z : W n) : B z ≠ 0 := by
    simpa only [B, Complex.ofReal_neg] using levelAlternant_ne_zero a z
      (u := fun i => -kind.node (γ i)) (fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i)))
  have hE : E (kind.addTime s t) = E s * E t := by
    simp only [E, kind.eigenvalue_addTime, Complex.ofReal_mul, mul_inv_rev,
      Finset.prod_mul_distrib, mul_comm]
  have hpoint (z : W n) :
      levelRowKernel a C kind s γ x z * levelRowKernel a C kind t γ z y =
        (E (kind.addTime s t) * (B y / B x)) *
          (rowMinor a C (kind.symbol s) x z * rowMinor a C (kind.symbol t) z y) := by
    change (E s * (B z / B x) * _) * (E t * (B y / B z) * _) = _
    rw [hE]
    field_simp [hB x, hB z]
  unfold compose
  simp_rw [hpoint, tsum_mul_left]
  change _ * compose (rowMinor a C (kind.symbol s)) (rowMinor a C (kind.symbol t)) x y = _
  rw [proposition44 hR hC (kind.differentiableOn_symbol hgeom s)
    (kind.differentiableOn_symbol hgeom t), ← kind.symbol_addTime]
  rfl

theorem tiltedDiscreteRow_power_eq_levelRowKernel (kind : LevelTiltKind) (a : Rates)
    (γ : ℕ → ℝ) (hγ : ∀ k, kind.admissible (γ k)) (ha : kind.spatialAdmissible a)
    {step : DiscreteStep} (hstep : kind.discreteStep = some step)
    {R : ℝ} {C : Contour} (hR : a.spread < R) (hC : RateContour a R C)
    (hgeom : kind = .geometric → R ≤ 1) {n : ℕ} (k : ℕ) (x y : W n) :
    (DetStructures.matrixPower (tiltedDiscreteRow kind a γ step n) k x y : ℂ) =
      levelRowKernel a C kind (kind.natTime k) (fun i => γ i.val) x y := by
  induction k generalizing x y with
  | zero =>
    have ht : kind.natTime 0 = kind.zeroTime := by cases kind <;> simp [LevelTiltKind.natTime,
      LevelTiltKind.zeroTime]
    rw [ht, levelRowKernel_zero (a.spread_nonneg.trans_lt hR) hC kind (fun i => hγ i.val)]
    by_cases h : x = y <;> simp [DetStructures.matrixPower, DetStructures.delta, delta, h]
  | succ k ih =>
    have ht : kind.natTime (k + 1) = kind.addTime (kind.natTime 1) (kind.natTime k) := by
      cases kind <;> simp [LevelTiltKind.natTime, LevelTiltKind.addTime, add_comm]
    simp only [DetStructures.matrixPower, Complex.ofReal_tsum, Complex.ofReal_mul, ih,
      tiltedDiscreteRow_eq_levelRowKernel kind a γ ha hstep hR hC hgeom]
    rw [ht, ← levelRowKernel_compose hR hC kind hgeom _ _ (fun i => hγ i.val) x y]
    rfl

end InhomogeneousModels
