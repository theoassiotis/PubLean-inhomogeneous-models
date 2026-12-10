module

public import InhomogeneousModels.ScalarContourParameters
public import InhomogeneousModels.RowKilledDiscrete
public import DetStructures.KarlinMcGregor.Delta

/-! Contour coefficient extraction for the determinant Newton basis in
Section 10.  The finite determinant calculation is performed before any
infinite series is introduced. -/
@[expose] public section

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDualityInversion

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

def curryCLM (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] :
    C(A × B, ℂ) →L[ℂ] C(A, C(B, ℂ)) where
  toFun := ContinuousMap.curry
  map_add' f g := by ext a b; rfl
  map_smul' c f := by ext a b; rfl
  cont := ContinuousMap.continuous_curry

def snocMap (n : ℕ) : C((Fin n → X) × X, Fin (n + 1) → X) where
  toFun q := Fin.snoc q.1 q.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using
        (continuous_snd : Continuous (fun q : (Fin n → X) × X => q.2))
    | cast i => simpa only [Fin.snoc_castSucc, Function.comp_def] using
        ((continuous_apply i).comp continuous_fst :
          Continuous (fun q : (Fin n → X) × X => q.1 i))

/-- Integrate the last coordinate with a specified continuous linear
functional, retaining the other coordinates as continuous parameters. -/
def lastCoordinate (n : ℕ) (L : C(X, ℂ) →L[ℂ] ℂ) :
    C(Fin (n + 1) → X, ℂ) →L[ℂ] C(Fin n → X, ℂ) :=
  (ContinuousLinearMap.compLeftContinuous ℂ (Fin n → X) L).comp
    ((curryCLM (Fin n → X) X).comp
      (ContinuousMap.compCLM ℂ ℂ (snocMap n)))

@[simp] theorem lastCoordinate_apply (n : ℕ) (L : C(X, ℂ) →L[ℂ] ℂ)
    (F : C(Fin (n + 1) → X, ℂ)) (w : Fin n → X) :
    lastCoordinate n L F w =
      L ⟨fun z => F (Fin.snoc w z), F.continuous.comp (by fun_prop)⟩ := rfl

/-- The tensor product of finitely many one-coordinate functionals.
Coordinates are integrated from the last to the first. -/
def tensorFunctional : (n : ℕ) → (Fin n → C(X, ℂ) →L[ℂ] ℂ) →
    C(Fin n → X, ℂ) →L[ℂ] ℂ
  | 0, _ => ContinuousMap.evalCLM ℂ (fun i => Fin.elim0 i)
  | n + 1, L => (tensorFunctional n (fun i => L i.castSucc)).comp
      (lastCoordinate n (L (Fin.last n)))

/-- A product with a separate continuous function in each coordinate. -/
def tensorProduct {n : ℕ} (f : Fin n → C(X, ℂ)) : C(Fin n → X, ℂ) where
  toFun w := ∏ i, f i (w i)
  continuous_toFun := continuous_finsetProd _ (fun i _ =>
    (f i).continuous.comp (continuous_apply i))

omit [CompactSpace X] [T2Space X] in
@[simp] theorem tensorProduct_apply {n : ℕ} (f : Fin n → C(X, ℂ)) (w : Fin n → X) :
    tensorProduct f w = ∏ i, f i (w i) := rfl

/-- Finite product integration; no infinite exchange of sums is involved. -/
theorem tensorFunctional_tensorProduct {n : ℕ}
    (L : Fin n → C(X, ℂ) →L[ℂ] ℂ) (f : Fin n → C(X, ℂ)) :
    tensorFunctional n L (tensorProduct f) = ∏ i, L i (f i) := by
  induction n with
  | zero => simp [tensorFunctional, tensorProduct]
  | succ n ih =>
    have hs : lastCoordinate n (L (Fin.last n)) (tensorProduct f) =
        (L (Fin.last n) (f (Fin.last n))) • tensorProduct (fun i => f i.castSucc) := by
      ext w
      rw [lastCoordinate_apply]
      have he : (⟨fun z => tensorProduct f (Fin.snoc w z),
          (tensorProduct f).continuous.comp (by fun_prop)⟩ : C(X, ℂ)) =
          (tensorProduct (fun i => f i.castSucc) w) • f (Fin.last n) := by
        ext z
        simp [tensorProduct, Fin.prod_univ_castSucc]
      rw [he, map_smul]
      simp [smul_eq_mul, mul_comm]
    change tensorFunctional n (fun i => L i.castSucc)
      (lastCoordinate n (L (Fin.last n)) (tensorProduct f)) = _
    rw [hs, map_smul, ih, Fin.prod_univ_castSucc]
    simp [smul_eq_mul, mul_comm]

/-- The evaluation determinant, defined by its finite Leibniz expansion.
Rows index the functions; columns index the contour variables. -/
def determinantMap {n : ℕ} (f : Fin n → C(X, ℂ)) : C(Fin n → X, ℂ) :=
  ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
    tensorProduct (fun i => f (σ i))

omit [CompactSpace X] [T2Space X] in
@[simp] theorem determinantMap_apply {n : ℕ} (f : Fin n → C(X, ℂ)) (w : Fin n → X) :
    determinantMap f w = Matrix.det (fun i j : Fin n => f i (w j)) := by
  simp [determinantMap, Matrix.det_apply', smul_eq_mul]

/-- The finite determinant integration identity used for coefficient
recovery. This is a tensor-product form of the finite Andreief calculation. -/
theorem tensorFunctional_determinantMap {n : ℕ}
    (L : Fin n → C(X, ℂ) →L[ℂ] ℂ) (f : Fin n → C(X, ℂ)) :
    tensorFunctional n L (determinantMap f) =
      Matrix.det (fun i j : Fin n => L j (f i)) := by
  simp [determinantMap, map_sum, map_smul, tensorFunctional_tensorProduct,
    Matrix.det_apply', smul_eq_mul]

/-- The scalar Newton polynomial restricted to the coefficient contour. -/
def basisTrace (a : Rates) (C : Contour) (k : ℕ) : C(C.trace, ℂ) :=
  ⟨fun w => p a k w.val, (differentiable_p a k).continuous.comp continuous_subtype_val⟩

def inverseTrace {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (k : ℕ) : C(C.trace, ℂ) :=
  ⟨fun w => (p a (k + 1) w.val)⁻¹,
    ((differentiable_p a (k + 1)).continuous.comp continuous_subtype_val).inv₀
      (fun w => p_ne_zero_on_trace hC _ w.property)⟩

/-- The original scalar Newton coefficient contour, including `-1/a_k`.
It is a continuous linear functional on continuous trace functions. -/
def scalarCoefficient {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (k : ℕ) : C(C.trace, ℂ) →L[ℂ] ℂ :=
  (-(a.atSite k : ℂ)⁻¹) •
    (C.integralCLM.comp (ContinuousLinearMap.mul ℂ C(C.trace, ℂ) (inverseTrace hC k)))

/-- The coefficient functional is the literal scalar contour integral. -/
theorem scalarCoefficient_apply {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (k : ℕ) (f : C(C.trace, ℂ)) :
    scalarCoefficient hC k f = -(a.atSite k : ℂ)⁻¹ *
      C.integral (fun w => C.extendTrace f w / p a (k + 1) w) := by
  change -(a.atSite k : ℂ)⁻¹ * C.integral (C.extendTrace _) = _
  congr 1
  apply C.integral_congr
  intro w hw
  simp [C.extendTrace_apply _ hw, inverseTrace, div_eq_mul_inv, mul_comm]

/-- Scalar Newton contour orthogonality, including repeated spatial rates. -/
theorem scalarCoefficient_basis {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (k m : ℕ) :
    scalarCoefficient hC m (basisTrace a C k) = (delta k m : ℂ) := by
  have he : scalarCoefficient hC m (basisTrace a C k) =
      toeplitz a C (fun _ => 1) k m := by
    change -(a.atSite m : ℂ)⁻¹ * C.integral (C.extendTrace _) = _
    unfold toeplitz
    congr 1
    apply C.integral_congr
    intro w hw
    rw [C.extendTrace_apply _ hw]
    simp [inverseTrace, basisTrace, div_eq_mul_inv, mul_comm]
  rw [he]
  have h := lemma312 a R C hR hC 0 k m
  have hs : bernoulliSymbol 0 = (fun _ : ℂ => 1) := by
    funext w
    simp [bernoulliSymbol]
  rw [hs] at h
  by_cases hkm : k = m
  · subst m
    simpa [bernoulliMass, delta] using h
  · by_cases hm : m = k + 1 <;>
      simpa [bernoulliMass, delta, hkm, Ne.symm hkm, hm] using h

/-- The alternating numerator of (117), on a compact product of traces. -/
def determinantBasis (a : Rates) (C : Contour) {n : ℕ} (x : W n) :
    C(Fin n → C.trace, ℂ) := determinantMap (fun i => basisTrace a C (x.val i))

@[simp] theorem determinantBasis_apply (a : Rates) (C : Contour) {n : ℕ}
    (x : W n) (w : Fin n → C.trace) :
    determinantBasis a C x w = Matrix.det (fun i j : Fin n => p a (x.val j) (w i).val) := by
  rw [determinantBasis, determinantMap_apply, ← Matrix.det_transpose]
  rfl

/-- Extract the coefficient indexed by the strict target row. -/
def coefficient {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {n : ℕ} (y : W n) :
    C(Fin n → C.trace, ℂ) →L[ℂ] ℂ :=
  tensorFunctional n (fun i => scalarCoefficient hC (y.val i))

/-- Exact finite-row coefficient orthogonality; there is no factorial
normalization and no infinite change-of-basis argument. -/
theorem coefficient_determinantBasis {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ} (x y : W n) :
    coefficient hC y (determinantBasis a C x) = (delta x y : ℂ) := by
  rw [coefficient, determinantBasis, tensorFunctional_determinantMap]
  simp only [scalarCoefficient_basis hR hC]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if x.val i = y.val j then 1 else 0
  have hm : (Matrix.det (fun i j : Fin n => (delta (x.val i) (y.val j) : ℂ))) =
      (M.det : ℂ) := by
    change (Matrix.of (fun i j : Fin n => (delta (x.val i) (y.val j) : ℂ))).det =
      Complex.ofRealHom M.det
    rw [Complex.ofRealHom.map_det]
    congr 1
    ext i j
    simp [M, delta]
  rw [hm, show M.det = if x.val = y.val then 1 else 0 from
    DetStructures.KM.det_delta x.val y.val x.property y.property]
  by_cases h : x = y
  · subst y; simp [delta]
  · have hv : x.val ≠ y.val := fun he => h (Subtype.ext he)
    simp [delta, h, hv]

end InhomogeneousModels.GraphDualityInversion
