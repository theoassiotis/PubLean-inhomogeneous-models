module

public import DetStructures.TwoLevel.FiniteODE
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Slope

                                                                         
                                                                           
                                                                   

                                                                  
                                                                           
                                                                           
                                                                          
                                                                             
                                                                            
                                                                  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped BigOperators Topology BoundedContinuousFunction
namespace KM.StochasticOperators
attribute [local instance] Classical.propDecidable

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

-- Fix the canonical sup-norm structures explicitly to avoid the pointwise
-- normed-algebra instance diamond on real bounded continuous functions.
local instance : NormedAddCommGroup (α →ᵇ ℝ) := BoundedContinuousFunction.instNormedAddCommGroup
local instance : NormedSpace ℝ (α →ᵇ ℝ) := BoundedContinuousFunction.instNormedSpace

def rowAction (K : α → α → ℝ) (f : α →ᵇ ℝ) (x : α) : ℝ := ∑' y, K x y * f y

omit [DiscreteTopology α] in
theorem rowAction_summable (K : α → α → ℝ) (hs : ∀ x, Summable (K x))
    (f : α →ᵇ ℝ) (x : α) : Summable (fun y => K x y * f y) := by
  apply ((hs x).norm.mul_right ‖f‖).of_norm_bounded
  intro y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (norm_nonneg _)

omit [DiscreteTopology α] in
theorem norm_rowAction_le (K : α → α → ℝ) {C : ℝ} (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) (f : α →ᵇ ℝ) (x : α) :
    ‖rowAction K f x‖ ≤ C * ‖f‖ := by
  calc
    _ ≤ ∑' y, ‖K x y * f y‖ := norm_tsum_le_tsum_norm (rowAction_summable K hs f x).norm
    _ ≤ ∑' y, ‖K x y‖ * ‖f‖ := Summable.tsum_le_tsum
      (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (norm_nonneg _))
      (rowAction_summable K hs f x).norm ((hs x).norm.mul_right ‖f‖)
    _ = (∑' y, ‖K x y‖) * ‖f‖ := tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

def action (K : α → α → ℝ) (C : ℝ) (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) (f : α →ᵇ ℝ) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨rowAction K f, continuous_of_discreteTopology⟩
    (2*C*‖f‖) (fun x y => by
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖rowAction K f x‖ + ‖rowAction K f y‖ := norm_sub_le _ _
        _ ≤ C*‖f‖ + C*‖f‖ := add_le_add (norm_rowAction_le K hs hb f x) (norm_rowAction_le K hs hb f y)
        _ = _ := by ring)

@[simp] theorem action_apply (K : α → α → ℝ) (C : ℝ) (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) (f : α →ᵇ ℝ) (x : α) :
    action K C hs hb f x = ∑' y, K x y * f y := rfl

def actionLinear (K : α → α → ℝ) (C : ℝ) (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) : (α →ᵇ ℝ) →ₗ[ℝ] (α →ᵇ ℝ) where
  toFun := action K C hs hb
  map_add' f g := by
    ext x
    change (∑' y, K x y * (f y + g y)) = (∑' y, K x y * f y) + ∑' y, K x y * g y
    simp_rw [mul_add]
    exact (rowAction_summable K hs f x).tsum_add (rowAction_summable K hs g x)
  map_smul' a f := by
    ext x
    change (∑' y, K x y * (a*f y)) = a * ∑' y, K x y * f y
    simp_rw [mul_left_comm (K x _) a]
    exact tsum_mul_left

/-- Actual bounded operator induced by an absolutely summable row kernel. -/
def operator (K : α → α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ) :=
  (actionLinear K C hs hb).mkContinuous C (fun f =>
    (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg f))).2 (norm_rowAction_le K hs hb f))

@[simp] theorem operator_apply (K : α → α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) (f : α →ᵇ ℝ) (x : α) :
    operator K C hC hs hb f x = ∑' y, K x y * f y := rfl

theorem norm_operator_le (K : α → α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) : ‖operator K C hC hs hb‖ ≤ C := by
  exact LinearMap.mkContinuous_norm_le _ hC _

/-- Actual stochastic operator, with operator norm at most one. -/
def stochasticOperator (P : α → α → ℝ) (hp : ∀ x, DetStructures.CountingProbability (P x)) :
    (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ) :=
  operator P 1 zero_le_one (fun x => (hp x).2.1) (fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((hp x).1 _)] using (hp x).2.2.le)

@[simp] theorem stochasticOperator_apply (P : α → α → ℝ) (hp : ∀ x, DetStructures.CountingProbability (P x))
    (f : α →ᵇ ℝ) (x : α) : stochasticOperator P hp f x = ∑' y, P x y * f y := rfl

theorem norm_stochasticOperator_le (P : α → α → ℝ) (hp : ∀ x, DetStructures.CountingProbability (P x)) :
    ‖stochasticOperator P hp‖ ≤ 1 := norm_operator_le _ _ _ _ _

/-- Actual bounded indicator used to recover individual matrix entries. -/
def indicator (y : α) : α →ᵇ ℝ := by
  classical
  exact BoundedContinuousFunction.mkOfBound
    ⟨fun x => if x=y then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1 (fun x z => by
      change dist (if x=y then (1 : ℝ) else 0) (if z=y then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num)

@[simp] theorem indicator_apply (y x : α) : indicator y x = if x=y then 1 else 0 := by
  classical
  rfl

theorem operator_indicator (K : α → α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hs : ∀ x, Summable (K x))
    (hb : ∀ x, ∑' y, ‖K x y‖ ≤ C) (x y : α) : operator K C hC hs hb (indicator y) x = K x y := by
  classical
  simp only [operator_apply, indicator_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq]

theorem stochasticOperator_indicator (P : α → α → ℝ) (hp : ∀ x, DetStructures.CountingProbability (P x))
    (x y : α) : stochasticOperator P hp (indicator y) x = P x y := operator_indicator _ _ _ _ _ _ _

/-- Equality of the actual bounded operators implies equality of all
stochastic kernel entries, by testing genuine bounded indicators. -/
theorem kernel_eq_of_stochasticOperator_eq (P Q : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (P x)) (hq : ∀ x, DetStructures.CountingProbability (Q x))
    (h : stochasticOperator P hp = stochasticOperator Q hq) : P = Q := by
  funext x y
  have hi := congrArg (fun A : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ) => A (indicator y) x) h
  simpa only [stochasticOperator_indicator] using hi

/-- Actual stochastic composition on bounded functions. Product
summability is proved before exchanging its two infinite sums. -/
theorem stochasticOperator_comp (P Q S : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (P x)) (hq : ∀ x, DetStructures.CountingProbability (Q x))
    (hs : ∀ x, DetStructures.CountingProbability (S x))
    (hS : ∀ x y, S x y = ∑' z, P x z * Q z y) :
    stochasticOperator S hs = stochasticOperator P hp * stochasticOperator Q hq := by
  ext f x
  let F : α × α → ℝ := fun zy => P x zy.1 * Q zy.1 zy.2 * f zy.2
  have hPQ : Summable (fun zy : α × α => P x zy.1 * Q zy.1 zy.2) := by
    apply (summable_prod_of_nonneg (fun zy => mul_nonneg ((hp x).1 _) ((hq _).1 _))).2
    constructor
    · intro z
      exact (hq z).2.1.mul_left (P x z)
    · simp_rw [tsum_mul_left, (hq _).2.2, mul_one]
      exact (hp x).2.1
  have hF : Summable F := by
    apply (hPQ.mul_right ‖f‖).of_norm_bounded
    intro zy
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((hp x).1 _) ((hq _).1 _))]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (mul_nonneg ((hp x).1 _) ((hq _).1 _))
  change (∑' y, S x y * f y) = ∑' z, P x z * (∑' y, Q z y * f y)
  calc
    _ = ∑' y, (∑' z, P x z * Q z y) * f y := by simp only [hS]
    _ = ∑' y, ∑' z, F (z,y) := by simp_rw [← tsum_mul_right]; rfl
    _ = ∑' z, ∑' y, F (z,y) := Summable.tsum_comm (f := fun z y => F (z,y)) hF
    _ = _ := by simp only [F, mul_assoc, tsum_mul_left]

/-- The Dirac kernel induces the actual identity bounded operator. -/
theorem stochasticOperator_delta :
    stochasticOperator (DetStructures.delta : α → α → ℝ) DetStructures.delta_countingProbability = 1 := by
  classical
  ext f x
  simp [stochasticOperator_apply, DetStructures.delta]

/-- Uniform absolute row error bounds the actual operator error. -/
theorem norm_operator_sub_le (K L : α → α → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : ∀ x, Summable (K x)) (hL : ∀ x, Summable (L x))
    (hbK : ∀ x, ∑' y, ‖K x y‖ ≤ C) (hbL : ∀ x, ∑' y, ‖L x y‖ ≤ D)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ x, ∑' y, ‖K x y-L x y‖ ≤ ε) :
    ‖operator K C hC hK hbK - operator L D hD hL hbL‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε (norm_nonneg f))).2
  intro x
  have he : ((operator K C hC hK hbK - operator L D hD hL hbL) f) x =
      rowAction (fun x y => K x y-L x y) f x := by
    change (∑' y, K x y * f y) - (∑' y, L x y * f y) = ∑' y, (K x y-L x y)*f y
    rw [← (rowAction_summable K hK f x).tsum_sub (rowAction_summable L hL f x)]
    apply tsum_congr
    intro y
    ring
  rw [he]
  exact norm_rowAction_le _ (fun x => (hK x).sub (hL x)) hb f x

/-- Uniform absolute row Taylor error bounds the actual bounded-operator
Taylor error, including the Dirac and signed generator terms. -/
theorem norm_stochasticOperator_remainder_le (P Q : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (P x))
    (C : ℝ) (hC : 0 ≤ C) (hQ : ∀ x, Summable (Q x))
    (hbQ : ∀ x, ∑' y, ‖Q x y‖ ≤ C) (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ x, ∑' y, ‖P x y-DetStructures.delta x y-h*Q x y‖ ≤ ε) :
    ‖stochasticOperator P hp - 1 - h • operator Q C hC hQ hbQ‖ ≤ ε := by
  let R : α → α → ℝ := fun x y => P x y-DetStructures.delta x y-h*Q x y
  have hR (x : α) : Summable (R x) :=
    ((hp x).2.1.sub (DetStructures.delta_countingProbability x).2.1).sub ((hQ x).mul_left h)
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε (norm_nonneg f))).2
  intro x
  have he : rowAction R f x = ((stochasticOperator P hp - 1 - h • operator Q C hC hQ hbQ) f) x := by
    change (∑' y, (P x y-DetStructures.delta x y-h*Q x y)*f y) =
      ((∑' y, P x y*f y)-f x)-h*(∑' y, Q x y*f y)
    simp_rw [sub_mul, mul_assoc]
    rw [((rowAction_summable P (fun x => (hp x).2.1) f x).sub
        (rowAction_summable DetStructures.delta (fun x => (DetStructures.delta_countingProbability x).2.1) f x)).tsum_sub
        ((rowAction_summable Q hQ f x).mul_left h),
      (rowAction_summable P (fun x => (hp x).2.1) f x).tsum_sub
        (rowAction_summable DetStructures.delta (fun x => (DetStructures.delta_countingProbability x).2.1) f x),
      tsum_mul_left]
    simp [DetStructures.delta]
  rw [← he]
  exact norm_rowAction_le R hR hb f x

/-- A uniform quadratic remainder gives the actual right derivative in
norm. This is a normed-space fact and imposes no process assumptions. -/
theorem hasDerivWithinAt_zero_of_quadratic_remainder
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ → V) (Q : V) (C : ℝ)
    (hb : ∀ h, 0 ≤ h → h ≤ 1 → ‖F h-F 0-h • Q‖ ≤ C*h^2) :
    HasDerivWithinAt F Q (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun h : ℝ => C*h) (𝓝[Ici 0 \ {0}] 0) (𝓝 0) := by
    have hid : Tendsto (fun h : ℝ => h) (𝓝[Ici 0 \ {0}] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul C
  apply squeeze_zero_norm' ?_ hlim
  have hsmall : ∀ᶠ h : ℝ in 𝓝[Ici 0 \ {0}] 0, h < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hh1
  have hh0 : h ≠ 0 := hh.2
  have hhn : 0 ≤ h := hh.1
  have he : slope F 0 h-Q = h⁻¹ • (F h-F 0-h • Q) := by
    simp only [slope, sub_zero, vsub_eq_sub, smul_sub, smul_smul, inv_mul_cancel₀ hh0, one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hhn)]
  calc
    _ ≤ h⁻¹ * (C*h^2) := mul_le_mul_of_nonneg_left (hb h hhn hh1.le) (inv_nonneg.mpr hhn)
    _ = C*h := by field_simp

/-- Evaluation of a bounded operator at a genuine bounded indicator. -/
def entryCLM (x y : α) : ((α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    (ContinuousLinearMap.apply ℝ (α →ᵇ ℝ) (indicator y))

@[simp] theorem entryCLM_apply (x y : α) (A : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) :
    entryCLM x y A = A (indicator y) x := rfl

/-- Actual powers of the stochastic operator have the actual discrete
holding matrix entries when tested on bounded indicators. -/
theorem stochasticOperator_pow_indicator (P : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (P x)) (n : ℕ) (x y : α) :
    ((stochasticOperator P hp)^n) (indicator y) x = DetStructures.matrixPower P n x y := by
  induction n generalizing x with
  | zero => simp [indicator_apply, DetStructures.matrixPower, DetStructures.delta]
  | succ n ih =>
    rw [pow_succ']
    change (∑' z, P x z * (((stochasticOperator P hp)^n) (indicator y) z)) = _
    simp only [ih, DetStructures.matrixPower]

/-- Scalar operator-exponential coefficients are the actual holding powers. -/
theorem operator_exp_holding_hasSum (P : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (P x)) (v : ℝ) (x y : α) :
    HasSum (fun n => v^n / (n.factorial : ℝ) * DetStructures.matrixPower P n x y)
      (entryCLM x y (NormedSpace.exp (v • stochasticOperator P hp))) := by
  have h := (entryCLM x y).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (v • stochasticOperator P hp))
  convert h using 1
  ext n
  simp only [smul_pow, map_smul, entryCLM_apply, smul_eq_mul, stochasticOperator_pow_indicator]
  ring

/-- Exact operator factorization for a bounded stochastic holding operator.
It is proved in the normed operator algebra, not entrywise. -/
theorem exp_generator_eq (P : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (P x)) (c t : ℝ) :
    NormedSpace.exp (t • (c • (stochasticOperator P hp-1))) =
      Real.exp (-(c*t)) • NormedSpace.exp ((c*t) • stochasticOperator P hp) := by
  let A := (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hs (v : ℝ) : NormedSpace.exp (v • (1 : A)) = Real.exp v • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := A) v).symm
  have hc : Commute ((-(c*t)) • (1 : A)) ((c*t) • stochasticOperator P hp) :=
    ((Commute.one_left (stochasticOperator P hp)).smul_left _).smul_right _
  calc
    _ = NormedSpace.exp ((-(c*t)) • (1 : A) + (c*t) • stochasticOperator P hp) := by
      congr 1
      module
    _ = _ := by rw [NormedSpace.exp_add_of_commute hc, hs, smul_mul_assoc, one_mul]

/-- The actual countable Poisson kernel is the indicator coefficient of the
bounded generator exponential. No density of finitely supported functions
in the sup norm is assumed. -/
theorem poissonEvolution_eq_exp_indicator (P : α → α → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (P x)) (c t : ℝ) (x y : α) :
    DetStructures.poissonEvolution c P t x y =
      (NormedSpace.exp (t • (c • (stochasticOperator P hp-1)))) (indicator y) x := by
  rw [exp_generator_eq P hp c t]
  change _ = Real.exp (-(c*t)) * entryCLM x y (NormedSpace.exp ((c*t) • stochasticOperator P hp))
  rw [← (operator_exp_holding_hasSum P hp (c*t) x y).tsum_eq]
  simp only [DetStructures.poissonEvolution, neg_mul]

#print axioms norm_stochasticOperator_le
#print axioms stochasticOperator_comp
#print axioms norm_operator_sub_le
#print axioms norm_stochasticOperator_remainder_le
#print axioms hasDerivWithinAt_zero_of_quadratic_remainder
#print axioms poissonEvolution_eq_exp_indicator
end KM.StochasticOperators
