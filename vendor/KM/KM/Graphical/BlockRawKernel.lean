module

public import KM.Graphical.BlockDoobPathSurvival
public import KM.Graphical.BlockDoobProjectionKM
public import KM.Graphical.AdmissibleKilledDeterminantLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Cemetery completion of the two raw block semigroups of §2.2. The
missing mass is assigned to an absorbing state. These probability kernels
retain the actual original or killed-dual Karlin–McGregor lower marginal. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawKernel
open BlockKernels BlockDoobPathHistory

variable {α β : Type*}

theorem tsum_option (f : Option α → ℝ≥0∞) :
    (∑' z, f z) = f none + ∑' z : α, f (some z) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq f]
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  simp [add_comm]

def completeMass (p : α → ℝ≥0∞) : Option α → ℝ≥0∞
  | none => 1 - ∑' a, p a
  | some a => p a

theorem completeMass_tsum (p : α → ℝ≥0∞) (hp : ∑' a, p a ≤ 1) :
    (∑' z, completeMass p z) = 1 := by
  rw [tsum_option]
  exact tsub_add_cancel_of_le hp

def completePMF (p : α → ℝ≥0∞) (hp : ∑' a, p a ≤ 1) : PMF (Option α) :=
  ⟨completeMass p, ENNReal.summable.hasSum_iff.mpr (completeMass_tsum p hp)⟩

@[simp] theorem completePMF_some (p : α → ℝ≥0∞) (hp : ∑' a, p a ≤ 1) (a : α) :
    completePMF p hp (some a) = p a := rfl

@[simp] theorem completePMF_none (p : α → ℝ≥0∞) (hp : ∑' a, p a ≤ 1) :
    completePMF p hp none = 1 - ∑' a, p a := rfl

theorem pmf_none (p : PMF (Option α)) : p none = 1 - ∑' a : α, p (some a) := by
  apply ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
  exact (tsum_option p).symm.trans p.tsum_coe

theorem pmf_ext_some {p q : PMF (Option α)} (h : ∀ a, p (some a) = q (some a)) : p = q := by
  apply PMF.ext
  intro z
  cases z with
  | none => rw [pmf_none p, pmf_none q]; congr 1; exact tsum_congr h
  | some a => exact h a

def completeRow (P : α → α → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y ≤ 1) :
    Option α → PMF (Option α)
  | none => PMF.pure none
  | some x => completePMF (P x) (hP x)

@[simp] theorem completeRow_none (P : α → α → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y ≤ 1) :
    completeRow P hP none = PMF.pure none := rfl

@[simp] theorem completeRow_some_some (P : α → α → ℝ≥0∞)
    (hP : ∀ x, ∑' y, P x y ≤ 1) (x y : α) :
    completeRow P hP (some x) (some y) = P x y := rfl

@[simp] theorem completeRow_some_none (P : α → α → ℝ≥0∞)
    (hP : ∀ x, ∑' y, P x y ≤ 1) (x : α) :
    completeRow P hP (some x) none = 1 - ∑' y, P x y := rfl

theorem completeRow_bind (P Q S : α → α → ℝ≥0∞)
    (hP : ∀ x, ∑' y, P x y ≤ 1) (hQ : ∀ x, ∑' y, Q x y ≤ 1)
    (hS : ∀ x, ∑' y, S x y ≤ 1)
    (hcomp : ∀ x y, ∑' z, P x z * Q z y = S x y) (x : Option α) :
    (completeRow P hP x).bind (completeRow Q hQ) = completeRow S hS x := by
  cases x with
  | none => simp [completeRow]
  | some x =>
    apply pmf_ext_some
    intro y
    rw [PMF.bind_apply, tsum_option]
    simpa [completeRow, PMF.pure_apply] using hcomp x y

theorem completeRow_zero (P : α → α → ℝ≥0∞)
    (hP : ∀ x, ∑' y, P x y ≤ 1) (hzero : ∀ x y, P x y = if y = x then 1 else 0)
    (x : Option α) : completeRow P hP x = PMF.pure x := by
  cases x with
  | none => rfl
  | some x =>
    apply pmf_ext_some
    intro y
    simp [hzero, PMF.pure_apply]

theorem completePMF_map (p : α → ℝ≥0∞) (q : β → ℝ≥0∞)
    (hp : ∑' a, p a ≤ 1) (hq : ∑' b, q b ≤ 1) (f : α → β)
    (hmap : ∀ b, ∑' a : {a : α // f a = b}, p a.val = q b) :
    (completePMF p hp).map (Option.map f) = completePMF q hq := by
  apply pmf_ext_some
  intro b
  rw [PMF.map_apply, tsum_option]
  simp only [Option.map_none, Option.map_some, reduceCtorEq, ite_false,
    zero_add, completePMF_some, Option.some.injEq]
  rw [← hmap b]
  have he := tsum_subtype {a : α | f a = b} p
  change (∑' a : {a : α // f a = b}, p a.val) =
    ∑' a : α, (if f a = b then p a else 0) at he
  rw [he]
  apply tsum_congr
  intro a
  by_cases h : f a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- The cemetery-completed lower-row Karlin–McGregor probability. -/
def lowerRow (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ} (t : ℝ≥0) :
    Option (Chamber R.lattice n) → PMF (Option (Chamber R.lattice n)) :=
  completeRow (fun x y => ENNReal.ofReal (kmDet R dual t x y))
    (BlockFlowProbability.kmDet_mass_row_le_one R hA dual t)

/-- Raw upward kernel with its killing probability and absorbing cemetery. -/
def upRow (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (t : ℝ≥0) :
    Option (UpState R n) → PMF (Option (UpState R n)) :=
  completeRow (upRawMass R t) (BlockFlowLiteralProjection.upKernel_row_le_one R hA t)

/-- Raw same-size kernel with its killing probability and absorbing cemetery. -/
def sameRow (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (t : ℝ≥0) :
    Option (SameState R n) → PMF (Option (SameState R n)) :=
  completeRow (sameRawMass R t) (BlockFlowLiteralProjection.sameKernel_row_le_one R hA t)

@[simp] theorem upRow_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a b : UpState R n) :
    upRow R hA t (some a) (some b) = ENNReal.ofReal (upKernel R t a b) := rfl

@[simp] theorem sameRow_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a b : SameState R n) :
    sameRow R hA t (some a) (some b) = ENNReal.ofReal (sameKernel R t a b) := rfl

@[simp] theorem upRow_cemetery (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) :
    upRow R hA t (some a) none = 1 - ∑' b, ENNReal.ofReal (upKernel R t a b) := rfl

@[simp] theorem sameRow_cemetery (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) :
    sameRow R hA t (some a) none = 1 - ∑' b, ENNReal.ofReal (sameKernel R t a b) := rfl

theorem upRow_bind (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a : Option (UpState R n)) :
    (upRow R hA s a).bind (upRow R hA t) = upRow R hA (s+t) a := by
  apply completeRow_bind
  intro x y
  simpa only [upRawMass, ← ENNReal.ofReal_mul (BlockFlowDifferences.upKernel_nonneg R hA s x _)] using
    (ENNReal.ofReal_tsum_of_nonneg
      (fun z => mul_nonneg (BlockFlowDifferences.upKernel_nonneg R hA s x z)
        (BlockFlowDifferences.upKernel_nonneg R hA t z y))
      (BlockFlowDifferences.upKernel_add R hA s t x y).summable).symm.trans
        (congrArg ENNReal.ofReal (BlockFlowDifferences.upKernel_add R hA s t x y).tsum_eq)

theorem sameRow_bind (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (a : Option (SameState R n)) :
    (sameRow R hA s a).bind (sameRow R hA t) = sameRow R hA (s+t) a := by
  apply completeRow_bind
  intro x y
  simpa only [sameRawMass, ← ENNReal.ofReal_mul (BlockFlowDifferences.sameKernel_nonneg R hA s x _)] using
    (ENNReal.ofReal_tsum_of_nonneg
      (fun z => mul_nonneg (BlockFlowDifferences.sameKernel_nonneg R hA s x z)
        (BlockFlowDifferences.sameKernel_nonneg R hA t z y))
      (BlockFlowDifferences.sameKernel_add R hA s t x y).summable).symm.trans
        (congrArg ENNReal.ofReal (BlockFlowDifferences.sameKernel_add R hA s t x y).tsum_eq)

theorem upRow_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (UpState R n)) : upRow R hA 0 a = PMF.pure a := by
  apply completeRow_zero
  intro x y
  simp only [upRawMass, NNReal.coe_zero, BlockFlowDifferences.upKernel_zero R hA]
  by_cases h : x = y <;> simp [h, eq_comm]

theorem sameRow_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (SameState R n)) : sameRow R hA 0 a = PMF.pure a := by
  apply completeRow_zero
  intro x y
  simp only [sameRawMass, NNReal.coe_zero, BlockFlowDifferences.sameKernel_zero R hA]
  by_cases h : x = y <;> simp [h, eq_comm]


theorem upRow_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : Option (UpState R n)) :
    (upRow R hA t a).map (Option.map UpState.y) =
      lowerRow R hA true t (a.map UpState.y) := by
  cases a with
  | none => simp [upRow, lowerRow, completeRow, PMF.pure_map]
  | some a =>
    exact completePMF_map (upRawMass R t a)
      (fun y => ENNReal.ofReal (kmDet R true t a.y y))
      (BlockFlowLiteralProjection.upKernel_row_le_one R hA t a)
      (BlockFlowProbability.kmDet_mass_row_le_one R hA true t a.y) UpState.y
      (fun y => BlockFlowLiteralProjection.proposition211_up_mass R hA t a y)

theorem sameRow_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : Option (SameState R n)) :
    (sameRow R hA t a).map (Option.map SameState.y) =
      lowerRow R hA false t (a.map SameState.y) := by
  cases a with
  | none => simp [sameRow, lowerRow, completeRow, PMF.pure_map]
  | some a =>
    exact completePMF_map (sameRawMass R t a)
      (fun y => ENNReal.ofReal (kmDet R false t a.y y))
      (BlockFlowLiteralProjection.sameKernel_row_le_one R hA t a)
      (BlockFlowProbability.kmDet_mass_row_le_one R hA false t a.y) SameState.y
      (fun y => BlockFlowLiteralProjection.proposition211_same_mass R hA t a y)

theorem upRow_survival (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) :
    (∑' b, ENNReal.ofReal (upKernel R t a b)) =
      ∑' y, ENNReal.ofReal (kmDet R true t a.y y) := by
  symm
  calc
    _ = ∑' y, ∑' b : {b : UpState R n // b.y = y}, ENNReal.ofReal (upKernel R t a b.val) :=
      tsum_congr fun y => (BlockFlowLiteralProjection.proposition211_up_mass R hA t a y).symm
    _ = _ := ENNReal.tsum_fiberwise (fun b : UpState R n => ENNReal.ofReal (upKernel R t a b)) UpState.y

theorem sameRow_survival (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) :
    (∑' b, ENNReal.ofReal (sameKernel R t a b)) =
      ∑' y, ENNReal.ofReal (kmDet R false t a.y y) := by
  symm
  calc
    _ = ∑' y, ∑' b : {b : SameState R n // b.y = y}, ENNReal.ofReal (sameKernel R t a b.val) :=
      tsum_congr fun y => (BlockFlowLiteralProjection.proposition211_same_mass R hA t a y).symm
    _ = _ := ENNReal.tsum_fiberwise (fun b : SameState R n => ENNReal.ofReal (sameKernel R t a b)) SameState.y


theorem lowerRow_bind (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (s t : ℝ≥0) (a : Option (Chamber R.lattice n)) :
    (lowerRow R hA dual s a).bind (lowerRow R hA dual t) = lowerRow R hA dual (s+t) a := by
  apply completeRow_bind
  intro x y
  simpa only [NNReal.coe_add, ← ENNReal.ofReal_mul (BlockDoobProjectionKM.kmDet_nonneg R hA dual s s.2 x _)] using
    (ENNReal.ofReal_tsum_of_nonneg
      (fun z => mul_nonneg (BlockDoobProjectionKM.kmDet_nonneg R hA dual s s.2 x z)
        (BlockDoobProjectionKM.kmDet_nonneg R hA dual t t.2 z y))
      (BlockDoobProjectionKM.kmDet_add R hA dual s t s.2 t.2 x y).summable).symm.trans
        (congrArg ENNReal.ofReal (BlockDoobProjectionKM.kmDet_add R hA dual s t s.2 t.2 x y).tsum_eq)

theorem lowerRow_zero (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (a : Option (Chamber R.lattice n)) : lowerRow R hA dual 0 a = PMF.pure a := by
  apply completeRow_zero
  intro x y
  simp only [NNReal.coe_zero, BlockDoobProjectionKM.kmDet_zero R hA dual, DetStructures.delta]
  by_cases h : x = y <;> simp [h, eq_comm]

/-- The lower probability is the endpoint law of the constructed independent
killed càdlàg row, including its cemetery. -/
theorem lowerRow_eq_killedKernel (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (t : ℝ≥0) (x y : Option (Chamber R.lattice n)) :
    lowerRow R hA dual t x y =
      AdmissibleKilledCemeteryMarkov.kernel R dual t
        (x.map AdmissibleKilledProcess.chamberLive) (y.map AdmissibleKilledProcess.chamberLive) := by
  cases x with
  | none =>
    simp only [lowerRow, completeRow_none, PMF.pure_apply,
      Option.map_none, AdmissibleKilledCemeteryMarkov.kernel_none]
    cases y <;> simp
  | some x =>
    cases y with
    | none =>
      exact (AdmissibleKilledCemeteryMarkov.kernel_cemetery_eq_kmDet R hA dual x t).symm
    | some y =>
      exact (AdmissibleKilledCemeteryMarkov.kernel_live_eq_kmDet R hA dual x y t).symm

theorem upRow_killing_eq_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) :
    upRow R hA t (some a) none =
      AdmissibleKilledCemeteryMarkov.kernel R true t
        (some (AdmissibleKilledProcess.chamberLive a.y)) none := by
  rw [upRow_cemetery, upRow_survival R hA t a]
  exact (AdmissibleKilledCemeteryMarkov.kernel_cemetery_eq_kmDet R hA true a.y t).symm

theorem sameRow_killing_eq_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) :
    sameRow R hA t (some a) none =
      AdmissibleKilledCemeteryMarkov.kernel R false t
        (some (AdmissibleKilledProcess.chamberLive a.y)) none := by
  rw [sameRow_cemetery, sameRow_survival R hA t a]
  exact (AdmissibleKilledCemeteryMarkov.kernel_cemetery_eq_kmDet R hA false a.y t).symm

end KM.Graphical.BlockRawKernel
