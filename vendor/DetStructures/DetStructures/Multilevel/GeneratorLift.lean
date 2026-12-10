module
public import DetStructures.Multilevel.FiniteIntertwining

/-! Finite generator intertwining survives adjoining an upper coordinate.
The transport and upper generator are arbitrary actual functions. Only the
lower generator relation and the projection support of the link are used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.GeneratorLift

abbrev ExtendedA {A Y X : Type*} (π : A → Y) (Legal : Y → X → Prop) :=
  {p : A × X // Legal (π p.1) p.2}

abbrev ExtendedY {Y X : Type*} (Legal : Y → X → Prop) :=
  {p : Y × X // Legal p.1 p.2}

/-- Explicit generator on the hidden lower state with its upper coordinate. -/
def lowerExtendedGenerator {A Y X : Type*} (π : A → Y) (Legal : Y → X → Prop)
    [DecidableEq A] (QA : Matrix A A ℝ) (U : Y → Y → X → X → ℝ) (H : Y → X → X → ℝ) :
    Matrix (ExtendedA π Legal) (ExtendedA π Legal) ℝ := fun p q =>
  QA p.val.1 q.val.1 * U (π p.val.1) (π q.val.1) p.val.2 q.val.2 +
    if p.val.1 = q.val.1 then H (π p.val.1) p.val.2 q.val.2 else 0

/-- The corresponding explicit generator on the projected lower state. -/
def projectedExtendedGenerator {Y X : Type*} (Legal : Y → X → Prop)
    [DecidableEq Y] (QY : Matrix Y Y ℝ) (U : Y → Y → X → X → ℝ) (H : Y → X → X → ℝ) :
    Matrix (ExtendedY Legal) (ExtendedY Legal) ℝ := fun p q =>
  QY p.val.1 q.val.1 * U p.val.1 q.val.1 p.val.2 q.val.2 +
    if p.val.1 = q.val.1 then H p.val.1 p.val.2 q.val.2 else 0

/-- The lifted link preserves the actual upper coordinate. -/
def liftedLink {A Y X : Type*} (π : A → Y) (Legal : Y → X → Prop)
    [DecidableEq X] (L : Matrix Y A ℝ) : Matrix (ExtendedY Legal) (ExtendedA π Legal) ℝ :=
  fun p q => if q.val.2 = p.val.2 then L p.val.1 q.val.1 else 0

/-- A legal-subtype sum may be evaluated in the unrestricted product. -/
theorem sum_legal_pairs {S X : Type*} [Fintype S] [Fintype X]
    (P : S → X → Prop) (f : S × X → ℝ) :
    (∑ p : {p : S × X // P p.1 p.2}, f p.val) =
      ∑ s, ∑ x, if P s x then f (s, x) else 0 := by
  have hh := Finset.sum_subtype (F := inferInstance) (p := fun p : S × X => P p.1 p.2)
    (Finset.univ.filter (fun p : S × X => P p.1 p.2))
    (by intro p; simp) f
  simpa only [Finset.sum_filter, Fintype.sum_prod_type] using hh.symm

/-- Left link multiplication sums only hidden lower states at the fixed
upper coordinate; source legality follows from projection support. -/
theorem sum_lifted_left {A Y X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] (π : A → Y) (Legal : Y → X → Prop) (L : Matrix Y A ℝ)
    (hsupport : ∀ y a, π a ≠ y → L y a = 0)
    (p : ExtendedY Legal) (f : A × X → ℝ) :
    (∑ q : ExtendedA π Legal, liftedLink π Legal L p q * f q.val) =
      ∑ a, L p.val.1 a * f (a, p.val.2) := by
  trans ∑ a, ∑ x, if Legal (π a) x then
    (if x = p.val.2 then L p.val.1 a else 0) * f (a, x) else 0
  · exact sum_legal_pairs (fun a x => Legal (π a) x)
      (fun v => (if v.2 = p.val.2 then L p.val.1 v.1 else 0) * f v)
  apply Finset.sum_congr rfl
  intro a _
  have he (x : X) :
      (if Legal (π a) x then (if x = p.val.2 then L p.val.1 a else 0) * f (a, x) else 0) =
        if x = p.val.2 then L p.val.1 a * f (a, p.val.2) else 0 := by
    by_cases hx : x = p.val.2
    · subst x
      by_cases ha : π a = p.val.1
      · simp only [ha, p.property, ite_eq_left]
      · simp [hsupport _ _ ha]
    · simp [hx]
  simp_rw [he]
  simp

/-- Right link multiplication picks the unique projected lower/upper pair
of the target hidden state; that pair is legal by target legality. -/
theorem sum_lifted_right {A Y X : Type*} [Fintype Y] [Fintype X]
    [DecidableEq X] (π : A → Y) (Legal : Y → X → Prop) (L : Matrix Y A ℝ)
    (hsupport : ∀ y a, π a ≠ y → L y a = 0)
    (q : ExtendedA π Legal) (f : Y × X → ℝ) :
    (∑ p : ExtendedY Legal, f p.val * liftedLink π Legal L p q) =
      f (π q.val.1, q.val.2) * L (π q.val.1) q.val.1 := by
  trans ∑ y, ∑ x, if Legal y x then
    f (y, x) * (if q.val.2 = x then L y q.val.1 else 0) else 0
  · exact sum_legal_pairs Legal
      (fun v => f v * (if q.val.2 = v.2 then L v.1 q.val.1 else 0))
  have he (y : Y) (x : X) :
      (if Legal y x then f (y, x) * (if q.val.2 = x then L y q.val.1 else 0) else 0) =
        if y = π q.val.1 then
          if x = q.val.2 then f (π q.val.1, q.val.2) * L (π q.val.1) q.val.1 else 0
        else 0 := by
    by_cases hy : y = π q.val.1
    · subst y
      by_cases hx : x = q.val.2
      · subst x
        simp only [q.property, ite_eq_left]
      · simp [hx, Ne.symm hx]
    · simp [hy, hsupport _ _ (Ne.symm hy)]
  simp_rw [he]
  simp

/-- Projection support reduces the lower matrix relation to one target row. -/
theorem lower_intertwining_entry {A Y : Type*} [Fintype A] [Fintype Y]
    (π : A → Y) (L : Matrix Y A ℝ) (QA : Matrix A A ℝ) (QY : Matrix Y Y ℝ)
    (hsupport : ∀ y a, π a ≠ y → L y a = 0) (hgen : L * QA = QY * L)
    (y : Y) (a' : A) :
    (∑ a, L y a * QA a a') = QY y (π a') * L (π a') a' := by
  have he := congrFun (congrFun hgen y) a'
  rw [Matrix.mul_apply, Matrix.mul_apply] at he
  rw [he]
  apply Finset.sum_eq_single (π a')
  · intro z _ hz
    rw [hsupport z a' (Ne.symm hz), mul_zero]
  · simp

/-- Adjoining a legal upper coordinate preserves an actual lower generator
intertwining. The lower-induced transport and upper generator remain arbitrary
functions; no stochasticity or extended intertwining is assumed. -/
theorem generator_intertwining {A Y X : Type*} [Fintype A] [Fintype Y] [Fintype X]
    [DecidableEq A] [DecidableEq Y] [DecidableEq X]
    (π : A → Y) (Legal : Y → X → Prop) (L : Matrix Y A ℝ)
    (QA : Matrix A A ℝ) (QY : Matrix Y Y ℝ)
    (U : Y → Y → X → X → ℝ) (H : Y → X → X → ℝ)
    (hsupport : ∀ y a, π a ≠ y → L y a = 0) (hgen : L * QA = QY * L) :
    liftedLink π Legal L * lowerExtendedGenerator π Legal QA U H =
      projectedExtendedGenerator Legal QY U H * liftedLink π Legal L := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change (∑ z : ExtendedA π Legal, liftedLink π Legal L p z *
      (fun v : A × X => QA v.1 q.val.1 * U (π v.1) (π q.val.1) v.2 q.val.2 +
        if v.1 = q.val.1 then H (π v.1) v.2 q.val.2 else 0) z.val) =
    ∑ z : ExtendedY Legal,
      (fun v : Y × X => QY p.val.1 v.1 * U p.val.1 v.1 p.val.2 v.2 +
        if p.val.1 = v.1 then H p.val.1 p.val.2 v.2 else 0) z.val * liftedLink π Legal L z q
  have hleft := sum_lifted_left π Legal L hsupport p
    (fun v : A × X => QA v.1 q.val.1 * U (π v.1) (π q.val.1) v.2 q.val.2 +
      if v.1 = q.val.1 then H (π v.1) v.2 q.val.2 else 0)
  have hright := sum_lifted_right π Legal L hsupport q
    (fun v : Y × X => QY p.val.1 v.1 * U p.val.1 v.1 p.val.2 v.2 +
      if p.val.1 = v.1 then H p.val.1 p.val.2 v.2 else 0)
  rw [hleft, hright]
  have hterm (a : A) :
      L p.val.1 a *
        (QA a q.val.1 * U (π a) (π q.val.1) p.val.2 q.val.2 +
          if a = q.val.1 then H (π a) p.val.2 q.val.2 else 0) =
      (L p.val.1 a * QA a q.val.1) * U p.val.1 (π q.val.1) p.val.2 q.val.2 +
        if a = q.val.1 then L p.val.1 q.val.1 * H p.val.1 p.val.2 q.val.2 else 0 := by
    by_cases ha : π a = p.val.1
    · by_cases he : a = q.val.1
      · subst a
        simp only [ite_eq_left, ha]
        ring
      · simp only [ha, ite_eq_right he, add_zero]
        ring
    · by_cases he : a = q.val.1
      · subst a
        simp [hsupport _ _ ha]
      · simp [hsupport _ _ ha, he]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    lower_intertwining_entry π L QA QY hsupport hgen]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases he : π q.val.1 = p.val.1
  · rw [he]
    simp only [ite_eq_left]
    ring
  · rw [hsupport _ _ he, ite_eq_right (Ne.symm he)]
    ring

end DetStructures.GeneratorLift
