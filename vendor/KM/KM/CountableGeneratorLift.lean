module

public import DetStructures.Multilevel.GeneratorLift
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The entrywise version of the generator-lift calculation used in the
finite-depth Gibbs induction. Signed countable sums are expressed by
`HasSum`, so this calculation also applies to an infinite bilateral fibre. -/

@[expose] public section

noncomputable section

namespace KM.CountableGeneratorLift

open DetStructures.GeneratorLift Function

variable {A Y X : Type*} [DecidableEq A] [DecidableEq Y] [DecidableEq X]
variable (π : A → Y) (Legal : Y → X → Prop) (L : Matrix Y A ℝ)
variable (hsupport : ∀ y a, π a ≠ y → L y a = 0)
include hsupport

omit [DecidableEq A] [DecidableEq Y] in
private theorem hasSum_lifted_left (p : ExtendedY Legal) (f : A × X → ℝ) (s : ℝ)
    (h : HasSum (fun a => L p.val.1 a * f (a, p.val.2)) s) :
    HasSum (fun q : ExtendedA π Legal => liftedLink π Legal L p q * f q.val) s := by
  let B := {a : A // π a = p.val.1}
  let e (a : B) : ExtendedA π Legal := ⟨(a.val, p.val.2), a.prop.symm ▸ p.prop⟩
  have he : Injective e := fun a b h => Subtype.ext (congrArg (fun w => w.val.1) h)
  have hA (a : A) (ha : a ∉ Set.range (Subtype.val : B → A)) :
      L p.val.1 a * f (a, p.val.2) = 0 := by
    rw [hsupport _ _ fun heq => ha ⟨⟨a, heq⟩, rfl⟩, zero_mul]
  have hE (q : ExtendedA π Legal) (hq : q ∉ Set.range e) :
      liftedLink π Legal L p q * f q.val = 0 := by
    by_cases hx : q.val.2 = p.val.2
    · have hy : π q.val.1 ≠ p.val.1 := fun hy =>
        hq ⟨⟨q.val.1, hy⟩, Subtype.ext (Prod.ext rfl hx.symm)⟩
      simp [liftedLink, hx, hsupport _ _ hy]
    · simp [liftedLink, hx]
  refine (he.hasSum_iff hE).1 ?_
  refine (Subtype.val_injective.hasSum_iff hA).2 h |>.congr_fun fun a => ?_
  simp [e, liftedLink]

omit [DecidableEq A] in
private theorem hasSum_lifted_right (q : ExtendedA π Legal) (f : Y × X → ℝ) :
    HasSum (fun p : ExtendedY Legal => f p.val * liftedLink π Legal L p q)
      (f (π q.val.1, q.val.2) * L (π q.val.1) q.val.1) := by
  let p₀ : ExtendedY Legal := ⟨(π q.val.1, q.val.2), q.prop⟩
  refine (hasSum_ite_eq p₀ (f p₀.val * L p₀.val.1 q.val.1)).congr_fun fun p => ?_
  by_cases h : p = p₀
  · subst p
    simp [p₀, liftedLink]
  · rw [ite_eq_right h]
    by_cases hy : π q.val.1 = p.val.1
    · have hx : q.val.2 ≠ p.val.2 := fun hx => h (Subtype.ext (Prod.ext hy.symm hx.symm))
      simp [liftedLink, hx]
    · by_cases hx : q.val.2 = p.val.2 <;> simp [liftedLink, hx, hsupport _ _ hy]

/-- Adjoining a legal upper coordinate preserves the lower generator
intertwining for every entry. The new upper transport and its own generator
are supplied as functions. The lower relation includes signed summability. -/
theorem generator_intertwining
    (QA : Matrix A A ℝ) (QY : Matrix Y Y ℝ) (U : Y → Y → X → X → ℝ) (H : Y → X → X → ℝ)
    (hgen : ∀ y a', HasSum (fun a => L y a * QA a a') (QY y (π a') * L (π a') a'))
    (p : ExtendedY Legal) (q : ExtendedA π Legal) :
    ∃ s : ℝ,
      HasSum (fun a => liftedLink π Legal L p a * lowerExtendedGenerator π Legal QA U H a q) s ∧
      HasSum (fun z => projectedExtendedGenerator Legal QY U H p z * liftedLink π Legal L z q) s := by
  let f (v : A × X) :=
    QA v.1 q.val.1 * U (π v.1) (π q.val.1) v.2 q.val.2 +
      if v.1 = q.val.1 then H (π v.1) v.2 q.val.2 else 0
  let g (v : Y × X) :=
    QY p.val.1 v.1 * U p.val.1 v.1 p.val.2 v.2 +
      if p.val.1 = v.1 then H p.val.1 p.val.2 v.2 else 0
  refine ⟨g (π q.val.1, q.val.2) * L (π q.val.1) q.val.1, ?_,
    hasSum_lifted_right π Legal L hsupport q g⟩
  apply hasSum_lifted_left π Legal L hsupport p f
  let hcoef := L p.val.1 q.val.1 * H p.val.1 p.val.2 q.val.2
  have hs := ((hgen p.val.1 q.val.1).mul_right (U p.val.1 (π q.val.1) p.val.2 q.val.2)).add
    (hasSum_ite_eq q.val.1 hcoef)
  have he : (QY p.val.1 (π q.val.1) * L (π q.val.1) q.val.1) *
        U p.val.1 (π q.val.1) p.val.2 q.val.2 + hcoef =
      g (π q.val.1, q.val.2) * L (π q.val.1) q.val.1 := by
    by_cases h : π q.val.1 = p.val.1
    · simp only [g, hcoef, h, ite_true]
      ring
    · simp only [g, hcoef, hsupport _ _ h, ite_eq_right (Ne.symm h), zero_mul, add_zero]
      ring
  rw [he] at hs
  refine hs.congr_fun fun a => ?_
  change L p.val.1 a * f (a, p.val.2) =
    (L p.val.1 a * QA a q.val.1) * U p.val.1 (π q.val.1) p.val.2 q.val.2 +
      if a = q.val.1 then hcoef else 0
  by_cases hy : π a = p.val.1
  · by_cases ha : a = q.val.1
    · subst a
      simp only [f, hcoef, hy, ite_true]
      ring
    · simp only [f, hy, ite_eq_right ha, add_zero]
      ring
  · by_cases ha : a = q.val.1
    · subst a
      simp [f, hcoef, hsupport _ _ hy]
    · simp [f, ha, hsupport _ _ hy]

end KM.CountableGeneratorLift
