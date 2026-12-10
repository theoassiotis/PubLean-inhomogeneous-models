module

public import KM.NormalizedLinks
public import KM.RecursiveHarmonicity

/-! Stochastic Doob rows and both normalized intertwinings for the actual
bounded half-line KM kernels. Full semigroup structure is supplied separately
by the actual Chapman--Kolmogorov identity, not assumed here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal BigOperators
namespace KM.DoobTransform

def scale {α β : Type*} (K : α → β → ℝ) (h : α → ℝ) (g : β → ℝ)
    (x : α) (y : β) : ℝ := K x y * g y / h x

theorem scale_nonneg {α β : Type*} (K : α → β → ℝ) (h : α → ℝ) (g : β → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hh : ∀ x, 0 < h x) (hg : ∀ y, 0 < g y)
    (x : α) (y : β) : 0 ≤ scale K h g x y :=
  div_nonneg (mul_nonneg (hK x y) (hg y).le) (hh x).le

theorem scale_product {α β γ : Type*} (K : α → β → ℝ) (L : β → γ → ℝ)
    (h : α → ℝ) (g : β → ℝ) (f : γ → ℝ)
    (hh : ∀ x, h x ≠ 0) (hg : ∀ y, g y ≠ 0) (x : α) (y : β) (z : γ) :
    scale K h g x y * scale L g f y z = (K x y * L y z) * (f z / h x) := by
  unfold scale
  field_simp [hh x, hg y]

theorem scale_product_mass {α β γ : Type*} (K : α → β → ℝ) (L : β → γ → ℝ)
    (h : α → ℝ) (g : β → ℝ) (f : γ → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hL : ∀ y z, 0 ≤ L y z)
    (hh : ∀ x, 0 < h x) (hg : ∀ y, 0 < g y)
    (x : α) (y : β) (z : γ) :
    ENNReal.ofReal (scale K h g x y) * ENNReal.ofReal (scale L g f y z) =
      ENNReal.ofReal (K x y) * ENNReal.ofReal (L y z) * ENNReal.ofReal (f z / h x) := by
  rw [← ENNReal.ofReal_mul (scale_nonneg K h g hK hh hg x y),
    scale_product K L h g f (fun x => (hh x).ne') (fun y => (hg y).ne'),
    ENNReal.ofReal_mul (mul_nonneg (hK x y) (hL y z)), ENNReal.ofReal_mul (hK x y)]

/-- Transparent algebra of normalized positive intertwinings. In concrete
applications below the unnormalized identity is a proved source theorem. -/
theorem scale_intertwining {α β : Type*} (P : α → α → ℝ) (Q : β → β → ℝ)
    (L : α → β → ℝ) (h : α → ℝ) (g : β → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y) (hL : ∀ x y, 0 ≤ L x y)
    (hh : ∀ x, 0 < h x) (hg : ∀ y, 0 < g y)
    (hI : ∀ x z, (∑' y, ENNReal.ofReal (P x y) * ENNReal.ofReal (L y z)) =
      ∑' y, ENNReal.ofReal (L x y) * ENNReal.ofReal (Q y z)) (x : α) (z : β) :
    (∑' y, ENNReal.ofReal (scale P h h x y) * ENNReal.ofReal (scale L h g y z)) =
      ∑' y, ENNReal.ofReal (scale L h g x y) * ENNReal.ofReal (scale Q g g y z) := by
  simp_rw [scale_product_mass P L h h g hP hL hh hh,
    scale_product_mass L Q h g g hL hQ hh hg]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hI]

def original (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) (t : ℝ) :
    Chamber R.lattice (n + 1) → Chamber R.lattice (n + 1) → ℝ :=
  scale (kmDet R false t) (RecursiveHarmonic.original R hL n)
    (RecursiveHarmonic.original R hL n)

def lower (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) (t : ℝ) :
    Chamber R.lattice n → Chamber R.lattice n → ℝ :=
  scale (kmDet R true t) (NormalizedLinks.lower R hL n) (NormalizedLinks.lower R hL n)

def dual (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) (t : ℝ) :
    Chamber R.lattice (n + 1) → Chamber R.lattice (n + 1) → ℝ := lower R hL (n + 1) t

theorem original_nonneg (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x y : Chamber E.rates.lattice (n + 1)) : 0 ≤ original E.rates E.halfLine n t x y :=
  scale_nonneg _ _ _ (LinkIntertwining.bounded_kmDet_nonneg E false (n + 1) t ht)
    (RecursiveHarmonic.positive E.positive E.halfLine n).1
    (RecursiveHarmonic.positive E.positive E.halfLine n).1 x y

theorem lower_nonneg (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x y : Chamber E.rates.lattice n) : 0 ≤ lower E.rates E.halfLine n t x y :=
  scale_nonneg _ _ _ (LinkIntertwining.bounded_kmDet_nonneg E true n t ht)
    (NormalizedLinks.lower_pos E.positive E.halfLine n)
    (NormalizedLinks.lower_pos E.positive E.halfLine n) x y

theorem original_hasSum (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber E.rates.lattice (n + 1)) : HasSum (original E.rates E.halfLine n t x) 1 := by
  have h := (RecursiveHarmonic.bounded_original_hasSum E n t ht x).div_const
    (RecursiveHarmonic.original E.rates E.halfLine n x)
  rw [div_self ((RecursiveHarmonic.positive E.positive E.halfLine n).1 x).ne'] at h
  exact h

theorem dual_hasSum (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber E.rates.lattice (n + 1)) : HasSum (dual E.rates E.halfLine n t x) 1 := by
  have h := (RecursiveHarmonic.bounded_dual_hasSum E n t ht x).div_const
    (RecursiveHarmonic.dual E.rates E.halfLine n x)
  rw [div_self ((RecursiveHarmonic.positive E.positive E.halfLine n).2 x).ne'] at h
  exact h

theorem lower_hasSum (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber E.rates.lattice n) : HasSum (lower E.rates E.halfLine n t x) 1 := by
  cases n with
  | zero =>
    convert hasSum_ite_eq x (1 : ℝ) using 1
    funext y
    have hy : y = x := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    subst y
    simp [lower, scale, kmDet, NormalizedLinks.lower]
  | succ n => exact dual_hasSum E n t ht x

theorem original_countingProbability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1)) :
    DetStructures.CountingProbability (original E.rates E.halfLine n t x) :=
  ⟨original_nonneg E n t ht x, (original_hasSum E n t ht x).summable,
    (original_hasSum E n t ht x).tsum_eq⟩

theorem lower_countingProbability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice n) :
    DetStructures.CountingProbability (lower E.rates E.halfLine n t x) :=
  ⟨lower_nonneg E n t ht x, (lower_hasSum E n t ht x).summable,
    (lower_hasSum E n t ht x).tsum_eq⟩

/-- Source (77), for recursive h, with the empty lower row included. -/
theorem intertwiningUp (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber E.rates.lattice (n + 1)) (z : Chamber E.rates.lattice n) :
    compose (fun x y => ENNReal.ofReal (original E.rates E.halfLine n t x y))
      (fun x y => ENNReal.ofReal (NormalizedLinks.up E.rates E.halfLine x y)) x z =
    compose (fun x y => ENNReal.ofReal (NormalizedLinks.up E.rates E.halfLine x y))
      (fun x y => ENNReal.ofReal (lower E.rates E.halfLine n t x y)) x z :=
  scale_intertwining _ _ _ _ _
    (LinkIntertwining.bounded_kmDet_nonneg E false (n + 1) t ht)
    (LinkIntertwining.bounded_kmDet_nonneg E true n t ht)
    (UpIntertwining.linkUp_nonneg E.rates E.positive)
    (RecursiveHarmonic.positive E.positive E.halfLine n).1
    (NormalizedLinks.lower_pos E.positive E.halfLine n)
    ((UpIntertwining.bounded_intertwinings E).1 n t ht) x z

/-- Source (78), for the actual recursively defined positive h. -/
theorem intertwiningSame (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x z : Chamber E.rates.lattice (n + 1)) :
    compose (fun x y => ENNReal.ofReal (dual E.rates E.halfLine n t x y))
      (fun x y => ENNReal.ofReal (NormalizedLinks.same E.rates E.halfLine x y)) x z =
    compose (fun x y => ENNReal.ofReal (NormalizedLinks.same E.rates E.halfLine x y))
      (fun x y => ENNReal.ofReal (original E.rates E.halfLine n t x y)) x z :=
  scale_intertwining _ _ _ _ _
    (LinkIntertwining.bounded_kmDet_nonneg E true (n + 1) t ht)
    (LinkIntertwining.bounded_kmDet_nonneg E false (n + 1) t ht)
    (LinkIntertwining.linkSame_nonneg E.rates E.positive)
    (RecursiveHarmonic.positive E.positive E.halfLine n).2
    (RecursiveHarmonic.positive E.positive E.halfLine n).1
    ((UpIntertwining.bounded_intertwinings E).2 (n + 1) t ht) x z

end KM.DoobTransform
