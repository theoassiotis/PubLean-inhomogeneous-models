module

public import KM.DoobSemigroup
public import KM.DiscreteDuality
public import DetStructures.MarkovFunctions

/-! Positive eigenfunction normalization for countable block kernels and
their fibre-supported links. Nonnegative mass identities are converted to
real sums only after the finite eigenfunction or link normalization is known. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators

namespace KM.Graphical.BlockDoobProjectionAlgebra

open RecursiveHarmonic (hasSum_of_ofReal_tsum)
open DetStructures (CountingProbability StochasticSemigroup)

variable {A X Y : Type*}

def lift (L : X → Y → ℝ) (h : Y → ℝ) (x : X) : ℝ :=
  ∑' y, L x y * h y

def pairLink (p : A → X) (q : A → Y) (L : X → Y → ℝ) (x : X) (a : A) : ℝ :=
  if p a = x then L x (q a) else 0

def link (L : X → Y → ℝ) (h : Y → ℝ) : X → Y → ℝ :=
  DoobTransform.scale L (lift L h) h

def normalizedPairLink (p : A → X) (q : A → Y) (L : X → Y → ℝ) (h : Y → ℝ) :
    X → A → ℝ :=
  DoobTransform.scale (pairLink p q L) (lift L h) (h ∘ q)

def kernel (K : ℝ → A → A → ℝ) (h : A → ℝ) (c t : ℝ) (a b : A) : ℝ :=
  Real.exp (-c * t) * DoobTransform.scale (K t) h h a b

theorem lift_pos (L : X → Y → ℝ) (h : Y → ℝ) (hn : ∀ x y, 0 ≤ L x y)
    (hh : ∀ y, 0 < h y) (hf : ∀ x, Summable (fun y => L x y * h y))
    (hs : ∀ x, ∃ y, 0 < L x y) (x : X) : 0 < lift L h x := by
  obtain ⟨y,hy⟩ := hs x
  exact (mul_pos hy (hh y)).trans_le ((hf x).le_tsum y (fun z _ => mul_nonneg (hn x z) (hh z).le))

theorem link_countingProbability (L : X → Y → ℝ) (h : Y → ℝ)
    (hn : ∀ x y, 0 ≤ L x y) (hh : ∀ y, 0 < h y)
    (hf : ∀ x, Summable (fun y => L x y * h y)) (hl : ∀ x, 0 < lift L h x)
    (x : X) : CountingProbability (link L h x) := by
  have hsum := (hf x).hasSum.div_const (lift L h x)
  rw [show (∑' y, L x y * h y) = lift L h x from rfl, div_self (hl x).ne'] at hsum
  exact ⟨DoobTransform.scale_nonneg _ _ _ hn hl hh x, hsum.summable, hsum.tsum_eq⟩

theorem pairLink_nonneg (p : A → X) (q : A → Y) (L : X → Y → ℝ)
    (hL : ∀ x y, 0 ≤ L x y) (x : X) (a : A) : 0 ≤ pairLink p q L x a := by
  simp [pairLink, apply_ite, hL]

theorem pairLink_hasSum (p : A → X) (q : A → Y) (L : X → Y → ℝ)
    (Q : A → A → ℝ) (K : X → X → ℝ) (hL : ∀ x y, 0 ≤ L x y)
    (hQ : ∀ a b, 0 ≤ Q a b) (hK : ∀ x y, 0 ≤ K x y) (x : X) (b : A)
    (S : Set Y) (e : {a : A // p a = x} ≃ S)
    (he : ∀ a : {a : A // p a = x}, (e a).val = q a.val)
    (hraw : (∑' y : S, ENNReal.ofReal (L x y.val) * ENNReal.ofReal (Q (e.symm y).val b)) =
      ENNReal.ofReal (K x (p b)) * ENNReal.ofReal (L (p b) (q b))) :
    HasSum (fun a => pairLink p q L x a * Q a b) (K x (p b) * L (p b) (q b)) := by
  let f (a : A) := ENNReal.ofReal (pairLink p q L x a * Q a b)
  have hsupp : Function.support f ⊆ {a | p a = x} := by
    intro a ha
    by_contra h
    change p a ≠ x at h
    exact ha (by simp [f, pairLink, h])
  apply hasSum_of_ofReal_tsum _ _
    (fun a => mul_nonneg (pairLink_nonneg p q L hL x a) (hQ a b))
    (mul_nonneg (hK x (p b)) (hL (p b) (q b)))
  change (∑' a, f a) = _
  rw [← tsum_subtype_eq_of_support_subset hsupp, ENNReal.ofReal_mul (hK x (p b))]
  change (∑' a : {a : A // p a = x}, f a.val) = _
  rw [← e.symm.tsum_eq (fun a => f a.val)]
  rw [← hraw]
  apply tsum_congr
  intro y
  have hy := (he (e.symm y)).symm
  rw [e.apply_symm_apply] at hy
  simp [f, pairLink, (e.symm y).property, hy, ENNReal.ofReal_mul (hL x y.val)]

theorem normalizedPairLink_support (p : A → X) (q : A → Y) (L : X → Y → ℝ)
    (h : Y → ℝ) (x : X) (a : A) (ha : p a ≠ x) :
    normalizedPairLink p q L h x a = 0 := by
  simp [normalizedPairLink, DoobTransform.scale, pairLink, ha]

theorem normalizedPairLink_fiber (p : A → X) (q : A → Y) (L : X → Y → ℝ)
    (h : Y → ℝ) (x : X) (a : {a : A // p a = x}) :
    normalizedPairLink p q L h x a.val = link L h x (q a.val) := by
  simp [normalizedPairLink, link, DoobTransform.scale, pairLink, a.property]

/-- The unnormalized link projected onto a pair fibre is exactly the
one-level link, with zero mass off the geometric fibre. -/
theorem normalizedPairLink_countingProbability (p : A → X) (q : A → Y)
    (L : X → Y → ℝ) (h : Y → ℝ) (hn : ∀ x y, 0 ≤ L x y) (hh : ∀ y, 0 < h y)
    (hl : ∀ x, 0 < lift L h x) (x : X)
    (hlprob : CountingProbability (link L h x))
    (S : Set Y) (e : {a : A // p a = x} ≃ S)
    (he : ∀ a : {a : A // p a = x}, (e a).val = q a.val)
    (hzero : ∀ y, y ∉ S → L x y = 0) :
    CountingProbability (normalizedPairLink p q L h x) := by
  have hs : HasSum (fun a : {a : A // p a = x} => normalizedPairLink p q L h x a.val) 1 := by
    simp_rw [normalizedPairLink_fiber]
    have he' : (fun a : {a : A // p a = x} => link L h x (q a.val)) =
        (fun y : S => link L h x y.val) ∘ e := by
      funext a
      simp only [Function.comp_apply, he]
    rw [he', e.hasSum_iff]
    apply (hasSum_subtype_iff_of_support_subset ?_).mpr
    · exact hlprob.2.1.hasSum_iff.mpr hlprob.2.2
    · intro y hy
      by_contra hyS
      exact hy (by simp [DoobTransform.scale, hzero y hyS])
  have hs' := (hasSum_subtype_iff_of_support_subset (s := {a : A | p a = x})
    (f := normalizedPairLink p q L h x) (a := 1) (by
      intro a ha
      by_contra hn'
      exact ha (normalizedPairLink_support p q L h x a hn'))).mp hs
  exact ⟨DoobTransform.scale_nonneg _ _ _ (pairLink_nonneg p q L hn) hl
    (fun a => hh (q a)) x, hs'.summable, hs'.tsum_eq⟩

theorem kernel_nonneg (K : ℝ → A → A → ℝ) (h : A → ℝ) (c t : ℝ)
    (hK : ∀ a b, 0 ≤ K t a b) (hh : ∀ a, 0 < h a) (a b : A) :
    0 ≤ kernel K h c t a b :=
  mul_nonneg (Real.exp_pos _).le (DoobTransform.scale_nonneg _ _ _ hK hh hh a b)

theorem kernel_zero (K : ℝ → A → A → ℝ) (h : A → ℝ) (c : ℝ)
    (hh : ∀ a, 0 < h a) (hz : ∀ a b, K 0 a b = DetStructures.delta a b) (a b : A) :
    kernel K h c 0 a b = DetStructures.delta a b := by
  simpa only [kernel, mul_zero, Real.exp_zero, one_mul] using
    DoobTransform.scale_zero K h (fun a => (hh a).ne') hz a b

theorem kernel_add (K : ℝ → A → A → ℝ) (h : A → ℝ) (c s t : ℝ)
    (hh : ∀ a, 0 < h a) (a b : A)
    (ha : HasSum (fun z => K s a z * K t z b) (K (s+t) a b)) :
    HasSum (fun z => kernel K h c s a z * kernel K h c t z b) (kernel K h c (s+t) a b) := by
  have hs := (DoobTransform.scale_add_hasSum K h (fun a => (hh a).ne') s t a b ha).mul_left
    (Real.exp (-c * (s+t)))
  refine hs.congr_fun fun z => ?_
  simp only [kernel, mul_add, Real.exp_add]
  ring

theorem kernel_row (K : ℝ → A → A → ℝ) (h : A → ℝ) (c t : ℝ)
    (hh : ∀ a, 0 < h a) (a : A)
    (he : HasSum (fun b => K t a b * h b) (Real.exp (c*t) * h a)) :
    HasSum (kernel K h c t a) 1 := by
  have hs := (he.div_const (h a)).mul_left (Real.exp (-c*t))
  have hv : Real.exp (-c*t) * (Real.exp (c*t) * h a / h a) = 1 := by
    rw [mul_div_cancel_right₀ _ (hh a).ne', ← Real.exp_add, show -c*t + c*t = 0 by ring,
      Real.exp_zero]
  rw [hv] at hs
  exact hs

theorem kernel_stochasticSemigroup (K : ℝ → A → A → ℝ) (h : A → ℝ) (c : ℝ)
    (hK : ∀ t, 0 ≤ t → ∀ a b, 0 ≤ K t a b) (hh : ∀ a, 0 < h a)
    (he : ∀ t, 0 ≤ t → ∀ a, HasSum (fun b => K t a b * h b) (Real.exp (c*t) * h a))
    (hz : ∀ a b, K 0 a b = DetStructures.delta a b)
    (ha : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ a b,
      HasSum (fun z => K s a z * K t z b) (K (s+t) a b)) :
    StochasticSemigroup (kernel K h c) := by
  refine ⟨fun t ht => kernel_nonneg K h c t (hK t ht) hh, ?_, kernel_zero K h c hh hz, ?_⟩
  · intro t ht a
    have hr := kernel_row K h c t hh a (he t ht a)
    exact ⟨hr.summable, hr.tsum_eq⟩
  · intro s t hs ht a b
    have h := kernel_add K h c s t hh a b (ha s t hs ht a b)
    exact ⟨h.summable, h.tsum_eq.symm⟩

/-- If the lower row has an eigenfunction, its pullback to joint states
inherits the same eigenvalue from the lower marginal identity. -/
theorem pair_eigen (q : A → Y) (K : A → A → ℝ) (P : Y → Y → ℝ) (h : Y → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hP : ∀ y z, 0 ≤ P y z) (hh : ∀ y, 0 < h y)
    (a : A) (u : ℝ) (hu : 0 ≤ u)
    (hproj : ∀ z, HasSum (fun b : {b : A // q b = z} => K a b.val) (P (q a) z))
    (he : HasSum (fun z => P (q a) z * h z) u) :
    HasSum (fun b => K a b * h (q b)) u := by
  apply hasSum_of_ofReal_tsum _ _ (fun b => mul_nonneg (hK a b) (hh _).le) hu
  rw [← ENNReal.tsum_fiberwise (fun b => ENNReal.ofReal (K a b * h (q b))) q]
  conv_rhs => rw [← he.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun y => mul_nonneg (hP _ _) (hh y).le) he.summable]
  apply tsum_congr
  intro y
  have hb (b : {b : A // q b = y}) : q b.val = y := b.property
  change (∑' b : {b : A // q b = y}, ENNReal.ofReal (K a b.val * h (q b.val))) = _
  simp only [hb, ENNReal.ofReal_mul (hK _ _), ENNReal.ofReal_mul (hP _ _),
    ENNReal.tsum_mul_right]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun b : {b : A // q b = y} => K a b.val)
    (fun b => hK a b.val) (hproj y).summable, (hproj y).tsum_eq]

/-- The upper link lift is a positive eigenfunction using exactly the
unnormalized one-level intertwining and the finiteness of the link sum. -/
theorem lift_eigen (K : X → X → ℝ) (P : Y → Y → ℝ) (L : X → Y → ℝ)
    (h : Y → ℝ) (hK : ∀ x z, 0 ≤ K x z) (hP : ∀ y z, 0 ≤ P y z)
    (hL : ∀ x y, 0 ≤ L x y) (hh : ∀ y, 0 < h y)
    (hf : ∀ x, Summable (fun y => L x y * h y))
    (hl : ∀ x, 0 < lift L h x) (x : X) (u : ℝ) (hu : 0 ≤ u)
    (hinter : ∀ y,
      (∑' z, ENNReal.ofReal (K x z) * ENNReal.ofReal (L z y)) =
        ∑' z, ENNReal.ofReal (L x z) * ENNReal.ofReal (P z y))
    (he : ∀ y, HasSum (fun z => P y z * h z) (u * h y)) :
    HasSum (fun z => K x z * lift L h z) (u * lift L h x) := by
  apply hasSum_of_ofReal_tsum _ _ (fun z => mul_nonneg (hK x z) (hl z).le)
    (mul_nonneg hu (hl x).le)
  have hlift (z : X) : ENNReal.ofReal (lift L h z) =
      ∑' y, ENNReal.ofReal (L z y) * ENNReal.ofReal (h y) := by
    rw [lift, ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hL z y) (hh y).le) (hf z)]
    exact tsum_congr (fun y => ENNReal.ofReal_mul (hL z y))
  simp only [ENNReal.ofReal_mul (hK x _), ENNReal.ofReal_mul hu, hlift]
  calc
    (∑' z, ENNReal.ofReal (K x z) * ∑' y, ENNReal.ofReal (L z y) * ENNReal.ofReal (h y)) =
        ∑' z, ∑' y, (ENNReal.ofReal (K x z) * ENNReal.ofReal (L z y)) * ENNReal.ofReal (h y) := by
      simp only [ENNReal.tsum_mul_left, mul_assoc]
    _ = ∑' y, (∑' z, ENNReal.ofReal (K x z) * ENNReal.ofReal (L z y)) * ENNReal.ofReal (h y) := by
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_right]
    _ = ∑' y, ∑' z, ENNReal.ofReal (L x z) * (ENNReal.ofReal (P z y) * ENNReal.ofReal (h y)) := by
      simp only [hinter, ← ENNReal.tsum_mul_right, mul_assoc]
    _ = ∑' z, ENNReal.ofReal (L x z) * (ENNReal.ofReal u * ENNReal.ofReal (h z)) := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro z
      rw [ENNReal.tsum_mul_left]
      simp_rw [← ENNReal.ofReal_mul (hP z _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hP z y) (hh y).le)
        (he z).summable, (he z).tsum_eq, ENNReal.ofReal_mul hu]
    _ = ENNReal.ofReal u * ∑' z, ENNReal.ofReal (L x z) * ENNReal.ofReal (h z) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => by ac_rfl

/-- The joint eigenfunction change of measure and the fixed source link
cancel at each intermediate lower-row coordinate. -/
theorem pair_intertwining (p : A → X) (q : A → Y) (K : X → X → ℝ)
    (Q : ℝ → A → A → ℝ) (L : X → Y → ℝ) (h : Y → ℝ) (c t : ℝ)
    (hh : ∀ y, 0 < h y) (hl : ∀ x, 0 < lift L h x)
    (x : X) (b : A)
    (hraw : HasSum (fun a => pairLink p q L x a * Q t a b) (K x (p b) * L (p b) (q b))) :
    HasSum (fun a => normalizedPairLink p q L h x a * kernel Q (h ∘ q) c t a b)
      (kernel (fun _ => K) (lift L h) c t x (p b) *
        normalizedPairLink p q L h (p b) b) := by
  have hs := hraw.mul_right (Real.exp (-c*t) * (h (q b) / lift L h x))
  convert hs using 1
  · funext a
    unfold normalizedPairLink kernel DoobTransform.scale
    simp only [Function.comp_apply]
    field_simp [(hh (q a)).ne', (hl x).ne']
  · unfold normalizedPairLink kernel DoobTransform.scale pairLink
    simp only [Function.comp_apply, ite_true]
    field_simp [(hl x).ne', (hl (p b)).ne']

/-- The normalized joint transition still has the autonomous lower row. -/
theorem lower_projection (q : A → Y) (Q : ℝ → A → A → ℝ) (P : ℝ → Y → Y → ℝ)
    (h : Y → ℝ) (c t : ℝ) (a : A) (y : Y)
    (hraw : HasSum (fun b : {b : A // q b = y} => Q t a b.val) (P t (q a) y)) :
    HasSum (fun b : {b : A // q b = y} => kernel Q (h ∘ q) c t a b.val)
      (kernel P h c t (q a) y) := by
  have hs := hraw.mul_right (Real.exp (-c*t) * (h y / h (q a)))
  convert hs using 1
  · funext b
    simp only [kernel, DoobTransform.scale, Function.comp_apply, b.property, div_eq_mul_inv]
    ring
  · simp only [kernel, DoobTransform.scale, div_eq_mul_inv]
    ring

/-- The normalized one-level link relation involves genuine finite sums
on both sides, even when the original unnormalized link is unbounded. -/
theorem link_intertwining (K : ℝ → X → X → ℝ) (P : ℝ → Y → Y → ℝ)
    (L : X → Y → ℝ) (h : Y → ℝ) (c t : ℝ)
    (hK : ∀ x z, 0 ≤ K t x z) (hP : ∀ y z, 0 ≤ P t y z) (hL : ∀ x y, 0 ≤ L x y)
    (hh : ∀ y, 0 < h y) (hl : ∀ x, 0 < lift L h x)
    (hKP : ∀ x, CountingProbability (kernel K (lift L h) c t x))
    (hPP : ∀ y, CountingProbability (kernel P h c t y))
    (hLP : ∀ x, CountingProbability (link L h x))
    (hraw : ∀ x y,
      (∑' z, ENNReal.ofReal (K t x z) * ENNReal.ofReal (L z y)) =
        ∑' z, ENNReal.ofReal (L x z) * ENNReal.ofReal (P t z y)) (x : X) (y : Y) :
    HasSum (fun z => kernel K (lift L h) c t x z * link L h z y)
      (∑' z, link L h x z * kernel P h c t z y) := by
  open DiscreteDuality DetStructures in
  have hright := ofReal_weighted_tsum (hLP x) (fun z => (hPP z).1 y)
    (fun z => countingProbability_le_one (hPP z) y)
  apply hasSum_of_ofReal_tsum _ _ (fun z => mul_nonneg ((hKP x).1 z) ((hLP z).1 y))
    (tsum_nonneg fun z => mul_nonneg ((hLP x).1 z) ((hPP z).1 y))
  rw [hright]
  simp_rw [ENNReal.ofReal_mul ((hKP x).1 _)]
  have hmass := DoobTransform.scale_intertwining (K t) (P t) L (lift L h) h hK hP hL hl hh hraw x y
  calc
    _ = ENNReal.ofReal (Real.exp (-c*t)) *
        ∑' z, ENNReal.ofReal (DoobTransform.scale (K t) (lift L h) (lift L h) x z) *
          ENNReal.ofReal (DoobTransform.scale L (lift L h) h z y) := by
      simp only [kernel, link, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.tsum_mul_left, mul_assoc]
    _ = ENNReal.ofReal (Real.exp (-c*t)) *
        ∑' z, ENNReal.ofReal (DoobTransform.scale L (lift L h) h x z) *
          ENNReal.ofReal (DoobTransform.scale (P t) h h z y) := by rw [hmass]
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      simp only [kernel, link, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ac_rfl

end KM.Graphical.BlockDoobProjectionAlgebra
