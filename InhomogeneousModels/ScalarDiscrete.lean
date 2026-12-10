module

public import InhomogeneousModels.ScalarRational
public import InhomogeneousModels.ScalarToeplitz
public import InhomogeneousModels.ScalarContourParameters
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

open Set Filter
open scoped Topology
open scoped BigOperators

noncomputable section
namespace InhomogeneousModels

/-- The finite poles left after cancelling the common rate-polynomial prefix. -/
def rateNodes (a : Rates) (x y : ℕ) : List ℂ :=
  (Finset.Ico x y).toList.map (fun k => (a.atSite k : ℂ))

@[simp] theorem rateNodes_length (a : Rates) (x y : ℕ) :
    (rateNodes a x y).length = y - x := by
  simp [rateNodes, Nat.card_Ico]

theorem rateNodes_inside {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (x y : ℕ) :
    ∀ b ∈ rateNodes a x y, b ∈ C.inside := by
  intro b hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
  exact hC.2 k

theorem inverseProduct_rateNodes (a : Rates) (x y : ℕ) (z : ℂ) :
    inverseProduct (rateNodes a x y) z =
      ∏ k ∈ Finset.Ico x y, (z - (a.atSite k : ℂ))⁻¹ := by
  simp [inverseProduct, rateNodes, List.map_map, Finset.prod_map_toList]

theorem inv_rateFactor (a : Rates) (k : ℕ) (z : ℂ) :
    (1 - z / (a.atSite k : ℂ))⁻¹ = -(a.atSite k : ℂ) * (z - (a.atSite k : ℂ))⁻¹ := by
  have he : 1 - z / (a.atSite k : ℂ) = -(z - (a.atSite k : ℂ)) / (a.atSite k : ℂ) := by
    field_simp [a.atSite_ne_zero k]
    ring
  rw [he, inv_div, div_neg, div_eq_mul_inv]
  ring

theorem p_div_eq_inverseProduct {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {x y : ℕ} (hxy : x ≤ y) {z : ℂ} (hz : z ∈ C.trace) :
    p a x z / p a y z = (∏ k ∈ Finset.Ico x y, -(a.atSite k : ℂ)) *
      inverseProduct (rateNodes a x y) z := by
  calc
    p a x z / p a y z = (p a y z / p a x z)⁻¹ := by rw [inv_div]
    _ = (∏ k ∈ Finset.Ico x y, (1 - z / (a.atSite k : ℂ)))⁻¹ := by
      rw [p_div_eq_prod_Ico hxy (p_ne_zero_on_trace hC x hz)]
    _ = _ := by
      rw [← Finset.prod_inv_distrib, inverseProduct_rateNodes, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k hk
      exact inv_rateFactor a k z

/-- The diagonal entry is the residue at the one uncancelled pole. -/
theorem toeplitz_diagonal {a : Rates} {R : ℝ} {C : Contour} {f : ℂ → ℂ}
    (hC : RateContour a R C) (hf : DifferentiableOn ℂ f (halfPlane R)) (x : ℕ) :
    toeplitz a C f x x = f (a.atSite x) := by
  have heq : EqOn (fun z => p a x z / p a (x + 1) z * f z)
      (fun z => -(a.atSite x : ℂ) * (f z * (z - (a.atSite x : ℂ))⁻¹)) C.trace := by
    intro z hz
    dsimp only
    rw [p_succ, div_mul_eq_div_div, div_self (p_ne_zero_on_trace hC x hz),
      one_div, inv_rateFactor]
    ring
  unfold toeplitz
  rw [C.integral_congr heq, C.integral_const_mul,
    C.integral_mul_inv_sub (convex_halfPlane R) (isOpen_halfPlane R)
      (fun z hz => hC.1 (Or.inl hz)) (hC.2 x) (hC.1 (Or.inr (hC.2 x))) hf]
  field_simp [a.atSite_ne_zero x]

theorem differentiable_bernoulliSymbol (α : ℝ) : Differentiable ℂ (bernoulliSymbol α) :=
  by
    unfold bernoulliSymbol
    exact (differentiable_const (c := (1 : ℂ))).sub
      ((differentiable_const (c := (α : ℂ))).mul differentiable_id)

/-- Lemma 3.12: cancellation followed by the one- and two-pole residue formulas. -/
theorem lemma312 : Lemma312 := by
  intro a R C hR hC α x y
  by_cases hxy : y < x
  · rw [toeplitz_eq_zero_of_lt hC (differentiable_bernoulliSymbol α).differentiableOn hxy]
    simp [bernoulliMass, show y ≠ x + 1 by omega, show y ≠ x by omega]
  by_cases he : y = x
  · subst y
    rw [toeplitz_diagonal hC (differentiable_bernoulliSymbol α).differentiableOn]
    simp [bernoulliMass, bernoulliSymbol]
  have hlt : x < y := by omega
  have hlen : 2 ≤ (rateNodes a x (y + 1)).length := by simp; omega
  have heq : EqOn (fun z => p a x z / p a (y + 1) z * bernoulliSymbol α z)
      (fun z => (∏ k ∈ Finset.Ico x (y + 1), -(a.atSite k : ℂ)) *
        ((1 + (-(α : ℂ)) * z) * inverseProduct (rateNodes a x (y + 1)) z)) C.trace := by
    intro z hz
    dsimp only
    rw [p_div_eq_inverseProduct hC (by omega) hz]
    simp only [bernoulliSymbol]
    ring
  unfold toeplitz
  rw [C.integral_congr heq, C.integral_const_mul,
    C.rationalCalculus.integral_affine_inverseProduct _ (rateNodes_inside hC _ _) hlen]
  by_cases hy : y = x + 1
  · subst y
    have hnodes : (rateNodes a x (x + 1 + 1)).length = 2 := by simp only [rateNodes_length]; omega
    rw [ite_eq_left hnodes]
    simp [Finset.prod_Ico_succ_top (show x ≤ x + 1 by omega),
      bernoulliMass]
    field_simp [a.atSite_ne_zero (x + 1)]
  · rw [ite_eq_right (by simp; omega), mul_zero, mul_zero]
    simp [bernoulliMass, hy, he]


/-- The partial-fraction identity obtained from Lagrange's distinct-root formula. -/
theorem distinct_poles_partial_fraction {n : ℕ} (u : Fin (n + 1) → ℂ)
    (hu : Function.Injective u) {z : ℂ} (hz : ∀ i, z ≠ u i) :
    (∏ i, (z - u i)⁻¹) =
      ∑ i, Lagrange.nodalWeight Finset.univ u i * (z - u i)⁻¹ := by
  classical
  have hsum := congrArg (Polynomial.eval z)
    (Lagrange.sum_basis (s := Finset.univ) (v := u) hu.injOn Finset.univ_nonempty)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one] at hsum
  simp_rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ _) (hz _)] at hsum
  rw [← Finset.mul_sum] at hsum
  simp only [Lagrange.eval_nodal] at hsum
  have hp : (∏ i, (z-u i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i))
  rw [Finset.prod_inv_distrib]
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp, hsum]

theorem Contour.integral_finset_sum {ι : Type*} (C : Contour) (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) C.trace) :
    C.integral (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, C.integral (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [C.integral_add (hf i (by simp))]
    · rw [ih (fun j hj => hf j (by simp [hj]))]
    · exact continuousOn_finsetSum _ (fun j hj => hf j (by simp [hj]))

/-- Evaluation in terms of residues at distinct rates, as in the proof of Lemma 3.13. -/
theorem integral_prod_inv_sub_distinct {n : ℕ} {R : ℝ} (C : Contour)
    (u : Fin (n + 1) → ℂ) (hu : Function.Injective u)
    (hinside : ∀ i, u i ∈ C.inside) (hplane : ∀ i, u i ∈ halfPlane R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    (hC : C.trace ⊆ halfPlane R) :
    C.integral (fun z => f z * ∏ i, (z - u i)⁻¹) =
      ∑ i, Lagrange.nodalWeight Finset.univ u i * f (u i) := by
  classical
  have hcont (i : Fin (n + 1)) : ContinuousOn (fun z => f z * (z-u i)⁻¹) C.trace :=
    (hf.continuousOn.mono hC).mul ((continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr (by intro he; apply (hinside i).1; have he' : z = u i := he; simpa only [← he'] using hz)))
  have heq : EqOn (fun z => f z * ∏ i, (z - u i)⁻¹)
      (fun z => ∑ i, Lagrange.nodalWeight Finset.univ u i * (f z * (z-u i)⁻¹)) C.trace := by
    intro z hz
    dsimp only
    rw [distinct_poles_partial_fraction u hu (fun i he => (hinside i).1 (he ▸ hz)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [C.integral_congr heq,
    C.integral_finset_sum Finset.univ _ (fun i _ => (hcont i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [C.integral_const_mul,
    C.integral_mul_inv_sub (convex_halfPlane R) (isOpen_halfPlane R) hC
      (hinside i) (hplane i) hf]


/-- The finite residue sum in Lemma 3.13.  Evaluating the distinct-root
partial-fraction identity at the extra pole gives the same algebraic identity
as the determinant calculation in the paper. -/
theorem geometric_distinct_residue_sum {n : ℕ} (u : Fin (n + 1) → ℂ)
    (hu : Function.Injective u) (β : ℂ) (hβ : β ≠ 0)
    (hden : ∀ i, 1 + β * u i ≠ 0) :
    (∑ i, Lagrange.nodalWeight Finset.univ u i * (1 + β * u i)⁻¹) =
      (-β) ^ n * ∏ i, (1 + β * u i)⁻¹ := by
  classical
  have hz : ∀ i, -β⁻¹ ≠ u i := by
    intro i he
    apply hden i
    rw [← he]
    field_simp
    ring
  have hfactor (i : Fin (n + 1)) : (-β⁻¹ - u i)⁻¹ = -β * (1 + β * u i)⁻¹ := by
    have he : -β⁻¹ - u i = -(1 + β * u i) / β := by field_simp; ring
    rw [he, inv_div, div_neg, div_eq_mul_inv]
    ring
  have hp := distinct_poles_partial_fraction u hu hz
  simp_rw [hfactor] at hp
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  have hs : (∑ i, Lagrange.nodalWeight Finset.univ u i *
      (-β * (1 + β * u i)⁻¹)) =
      -β * ∑ i, Lagrange.nodalWeight Finset.univ u i * (1 + β * u i)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hs] at hp
  apply Eq.symm
  apply mul_left_cancel₀ (neg_ne_zero.mpr hβ)
  convert hp using 1; ring


/-- The geometric symbol is holomorphic on the half-plane allowed in Lemma 3.13. -/
theorem geometric_denom_ne_zero {R β : ℝ} (hβ : 0 ≤ β) (hβR : β * R ≤ 1)
    {z : ℂ} (hz : z ∈ halfPlane R) : 1 + (β : ℂ) * z ≠ 0 := by
  have hre : 0 < (1 + (β : ℂ) * z).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hzero : β = 0
    · simp [hzero]
    · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hzero)
      have hh := mul_lt_mul_of_pos_left hz hβpos
      nlinarith
  intro he
  simp [he] at hre

theorem differentiableOn_geometricSymbol {R β : ℝ} (hβ : 0 ≤ β) (hβR : β * R ≤ 1) :
    DifferentiableOn ℂ (geometricSymbol β) (halfPlane R) := by
  unfold geometricSymbol
  exact ((differentiable_const (c := (1 : ℂ))).add
    ((differentiable_const (c := (β : ℂ))).mul differentiable_id)).differentiableOn.inv
    (fun z hz => geometric_denom_ne_zero hβ hβR hz)

theorem integral_geometric_prod_distinct {n : ℕ} {R β : ℝ} (C : Contour)
    (u : Fin (n + 1) → ℂ) (hu : Function.Injective u)
    (hinside : ∀ i, u i ∈ C.inside) (hplane : ∀ i, u i ∈ halfPlane R)
    (hC : C.trace ⊆ halfPlane R) (hβ : 0 < β) (hβR : β * R ≤ 1) :
    C.integral (fun z => geometricSymbol β z * ∏ i, (z-u i)⁻¹) =
      (-(β : ℂ)) ^ n * ∏ i, (1 + (β : ℂ) * u i)⁻¹ := by
  rw [integral_prod_inv_sub_distinct C u hu hinside hplane
    (differentiableOn_geometricSymbol hβ.le hβR) hC]
  exact geometric_distinct_residue_sum u hu (β : ℂ)
    (Complex.ofReal_ne_zero.mpr hβ.ne') (fun i => geometric_denom_ne_zero hβ.le hβR (hplane i))

/-- The perturbation used to remove the distinct-rates restriction; it leaves
all real parts fixed and separates the imaginary parts. -/
def separatedNodes {n : ℕ} (v : Fin (n + 1) → ℝ) (ε : ℝ) (i : Fin (n + 1)) : ℂ :=
  (v i : ℂ) + ((ε * (i : ℕ) : ℝ) : ℂ) * Complex.I

@[simp] theorem separatedNodes_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    separatedNodes v 0 = fun i => (v i : ℂ) := by
  funext i
  simp [separatedNodes]

@[simp] theorem separatedNodes_re {n : ℕ} (v : Fin (n + 1) → ℝ) (ε : ℝ)
    (i : Fin (n + 1)) : (separatedNodes v ε i).re = v i := by
  simp [separatedNodes]

theorem separatedNodes_injective {n : ℕ} (v : Fin (n + 1) → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (separatedNodes v ε) := by
  intro i j hij
  have him := congrArg Complex.im hij
  have hh : ε * (i : ℕ) = ε * (j : ℕ) := by simpa [separatedNodes] using him
  apply Fin.ext
  exact_mod_cast mul_left_cancel₀ hε hh

theorem continuous_separatedNodes {n : ℕ} (v : Fin (n + 1) → ℝ) :
    Continuous (separatedNodes v) := by
  apply continuous_pi
  intro i
  exact continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)


/-- Coincident rates are obtained by continuity from the distinct-pole residue
calculation.  The perturbation separates imaginary parts and tends to zero. -/
theorem integral_geometric_prod_real {n : ℕ} {R β : ℝ} (C : Contour)
    (v : Fin (n + 1) → ℝ) (hinside : ∀ i, (v i : ℂ) ∈ C.inside)
    (hplane : ∀ i, (v i : ℂ) ∈ halfPlane R) (hC : C.trace ⊆ halfPlane R)
    (hβ : 0 < β) (hβR : β * R ≤ 1) :
    C.integral (fun z => geometricSymbol β z * ∏ i, (z-(v i : ℂ))⁻¹) =
      (-(β : ℂ)) ^ n * ∏ i, (1 + (β : ℂ) * (v i : ℂ))⁻¹ := by
  classical
  let u₀ : Fin (n + 1) → ℂ := fun i => (v i : ℂ)
  let F : (Fin (n + 1) → ℂ) → ℂ :=
    fun u => C.integral (fun z => geometricSymbol β z * ∏ i, (z-u i)⁻¹)
  let G : (Fin (n + 1) → ℂ) → ℂ :=
    fun u => (-(β : ℂ)) ^ n * ∏ i, (1 + (β : ℂ) * u i)⁻¹
  have havoid : {u : Fin (n + 1) → ℂ | ∀ i, u i ∉ C.trace} ∈ 𝓝 u₀ :=
    C.isOpen_avoiding_trace.mem_nhds (fun i => (hinside i).1)
  have hFc : ContinuousAt F u₀ :=
    (C.continuousOn_integral_prod_inv_sub (geometricSymbol β)
      ((differentiableOn_geometricSymbol hβ.le hβR).continuousOn.mono hC)).continuousAt havoid
  have hGc : ContinuousAt G u₀ := by
    apply ContinuousAt.const_mul
    apply tendsto_finsetProd Finset.univ
    intro i hi
    exact (continuousAt_const.add (continuousAt_const.mul (continuous_apply i).continuousAt)).inv₀
      (geometric_denom_ne_zero hβ.le hβR (hplane i))
  have hsep : Tendsto (separatedNodes v) (𝓝[≠] (0 : ℝ)) (𝓝 u₀) := by
    simpa only [separatedNodes_zero] using
      ((continuous_separatedNodes v).tendsto 0).mono_left nhdsWithin_le_nhds
  have hleft := hFc.tendsto.comp hsep
  have hright := hGc.tendsto.comp hsep
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, separatedNodes v ε i ∈ C.inside := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun ε => separatedNodes v ε i) (0 : ℝ) :=
      ((continuous_apply i).comp (continuous_separatedNodes v)).continuousAt
    exact hc.preimage_mem_nhds (C.isOpen_inside.mem_nhds (by simpa using hinside i))
  have heq : (fun ε => F (separatedNodes v ε)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun ε => G (separatedNodes v ε)) := by
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hne
    exact integral_geometric_prod_distinct C (separatedNodes v ε)
      (separatedNodes_injective v hne) hε (fun i => by
        change -R < (separatedNodes v ε i).re
        simpa [halfPlane] using hplane i) hC hβ hβR
  exact tendsto_nhds_unique (Filter.Tendsto.congr' heq hleft) hright


/-- The residue calculation for the consecutive rate poles in (49). -/
theorem integral_geometric_rateNodes {a : Rates} {R β : ℝ} {C : Contour}
    (hC : RateContour a R C) (hβ : 0 < β) (hβR : β * R ≤ 1)
    {x y : ℕ} (hxy : x ≤ y) :
    C.integral (fun z => geometricSymbol β z * inverseProduct (rateNodes a x (y + 1)) z) =
      (-(β : ℂ)) ^ (y - x) * ∏ k ∈ Finset.Ico x (y + 1),
        (1 + (β : ℂ) * (a.atSite k : ℂ))⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hlength : x + n + 1 - x = n + 1 := by omega
  have hprod (f : ℕ → ℂ) : (∏ k ∈ Finset.Ico x (x + n + 1), f k) =
      ∏ i : Fin (n + 1), f (x + i) := by
    rw [Finset.prod_Ico_eq_prod_range, hlength, ← Fin.prod_univ_eq_prod_range]
  have hp : inverseProduct (rateNodes a x (x + n + 1)) =
      fun z => ∏ i : Fin (n + 1), (z - (a.atSite (x + i) : ℂ))⁻¹ := by
    funext z
    rw [inverseProduct_rateNodes, hprod]
  rw [hp, hprod]
  simpa only [Nat.add_sub_cancel_left] using integral_geometric_prod_real C
    (fun i : Fin (n + 1) => a.atSite (x+i)) (fun i => hC.2 (x+i))
    (fun i => hC.1 (Or.inr (hC.2 (x+i)))) (fun z hz => hC.1 (Or.inl hz)) hβ hβR

/-- Reassembling the residue factors produces the geometric tail in (49). -/
theorem geometric_residue_factors (a : Rates) (β : ℝ) (x y : ℕ) (hxy : x ≤ y) :
    -(a.atSite y : ℂ)⁻¹ * ((∏ k ∈ Finset.Ico x (y + 1), -(a.atSite k : ℂ)) *
      ((-(β : ℂ)) ^ (y-x) * ∏ k ∈ Finset.Ico x (y + 1),
        (1 + (β : ℂ) * (a.atSite k : ℂ))⁻¹)) = (geometricMass a β x y : ℂ) := by
  have hprod : (∏ k ∈ Finset.Ico x y, -(a.atSite k : ℂ)) * (-(β : ℂ)) ^ (y-x) *
      (∏ k ∈ Finset.Ico x y, (1 + (β : ℂ) * (a.atSite k : ℂ))⁻¹) =
      ∏ k ∈ Finset.Ico x y, (β : ℂ) * (a.atSite k : ℂ) / (1 + (β : ℂ) * (a.atSite k : ℂ)) := by
    rw [← Nat.card_Ico x y, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    simp only [div_eq_mul_inv]
    ring
  rw [Finset.prod_Ico_succ_top hxy, Finset.prod_Ico_succ_top hxy]
  have ha := a.atSite_ne_zero y
  unfold geometricMass geometricTail
  rw [ite_eq_left hxy]
  push_cast
  rw [← hprod]
  field_simp

/-- Lemma 3.13: distinct-pole residues, their finite sum, and continuity in the rates. -/
theorem lemma313 : Lemma313 := by
  intro a R C hR hC β hβ hβR x y
  by_cases hβzero : β = 0
  · subst β
    have hs : geometricSymbol 0 = bernoulliSymbol 0 := by
      funext z
      simp [geometricSymbol, bernoulliSymbol]
    rw [hs, lemma312 a R C hR hC 0 x y]
    by_cases he : y = x
    · subst y
      simp [bernoulliMass, geometricMass, geometricTail]
    · by_cases hxy : x ≤ y
      · have hlt : x < y := lt_of_le_of_ne hxy (Ne.symm he)
        have hz : (∏ k ∈ Finset.Ico x y, (0 : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) rfl
        simp [bernoulliMass, geometricMass, geometricTail, hxy, he, hz]
      · simp [bernoulliMass, geometricMass, hxy, he]
  have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβzero)
  by_cases hxy : x ≤ y
  · have heq : EqOn (fun z => p a x z / p a (y + 1) z * geometricSymbol β z)
        (fun z => (∏ k ∈ Finset.Ico x (y + 1), -(a.atSite k : ℂ)) *
          (geometricSymbol β z * inverseProduct (rateNodes a x (y + 1)) z)) C.trace := by
      intro z hz
      dsimp only
      rw [p_div_eq_inverseProduct hC (by omega) hz]
      ring
    unfold toeplitz
    rw [C.integral_congr heq, C.integral_const_mul,
      integral_geometric_rateNodes hC hβpos hβR hxy]
    exact geometric_residue_factors a β x y hxy
  · rw [toeplitz_eq_zero_of_lt hC (differentiableOn_geometricSymbol hβ hβR) (by omega)]
    simp [geometricMass, hxy]

end InhomogeneousModels
