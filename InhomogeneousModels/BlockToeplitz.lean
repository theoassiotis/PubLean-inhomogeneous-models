module

public import InhomogeneousModels.ScalarComposition

/-! Definition 13.1 and Lemma 13.10, in block and flattened coordinates. -/
@[expose] public section

open Set
open scoped BigOperators Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BlockToeplitz

abbrev Index (d : ℕ) := ℕ × Fin d

abbrev Symbol (d : ℕ) := ℂ → Matrix (Fin d) (Fin d) ℂ

/-- Entrywise holomorphy of a matrix-valued symbol. -/
def Holomorphic {d : ℕ} (R : ℝ) (f : Symbol d) : Prop :=
  ∀ i j, DifferentiableOn ℂ (fun z => f z i j) (halfPlane R)

/-- The block version of Definition 13.1, with the rate at the target
block index. -/
def block {d : ℕ} (a : Rates) (C : Contour) (f : Symbol d) (x y : Index d) : ℂ :=
  toeplitz a C (fun z => f z x.2 y.2) x.1 y.1

/-- The literal source matrix. The block index precedes the residue. -/
def flat {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : Symbol d) (x y : ℕ) : ℂ :=
  block a C f (Nat.divModEquiv d x) (Nat.divModEquiv d y)

theorem flat_apply_blockIndices {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : Symbol d)
    (k m : ℕ) (i j : Fin d) :
    flat a C f (k*d+i.val) (m*d+j.val) = toeplitz a C (fun z => f z i j) k m := by
  change block a C f (Nat.divModEquiv d ((Nat.divModEquiv d).symm (k,i)))
    (Nat.divModEquiv d ((Nat.divModEquiv d).symm (m,j))) = _
  simp only [Equiv.apply_symm_apply, block]

private theorem toeplitz_sum {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) C.trace)
    (x y : ℕ) :
    toeplitz a C (fun z => ∑ i ∈ s, f i z) x y =
      ∑ i ∈ s, toeplitz a C (f i) x y := by
  let F (i : ι) (z : ℂ) := p a x z / p a (y+1) z * f i z
  have hratio : ContinuousOn (fun z => p a x z / p a (y+1) z) C.trace :=
    (differentiable_p a x).continuous.continuousOn.div
      (differentiable_p a (y+1)).continuous.continuousOn
      (fun _ hz => p_ne_zero_on_trace hC (y+1) hz)
  have hF (i : ι) (hi : i ∈ s) : ContinuousOn (F i) C.trace := hratio.mul (hf i hi)
  have hsum : C.integral (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, C.integral (F i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Contour.integral_zero]
    | insert i t hi ih =>
      have hFi := hF i (Finset.mem_insert_self i t)
      have hFt (j : ι) (hj : j ∈ t) := hF j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      rw [C.integral_add hFi (continuousOn_finsetSum _ hFt)]
      rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hFt]
  unfold toeplitz
  rw [← Finset.mul_sum, ← hsum]
  apply congrArg (fun q => -(a.atSite y : ℂ)⁻¹ * C.integral q)
  funext z
  simp only [F, Finset.mul_sum]

/-- (§13, Lemma 13.10) Composition preserves the chronological matrix
symbol product. Intermediate blocks lie at or below the target block,
so matrix multiplication introduces only finite sums. -/
theorem block_compose {a : Rates} {R : ℝ} {C : Contour} (hR : a.spread < R)
    (hC : RateContour a R C) {d : ℕ} {f g : Symbol d}
    (hf : Holomorphic R f) (hg : Holomorphic R g) (x y : Index d) :
    compose (block a C f) (block a C g) x y = block a C (fun z => f z * g z) x y := by
  let s := Finset.range (y.1 + 1)
  have htrace : C.trace ⊆ halfPlane R := fun _ hz => hC.1 (Or.inl hz)
  have hz (z : Index d) (hz : z ∉ s.product Finset.univ) :
      block a C f x z * block a C g z y = 0 := by
    have hy : y.1 < z.1 := by
      by_contra hn
      apply hz
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩
    have hg0 : block a C g z y = 0 := toeplitz_eq_zero_of_lt hC (hg z.2 y.2) hy
    rw [hg0, mul_zero]
  rw [compose, tsum_eq_sum hz]
  change (∑ z ∈ s ×ˢ (Finset.univ : Finset (Fin d)),
    block a C f x z * block a C g z y) = _
  rw [Finset.sum_product, Finset.sum_comm]
  have he (i : Fin d) :
      (∑ k ∈ s, block a C f x (k,i) * block a C g (k,i) y) =
        toeplitz a C (fun z => f z x.2 i * g z i y.2) x.1 y.1 := by
    rw [← lemma34 a R C hR hC _ _ (hf x.2 i) (hg i y.2)]
    symm
    exact tsum_eq_sum (s := s) (fun k hk => hz (k,i) (fun h => hk (Finset.mem_product.mp h).1))
  simp_rw [he]
  unfold block
  simp only [Matrix.mul_apply]
  exact (toeplitz_sum hC Finset.univ (fun i z => f z x.2 i * g z i y.2)
    (fun i _ => ((hf x.2 i).mul (hg i y.2)).continuousOn.mono htrace) x.1 y.1).symm

/-- Equation (128) in the source's flattened coordinates. -/
theorem flat_compose {a : Rates} {R : ℝ} {C : Contour} (hR : a.spread < R)
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f g : Symbol d}
    (hf : Holomorphic R f) (hg : Holomorphic R g) (x y : ℕ) :
    compose (flat a C f) (flat a C g) x y = flat a C (fun z => f z * g z) x y := by
  let e := Nat.divModEquiv d
  let F (z : Index d) := block a C f (e x) z * block a C g z (e y)
  exact (e.tsum_eq F).trans (block_compose hR hC hf hg _ _)

end InhomogeneousModels.BlockToeplitz
