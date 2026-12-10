module

public import InhomogeneousModels.AztecShuffleRelation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite weighted Propp transport from explicit local encodings.
The only graph obligation is unweighted support closure and uniqueness
of the two finite cover encodings; no weighted identity is assumed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle

/-- Concrete geometry obligations for a finite collection of square moves.
Every independently chosen legal local output must encode exactly one
cover on the other graph, in both directions. -/
structure ShuffleGeometry (A B Q : Type*) where
  old : A → Q → LocalState
  new : B → Q → LocalState
  old_injective : Function.Injective old
  new_injective : Function.Injective new
  forward_closed : ∀ a v, (∀ q, Related (old a q) (v q)) → ∃ b, new b = v
  backward_closed : ∀ b u, (∀ q, Related (u q) (new b q)) → ∃ a, old a = u

variable {A B Q : Type*} [Fintype A] [Fintype B] [Fintype Q]

def transport (G : ShuffleGeometry A B Q) (w : Q → CellWeight) (a : A) (b : B) : ℝ :=
  ∏ q, localKernel (w q) (G.old a q) (G.new b q)

def reverseTransport (G : ShuffleGeometry A B Q) (w : Q → CellWeight) (b : B) (a : A) : ℝ :=
  ∏ q, localKernel (renew (w q)) (G.new b q) (G.old a q)

def oldWeight (G : ShuffleGeometry A B Q) (w : Q → CellWeight) (a : A) : ℝ :=
  ∏ q, localWeight (renew (w q)) (G.old a q)

def newWeight (G : ShuffleGeometry A B Q) (w : Q → CellWeight) (b : B) : ℝ :=
  ∏ q, localWeight (w q) (G.new b q)

def factorProduct (w : Q → CellWeight) : ℝ := ∏ q, cellFactor (w q)

private theorem sum_comp_of_support {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X → Y) (he : Function.Injective e) (f : Y → ℝ)
    (hs : ∀ y, f y ≠ 0 → ∃ x, e x = y) : (∑ x, f (e x)) = ∑ y, f y := by
  classical
  rw [← Finset.sum_image (fun x _ z _ hxz => he hxz)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  by_contra hf
  obtain ⟨x,hx⟩ := hs y hf
  exact hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,hx⟩)

theorem transport_nonneg (G : ShuffleGeometry A B Q) (w : Q → CellWeight)
    (hw : ∀ q s, 0 < w q s) (a : A) (b : B) : 0 ≤ transport G w a b :=
  Finset.prod_nonneg (fun q _ => localKernel_nonneg (w q) (hw q) _ _)

theorem transport_row_sum (G : ShuffleGeometry A B Q) (w : Q → CellWeight)
    (hw : ∀ q s, 0 < w q s) (a : A) : (∑ b, transport G w a b) = 1 := by
  have hs : ∀ v : Q → LocalState,
      (∏ q, localKernel (w q) (G.old a q) (v q)) ≠ 0 → ∃ b, G.new b = v := by
    intro v hv
    apply G.forward_closed a v
    intro q
    apply (localKernel_ne_zero_iff (w q) (hw q) _ _).mp
    exact (Finset.prod_ne_zero_iff.mp hv) q (Finset.mem_univ q)
  change (∑ b, ∏ q, localKernel (w q) (G.old a q) (G.new b q)) = 1
  rw [sum_comp_of_support G.new G.new_injective _ hs,← Fintype.prod_sum]
  simp_rw [localKernel_row_sum _ (hw _)]
  simp

theorem reverseTransport_row_sum (G : ShuffleGeometry A B Q) (w : Q → CellWeight)
    (hw : ∀ q s, 0 < w q s) (b : B) : (∑ a, reverseTransport G w b a) = 1 := by
  have hs : ∀ u : Q → LocalState,
      (∏ q, localKernel (renew (w q)) (G.new b q) (u q)) ≠ 0 → ∃ a, G.old a = u := by
    intro u hu
    apply G.backward_closed b u
    intro q
    apply related_symm
    apply (localKernel_ne_zero_iff (renew (w q)) (renew_pos (w q) (hw q)) _ _).mp
    exact (Finset.prod_ne_zero_iff.mp hu) q (Finset.mem_univ q)
  change (∑ a, ∏ q, localKernel (renew (w q)) (G.new b q) (G.old a q)) = 1
  rw [sum_comp_of_support G.old G.old_injective _ hs,← Fintype.prod_sum]
  simp_rw [localKernel_row_sum _ (renew_pos (w _) (hw _))]
  simp

theorem global_weight_balance (G : ShuffleGeometry A B Q) (w : Q → CellWeight)
    (hw : ∀ q s, 0 < w q s) (a : A) (b : B) :
    oldWeight G w a * transport G w a b =
      (newWeight G w b / factorProduct w) * reverseTransport G w b a := by
  calc
    _ = ∏ q, localWeight (renew (w q)) (G.old a q) *
        localKernel (w q) (G.old a q) (G.new b q) := by
      rw [Finset.prod_mul_distrib]
      rfl
    _ = ∏ q, (localWeight (w q) (G.new b q) / cellFactor (w q)) *
        localKernel (renew (w q)) (G.new b q) (G.old a q) :=
      Finset.prod_congr rfl (fun q _ => local_weight_balance (w q) (hw q) _ _)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_div_distrib]; rfl

/-- Exact unnormalized finite transport: the entire nontrivial weighted
calculation is discharged by the proved local square balance. -/
theorem unnormalized_transport (G : ShuffleGeometry A B Q) (w : Q → CellWeight)
    (hw : ∀ q s, 0 < w q s) (b : B) :
    (∑ a, oldWeight G w a * transport G w a b) = newWeight G w b / factorProduct w := by
  simp_rw [global_weight_balance G w hw]
  rw [← Finset.mul_sum,reverseTransport_row_sum G w hw,mul_one]

theorem partition_transport (G : ShuffleGeometry A B Q) (w : Q → CellWeight)
    (hw : ∀ q s, 0 < w q s) :
    (∑ a, oldWeight G w a) = (∑ b, newWeight G w b) / factorProduct w := by
  calc
    _ = ∑ a, oldWeight G w a * (∑ b, transport G w a b) := by
      simp_rw [transport_row_sum G w hw,mul_one]
    _ = ∑ b, ∑ a, oldWeight G w a * transport G w a b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ b, newWeight G w b / factorProduct w := by
      simp_rw [unnormalized_transport G w hw]
    _ = _ := by rw [Finset.sum_div]

/-- The normalized finite weighted transport adapter. The input is the
explicit unweighted geometry witness, not a claimed Gibbs preservation law. -/
theorem normalized_transport (G : ShuffleGeometry A B Q) (w : Q → CellWeight)
    (hw : ∀ q s, 0 < w q s) (b : B) :
    (∑ a, (oldWeight G w a / ∑ a', oldWeight G w a') * transport G w a b) =
      newWeight G w b / ∑ b', newWeight G w b' := by
  have hfactor : factorProduct w ≠ 0 :=
    (Finset.prod_pos (fun q _ => cellFactor_pos (w q) (hw q))).ne'
  calc
    _ = (∑ a, oldWeight G w a * transport G w a b) / (∑ a', oldWeight G w a') := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    _ = (newWeight G w b / factorProduct w) /
        ((∑ b',newWeight G w b') / factorProduct w) := by
      rw [unnormalized_transport G w hw,partition_transport G w hw]
    _ = _ := by rw [div_div_div_cancel_right₀ hfactor]

end InhomogeneousModels.AztecShuffle
