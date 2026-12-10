module

public import DetStructures.Intertwining.CauchyBinet

/-! Signed Cauchy–Binet over increasing natural tuples. Entrywise unordered
sums give absolute convergence of the ordered minor products. The separate
cutoff identity requires only convergence along the natural initial segments. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
open Filter
open scoped BigOperators Topology

namespace KM.SignedCountableCauchyBinet
open DetStructures.KM.CountableCauchyBinet (Ordered box box_tendsto sum_box liftIncreasing)

def minorProduct {n : ℕ} (A : Matrix (Fin n) ℕ ℝ) (B : Matrix ℕ (Fin n) ℝ)
    (x : Ordered n) : ℝ :=
  (Matrix.of fun i j => A i (x.val j)).det *
    (Matrix.of fun i j => B (x.val i) j).det

/-- The sum over a finite natural box is the ordinary finite Cauchy–Binet
determinant. The ordering of both minors uses the same inclusion of the box. -/
theorem sum_box_minorProduct {n : ℕ} (A : Matrix (Fin n) ℕ ℝ) (B : Matrix ℕ (Fin n) ℝ)
    (b : ℕ) :
    (∑ x ∈ box n b, minorProduct A B x) =
      (Matrix.of fun i j => ∑ k ∈ Finset.range b, A i k * B k j).det := by
  rw [sum_box]
  have h := DetStructures.KM.FiniteCauchyBinet.determinant_comp
    (Matrix.of fun (i : Fin n) (k : Fin b) => A i k.val)
    (Matrix.of fun (k : Fin b) (j : Fin n) => B k.val j)
  calc
    _ = (Matrix.of fun i j => ∑ k : Fin b, A i k.val * B k.val j).det := by
      simpa only [minorProduct, liftIncreasing, Matrix.of_apply] using h.symm
    _ = _ := by
      congr 1
      ext i j
      exact Fin.sum_univ_eq_sum_range (fun k => A i k * B k j) b

/-- A cutoff formula for conditionally convergent entries as well. The
conclusion is a limit of natural boxes in the ordered chamber. -/
theorem tendsto_box_minorProduct {n : ℕ} (A : Matrix (Fin n) ℕ ℝ) (B : Matrix ℕ (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hentry : ∀ i j, Tendsto (fun b : ℕ => ∑ k ∈ Finset.range b, A i k * B k j)
      atTop (𝓝 (C i j))) :
    Tendsto (fun b : ℕ => ∑ x ∈ box n b, minorProduct A B x) atTop (𝓝 C.det) := by
  let D (b : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k ∈ Finset.range b, A i k * B k j
  have hD : Tendsto D atTop (𝓝 C) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hentry i j
  have hdet : Tendsto (fun b => (D b).det) atTop (𝓝 C.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hD
  apply hdet.congr
  intro b
  exact (sum_box_minorProduct A B b).symm

/-- Products of separately summable nonnegative functions are summable
over ordered tuples. Each finite tuple family embeds into a finite
product of the coordinate value sets. -/
private theorem summable_ordered_products {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i k, 0 ≤ f i k) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : Ordered n => ∏ i, f i (x.val i)) := by
  refine summable_of_sum_le (c := ∏ i, ∑' k, f i k)
    (fun x => Finset.prod_nonneg fun i _ => hf i (x.val i)) ?_
  intro s
  let e : Ordered n ↪ (Fin n → ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  let T (i : Fin n) : Finset ℕ := s.image fun x => x.val i
  have hsub : s.map e ⊆ Fintype.piFinset T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  calc
    _ = ∑ y ∈ s.map e, ∏ i, f i (y i) := (Finset.sum_map s e _).symm
    _ ≤ ∑ y ∈ Fintype.piFinset T, ∏ i, f i (y i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun y _ _ => Finset.prod_nonneg fun i _ => hf i (y i))
    _ = ∏ i, ∑ k ∈ T i, f i k := (Finset.prod_univ_sum T f).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => hf i k)
      (fun i _ => (hs i).sum_le_tsum _ (fun k _ => hf i k))

private theorem abs_det_le_leibniz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, |M (σ i) i| := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, Finset.abs_prod]

/-- The determinant products are absolutely summable. In the Leibniz
bound, transpose the second minor so both factors share the intermediate
coordinate at each position. Every resulting product has a summable
one-dimensional factor for each position. -/
theorem summable_abs_minorProduct {n : ℕ} (A : Matrix (Fin n) ℕ ℝ)
    (B : Matrix ℕ (Fin n) ℝ) (hentry : ∀ i j, Summable (fun k => A i k * B k j)) :
    Summable (fun x : Ordered n => |minorProduct A B x|) := by
  let H (x : Ordered n) :=
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ∏ i, |A (σ i) (x.val i) * B (x.val i) (τ i)|
  have hH : Summable H := by
    apply summable_sum
    intro σ _
    apply summable_sum
    intro τ _
    exact summable_ordered_products (fun i k => |A (σ i) k * B k (τ i)|)
      (fun _ _ => abs_nonneg _) (fun i => (hentry (σ i) (τ i)).abs)
  refine Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_) hH
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i (x.val j)
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B (x.val i) j
  change |L.det * R.det| ≤ H x
  rw [abs_mul, ← Matrix.det_transpose R]
  calc
    _ ≤ (∑ σ : Equiv.Perm (Fin n), ∏ i, |L (σ i) i|) *
        (∑ τ : Equiv.Perm (Fin n), ∏ i, |R.transpose (τ i) i|) :=
      mul_le_mul (abs_det_le_leibniz L) (abs_det_le_leibniz R.transpose) (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (abs_mul _ _).symm

/-- Absolute entry sums determine the unordered sum of the signed ordered
minor products, without any sign hypothesis on the minors. -/
theorem determinant_comp {n : ℕ} (A : Matrix (Fin n) ℕ ℝ) (B : Matrix ℕ (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hentry : ∀ i j, HasSum (fun k => A i k * B k j) (C i j)) :
    HasSum (minorProduct A B) C.det := by
  have hs := (summable_abs_minorProduct A B (fun i j => (hentry i j).summable)).of_abs
  have he := tendsto_nhds_unique (hs.hasSum.comp (box_tendsto n))
    (tendsto_box_minorProduct A B C (fun i j => (hentry i j).tendsto_sum_nat))
  exact he ▸ hs.hasSum

#print axioms sum_box_minorProduct
#print axioms tendsto_box_minorProduct
#print axioms summable_abs_minorProduct
#print axioms determinant_comp

end KM.SignedCountableCauchyBinet
