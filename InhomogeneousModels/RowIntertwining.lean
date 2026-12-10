module

public import InhomogeneousModels.RowDeterminant
public import InhomogeneousModels.ScalarRelations
public import DetStructures.Intertwining.CauchyBinet
public import DetStructures.EynardMehta.Bordered

@[expose] public section

open Set Filter
open scoped BigOperators Topology

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-! The complex version of the signed countable Cauchy–Binet input.
The proof adapts `KM.SignedCountableCauchyBinet.determinant_comp`
to complex entries, using finite Cauchy–Binet and explicit absolute entry sums. -/
namespace ComplexCauchyBinet

open DetStructures.KM.CountableCauchyBinet (Ordered box box_tendsto liftIncreasing)

def minorProduct {n : ℕ} (A : Matrix (Fin n) ℕ ℂ) (B : Matrix ℕ (Fin n) ℂ)
    (x : Ordered n) : ℂ :=
  (Matrix.of fun i j => A i (x.val j)).det *
    (Matrix.of fun i j => B (x.val i) j).det

theorem sum_box_minorProduct {n : ℕ} (A : Matrix (Fin n) ℕ ℂ)
    (B : Matrix ℕ (Fin n) ℂ) (b : ℕ) :
    (∑ x ∈ box n b, minorProduct A B x) =
      (Matrix.of fun i j => ∑ k ∈ Finset.range b, A i k * B k j).det := by
  rw [show (∑ x ∈ box n b, minorProduct A B x) =
      ∑ y : DetStructures.KM.FiniteCauchyBinet.Increasing n b,
        minorProduct A B (liftIncreasing y) from
    Finset.sum_image (fun _ _ _ _ h => DetStructures.KM.CountableCauchyBinet.liftIncreasing_injective h)]
  have h := DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp
    (fun (i : Fin n) (k : Fin b) => A i k.val)
    (fun (k : Fin b) (j : Fin n) => B k.val j)
  calc
    _ = (Matrix.of fun i j => ∑ k : Fin b, A i k.val * B k.val j).det := by
      simpa only [minorProduct, liftIncreasing, Matrix.of_apply] using h.symm
    _ = _ := by
      congr 1
      ext i j
      exact Fin.sum_univ_eq_sum_range (fun k => A i k * B k j) b

theorem summable_ordered_products {n : ℕ} (f : Fin n → ℕ → ℝ)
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

theorem norm_det_le_leibniz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, ‖M (σ i) i‖ := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]

/-- Absolute entry sums dominate the two determinant expansions. -/
theorem summable_norm_minorProduct {n : ℕ} (A : Matrix (Fin n) ℕ ℂ)
    (B : Matrix ℕ (Fin n) ℂ)
    (hentry : ∀ i j, Summable (fun k => ‖A i k * B k j‖)) :
    Summable (fun x : Ordered n => ‖minorProduct A B x‖) := by
  let H (x : Ordered n) :=
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ∏ i, ‖A (σ i) (x.val i) * B (x.val i) (τ i)‖
  have hH : Summable H := by
    apply summable_sum
    intro σ _
    apply summable_sum
    intro τ _
    exact summable_ordered_products (fun i k => ‖A (σ i) k * B k (τ i)‖)
      (fun _ _ => norm_nonneg _) (fun i => hentry (σ i) (τ i))
  refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) hH
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => A i (x.val j)
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => B (x.val i) j
  change ‖L.det * R.det‖ ≤ H x
  rw [norm_mul, ← Matrix.det_transpose R]
  calc
    _ ≤ (∑ σ : Equiv.Perm (Fin n), ∏ i, ‖L (σ i) i‖) *
        (∑ τ : Equiv.Perm (Fin n), ∏ i, ‖R.transpose (τ i) i‖) :=
      mul_le_mul (norm_det_le_leibniz L) (norm_det_le_leibniz R.transpose) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (norm_mul _ _).symm

/-- Countable Cauchy–Binet with complex entries and an unordered, absolutely
convergent sum over the strict half-line chamber. -/
theorem determinant_comp {n : ℕ} (A : Matrix (Fin n) ℕ ℂ)
    (B : Matrix ℕ (Fin n) ℂ) (C : Matrix (Fin n) (Fin n) ℂ)
    (hentry : ∀ i j, HasSum (fun k => A i k * B k j) (C i j))
    (hnorm : ∀ i j, Summable (fun k => ‖A i k * B k j‖)) :
    HasSum (minorProduct A B) C.det := by
  have hs := (summable_norm_minorProduct A B hnorm).of_norm
  let D (b : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => ∑ k ∈ Finset.range b, A i k * B k j
  have hD : Tendsto D atTop (𝓝 C) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hentry i j).tendsto_sum_nat
  have hdet : Tendsto (fun b => (D b).det) atTop (𝓝 C.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hD
  have hlim : Tendsto (fun b => ∑ x ∈ box n b, minorProduct A B x) atTop (𝓝 C.det) :=
    hdet.congr (fun b => (sum_box_minorProduct A B b).symm)
  have he := tendsto_nhds_unique (hs.hasSum.comp (box_tendsto n)) hlim
  exact he ▸ hs.hasSum

end ComplexCauchyBinet

/-- The two scalar convolutions in (55), using the source's transposed link. -/
def phiTail (a : Rates) (C : Contour) (f : ℂ → ℂ) (y x : ℕ) : ℂ :=
  ∑' z, toeplitz a C f y z * phi a (some x) z

def phiHead (a : Rates) (C : Contour) (f : ℂ → ℂ) (y x : ℕ) : ℂ :=
  ∑' z, phi a (some z) y * toeplitz a C f z x

/-- The final column is the virtual particle in the two bordered determinants
in the proof of (54). -/
def rowBorder {n : ℕ} (K : ℕ → ℕ → ℂ) (y : W (n + 1)) (x : W n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if h : j.val < n then K (y.val i) (x.val ⟨j.val,h⟩) else 1

private theorem phi_norm_le (a : Rates) (x z : ℕ) :
    ‖phi a (some x) z‖ ≤ ‖(a.atSite x : ℂ)⁻¹‖ := by
  change ‖if x < z then -(a.atSite x : ℂ)⁻¹ else 0‖ ≤ ‖(a.atSite x : ℂ)⁻¹‖
  split_ifs <;> simp

/-- The first Cauchy–Binet step in the proof of Theorem 4.6. The row sum
becomes the final virtual column. -/
theorem rowMinor_link_hasSum {a : Rates} {C : Contour} {f : ℂ → ℂ}
    (hnorm : ∀ u, Summable (fun v => ‖toeplitz a C f u v‖))
    (hsum : ∀ u, HasSum (toeplitz a C f u) 1)
    {n : ℕ} (y : W (n + 1)) (x : W n) :
    HasSum (fun z : W (n + 1) => rowMinor a C f y z * phiDet a x.val z.val)
      (rowBorder (phiTail a C f) y x).det := by
  let A : Matrix (Fin (n + 1)) ℕ ℂ := fun i k => toeplitz a C f (y.val i) k
  let B : Matrix ℕ (Fin (n + 1)) ℂ :=
    fun k j => phi a (if h : j.val < n then some (x.val ⟨j.val,h⟩) else none) k
  have habs : ∀ i j, Summable (fun k => ‖A i k * B k j‖) := by
    intro i j
    by_cases hj : j.val < n
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => ?_) ((hnorm (y.val i)).mul_right ‖(a.atSite (x.val ⟨j.val,hj⟩) : ℂ)⁻¹‖)
      dsimp [A, B]
      rw [dite_eq_left hj, norm_mul]
      exact mul_le_mul_of_nonneg_left (phi_norm_le _ _ _) (norm_nonneg _)
    · simpa only [A, B, dite_eq_right hj, phi, mul_one] using hnorm (y.val i)
  have hentry : ∀ i j, HasSum (fun k => A i k * B k j)
      (rowBorder (phiTail a C f) y x i j) := by
    intro i j
    by_cases hj : j.val < n
    · simpa only [A, B, rowBorder, dite_eq_left hj, phiTail] using (habs i j).of_norm.hasSum
    · simpa only [A, B, rowBorder, dite_eq_right hj, phi, mul_one] using hsum (y.val i)
  have h := ComplexCauchyBinet.determinant_comp A B (rowBorder (phiTail a C f) y x) hentry habs
  convert h using 1
  funext z
  unfold ComplexCauchyBinet.minorProduct rowMinor phiDet
  congr 1
  exact (Matrix.det_transpose (fun i j : Fin (n + 1) =>
    phi a (if h : i.val < n then some (x.val ⟨i.val,h⟩) else none) (z.val j))).symm

private theorem link_eq_zero_of_large (a : Rates) {n M : ℕ}
    (y : W (n + 1)) (hy : ∀ j, y.val j < M) (z : W n)
    (hz : ¬ ∀ i, z.val i < M) : phiDet a z.val y.val = 0 := by
  rw [lemma43]
  apply ite_eq_right
  intro hi
  apply hz
  intro i
  exact (hi i).2.trans (hy i.succ)

/-- The finite Cauchy–Binet step after expansion at the virtual row, on the
right-hand side of (54). -/
theorem link_rowMinor_eq_border (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {n : ℕ} (y : W (n + 1)) (x : W n) :
    (∑' z : W n, phiDet a z.val y.val * rowMinor a C f z x) =
      (rowBorder (phiHead a C f) y x).det := by
  let M := (∑ j : Fin (n + 1), y.val j) + 1
  have hy : ∀ j, y.val j < M := by
    intro j
    exact Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hs : Function.support (fun z : W n => phiDet a z.val y.val * rowMinor a C f z x) ⊆
      Set.range (@liftFiniteRow n M) := by
    intro z hz
    have hz' : ∀ i, z.val i < M := by
      by_contra hn
      exact hz (by change phiDet a z.val y.val * rowMinor a C f z x = 0
                   rw [link_eq_zero_of_large a y hy z hn, zero_mul])
    let w : DetStructures.KM.FiniteCauchyBinet.Increasing n M :=
      ⟨fun i => ⟨z.val i,hz' i⟩, fun _ _ hij => z.property hij⟩
    exact ⟨w, Subtype.ext rfl⟩
  rw [← liftFiniteRow_injective.tsum_eq hs, tsum_fintype]
  let A : Matrix (Fin n) (Fin M) ℂ := fun i k => toeplitz a C f k.val (x.val i)
  let B : Matrix (Fin M) (Fin (n + 1)) ℂ := fun k j => phi a (some k.val) (y.val j)
  have hcb := DetStructures.EynardMehta.bordered_cauchyBinet A B (fun _ => (1 : ℂ))
  have hterms :
      (∑ z : DetStructures.KM.FiniteCauchyBinet.Increasing n M,
        phiDet a (liftFiniteRow z).val y.val * rowMinor a C f (liftFiniteRow z) x) =
      ∑ z : DetStructures.KM.FiniteCauchyBinet.Increasing n M,
        (A.submatrix id z.val).det *
          (DetStructures.EynardMehta.borderRow (B.submatrix z.val id) (fun _ => 1)).det := by
    apply Finset.sum_congr rfl
    intro z _
    have hminor : rowMinor a C f (liftFiniteRow z) x = (A.submatrix id z.val).det := by
      exact Matrix.det_transpose (A.submatrix id z.val)
    have hlink : phiDet a (liftFiniteRow z).val y.val =
        (DetStructures.EynardMehta.borderRow (B.submatrix z.val id) (fun _ => 1)).det := by
      unfold phiDet
      congr 1
      ext i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [DetStructures.EynardMehta.borderRow, phi]
      · simp [DetStructures.EynardMehta.borderRow, B, liftFiniteRow]
        rfl
    rw [hminor, hlink, mul_comm]
  rw [hterms, hcb, ← Matrix.det_transpose]
  congr 1
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [DetStructures.EynardMehta.borderRow, rowBorder]
  · simp only [Matrix.transpose_apply, DetStructures.EynardMehta.borderRow_castSucc,
      Matrix.mul_apply, rowBorder, Fin.val_castSucc, j.isLt, ↓reduceDIte]
    change (∑ k : Fin M, toeplitz a C f k.val (x.val j) * phi a (some k.val) (y.val i)) =
      phiHead a C f (y.val i) (x.val j)
    rw [phiHead, tsum_eq_sum (s := Finset.range M) ?_]
    · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        toeplitz a C f k (x.val j) * phi a (some k) (y.val i)) M]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro k hk
      have hky : ¬ k < y.val i := not_lt.mpr ((hy i).le.trans (Nat.le_of_not_gt (Finset.mem_range.not.mp hk)))
      simp [phi, hky]

/-- Subtracting the scalar boundary term in (55) from every actual column
leaves the bordered determinant unchanged. -/
theorem rowBorder_eq_of_commutator {a : Rates} {C : Contour} {f : ℂ → ℂ}
    (hcomm : ∀ y x, phiHead a C f y x = phiTail a C f y x - phiTail a C f 0 x)
    {n : ℕ} (y : W (n + 1)) (x : W n) :
    (rowBorder (phiTail a C f) y x).det = (rowBorder (phiHead a C f) y x).det := by
  rw [← Matrix.det_transpose (rowBorder (phiTail a C f) y x),
    ← Matrix.det_transpose (rowBorder (phiHead a C f) y x)]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun j => if h : j.val < n then phiTail a C f 0 (x.val ⟨j.val,h⟩) else 0) (Fin.last n)
  · simp
  · intro j i
    by_cases hj : j.val < n
    · simp only [rowBorder, Matrix.transpose_apply, hj, ↓reduceDIte, Fin.val_last,
        lt_self_iff_false, mul_one]
      rw [hcomm]
      ring
    · simp [rowBorder, hj]

/-- Theorem 4.6 assembled from the paper's two bordered determinant
computations and the scalar identity (55). -/
theorem theorem46_of_scalar {a : Rates} {C : Contour} {f : ℂ → ℂ}
    (hnorm : ∀ u, Summable (fun v => ‖toeplitz a C f u v‖))
    (hsum : ∀ u, HasSum (toeplitz a C f u) 1)
    (hcomm : ∀ y x, phiHead a C f y x = phiTail a C f y x - phiTail a C f 0 x)
    {n : ℕ} (y : W (n + 1)) (x : W n) :
    (∑' z : W (n + 1), rowMinor a C f y z * phiDet a x.val z.val) =
      ∑' z : W n, phiDet a z.val y.val * rowMinor a C f z x := by
  rw [(rowMinor_link_hasSum hnorm hsum y x).tsum_eq,
    link_rowMinor_eq_border, rowBorder_eq_of_commutator hcomm]

/-- Theorem 4.6, equation (54), for every holomorphic scalar symbol with
unit value at zero. Both sums use the original weighted interlacing link. -/
theorem theorem46 {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1)
    {n : ℕ} (y : W (n + 1)) (x : W n) :
    (∑' z : W (n + 1), rowMinor a C f y z * phiDet a x.val z.val) =
      ∑' z : W n, phiDet a z.val y.val * rowMinor a C f z x := by
  apply theorem46_of_scalar (fun u => (lemma35 hR hC hf u).1)
    (fun u => hfzero ▸ (lemma35 hR hC hf u).2)
  intro y x
  exact toeplitz_phi_commutator hR hC hf x y

end InhomogeneousModels
