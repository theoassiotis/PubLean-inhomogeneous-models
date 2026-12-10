module

public import InhomogeneousModels.RowIntertwining

@[expose] public section

open Set Filter
open scoped BigOperators Topology

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- The finite set of rows interlacing below an upper row. The cutoff is
only an enumeration device, since every coordinate is below an upper site. -/
def interlacingRows {n : ℕ} (y : W (n + 1)) : Finset (W n) :=
  (Finset.univ.image (@liftFiniteRow n ((∑ j : Fin (n + 1), y.val j) + 1))).filter
    (fun x => Interlaces x.val y.val)

@[simp] theorem mem_interlacingRows {n : ℕ} (y : W (n + 1)) (x : W n) :
    x ∈ interlacingRows y ↔ Interlaces x.val y.val := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_,h⟩
    have hx : ∀ i, x.val i < (∑ j : Fin (n + 1), y.val j) + 1 := by
      intro i
      exact (h i).2.trans_le (Nat.le_succ_of_le
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.succ)))
    let z : DetStructures.KM.FiniteCauchyBinet.Increasing n ((∑ j : Fin (n + 1), y.val j) + 1) :=
      ⟨fun i => ⟨x.val i,hx i⟩, fun _ _ hij => x.property hij⟩
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,Subtype.ext rfl⟩

/-- The unnormalised positive link in (51). -/
def weightedLink (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) : ℝ :=
  if Interlaces x.val y.val then ∏ i, (a.atSite (x.val i))⁻¹ else 0

theorem phiDet_eq_weightedLink (a : Rates) {n : ℕ} (x : W n) (y : W (n + 1)) :
    phiDet a x.val y.val = (weightedLink a y x : ℂ) := by
  rw [lemma43]
  unfold weightedLink
  split_ifs <;> push_cast <;> rfl

theorem weightedLink_nonneg (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) :
    0 ≤ weightedLink a y x := by
  unfold weightedLink
  split_ifs
  · exact (Finset.prod_pos (fun i _ => inv_pos.mpr (a.atSite_pos _))).le
  · exact le_rfl

theorem weightedLink_pos_iff (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) :
    0 < weightedLink a y x ↔ Interlaces x.val y.val := by
  unfold weightedLink
  split_ifs with h
  · exact iff_of_true (Finset.prod_pos (fun i _ => inv_pos.mpr (a.atSite_pos _))) h
  · simp [h]

/-- Definition 4.7. The empty row extends the recursion with value one, so
the one-particle value is the source's h₁=1. -/
def rowH (a : Rates) : (n : ℕ) → W n → ℝ
  | 0, _ => 1
  | n + 1, y => ∑ x ∈ interlacingRows y,
      (∏ i, (a.atSite (x.val i))⁻¹) * rowH a n x

@[simp] theorem rowH_zero (a : Rates) (x : W 0) : rowH a 0 x = 1 := rfl

theorem rowH_succ (a : Rates) {n : ℕ} (y : W (n + 1)) :
    rowH a (n + 1) y = ∑ x ∈ interlacingRows y,
      (∏ i, (a.atSite (x.val i))⁻¹) * rowH a n x := rfl

@[simp] theorem rowH_one (a : Rates) (y : W 1) : rowH a 1 y = 1 := by
  have hset : interlacingRows y = {packedRow 0} := by
    ext x
    simp only [mem_interlacingRows, Finset.mem_singleton]
    constructor
    · intro _
      exact Subsingleton.elim _ _
    · intro _ i
      exact Fin.elim0 i
  rw [rowH_succ, hset]
  simp

/-- Every upper row has the interlacing row obtained by deleting its last site. -/
def prefixRow {n : ℕ} (y : W (n + 1)) : W n :=
  ⟨fun i => y.val i.castSucc, y.property.comp Fin.strictMono_castSucc⟩

theorem prefixRow_interlaces {n : ℕ} (y : W (n + 1)) :
    Interlaces (prefixRow y).val y.val :=
  fun i => ⟨le_rfl,y.property (Fin.castSucc_lt_succ (i := i))⟩

theorem rowH_pos (a : Rates) {n : ℕ} (y : W n) : 0 < rowH a n y := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [rowH_succ]
    apply Finset.sum_pos'
    · intro x _
      exact mul_nonneg (Finset.prod_nonneg (fun i _ => (inv_pos.mpr (a.atSite_pos _)).le)) (ih x).le
    · refine ⟨prefixRow y,(mem_interlacingRows _ _).mpr (prefixRow_interlaces y),?_⟩
      exact mul_pos (Finset.prod_pos (fun i _ => inv_pos.mpr (a.atSite_pos _))) (ih _)

theorem weightedLink_tsum_eq_sum (a : Rates) {n : ℕ} (y : W (n + 1)) (g : W n → ℂ) :
    (∑' x : W n, (weightedLink a y x : ℂ) * g x) =
      ∑ x ∈ interlacingRows y, (weightedLink a y x : ℂ) * g x := by
  apply tsum_eq_sum
  intro x hx
  have hn := (mem_interlacingRows y x).not.mp hx
  simp [weightedLink,hn]

/-- Definition 4.7 as an unordered kernel composition. Finite link support
makes this formulation independent of any convergence hypothesis. -/
theorem rowH_recursion (a : Rates) {n : ℕ} (y : W (n + 1)) :
    (rowH a (n + 1) y : ℂ) = ∑' x : W n, phiDet a x.val y.val * (rowH a n x : ℂ) := by
  simp_rw [phiDet_eq_weightedLink]
  rw [weightedLink_tsum_eq_sum, rowH_succ]
  push_cast
  apply Finset.sum_congr rfl
  intro x hx
  rw [weightedLink,ite_eq_left ((mem_interlacingRows _ _).mp hx)]
  push_cast
  rfl

/-- The triangular degree of the weighted tower in Definition 4.7. -/
def rowDegree (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, k

@[simp] theorem rowDegree_zero : rowDegree 0 = 0 := by simp [rowDegree]

theorem rowDegree_succ (n : ℕ) : rowDegree (n + 1) = rowDegree n + n := by
  simp [rowDegree,Finset.sum_range_succ]

theorem interlacingRows_card_le {n M : ℕ} (y : W (n + 1))
    (hy : ∀ i, y.val i ≤ M) : (interlacingRows y).card ≤ (M + 1) ^ n := by
  let e : {x // x ∈ interlacingRows y} → (Fin n → Fin (M + 1)) :=
    fun x i => ⟨x.val.val i,
      ((mem_interlacingRows y x.val).mp x.property i).2.trans_le ((hy i.succ).trans (Nat.le_succ M))⟩
  have he : Function.Injective e := by
    intro x w h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg (fun u => (u i).val) h
  have hc := Fintype.card_le_of_injective e he
  simpa using hc

/-- The tower grows polynomially in the largest upper coordinate. This bound
supplies absolute convergence before using the harmonicity recursion. -/
theorem rowH_le (a : Rates) {n M : ℕ} (y : W n) (hy : ∀ i, y.val i ≤ M) :
    rowH a n y ≤ ((M + 1 : ℝ) * a.lower⁻¹) ^ rowDegree n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let B : ℝ := (M + 1 : ℝ) * a.lower⁻¹
    have hB : 0 ≤ B := mul_nonneg (by positivity) (inv_nonneg.mpr a.lowerPositive.le)
    have hinv : ∀ k, (a.atSite k)⁻¹ ≤ a.lower⁻¹ :=
      fun k => inv_anti₀ a.lowerPositive (a.lower_le k)
    have hproduct (x : W n) : (∏ i, (a.atSite (x.val i))⁻¹) ≤ a.lower⁻¹ ^ n := by
      calc
        _ ≤ ∏ _i : Fin n, a.lower⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => (inv_pos.mpr (a.atSite_pos _)).le)
            (fun _ _ => hinv _)
        _ = _ := by simp
    have hsum : rowH a (n + 1) y ≤
        ((interlacingRows y).card : ℝ) * (a.lower⁻¹ ^ n * B ^ rowDegree n) := by
      rw [rowH_succ, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro x hx
      have hxM : ∀ i, x.val i ≤ M := fun i =>
        ((mem_interlacingRows y x).mp hx i).2.le.trans (hy i.succ)
      exact mul_le_mul (hproduct x) (ih x hxM) (rowH_pos a x).le
        (pow_nonneg (inv_nonneg.mpr a.lowerPositive.le) n)
    calc
      rowH a (n + 1) y ≤ ((interlacingRows y).card : ℝ) *
          (a.lower⁻¹ ^ n * B ^ rowDegree n) := hsum
      _ ≤ ((M + 1 : ℝ) ^ n) * (a.lower⁻¹ ^ n * B ^ rowDegree n) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast interlacingRows_card_le y hy
        · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr a.lowerPositive.le) _)
            (pow_nonneg hB _)
      _ = B ^ rowDegree (n + 1) := by
        simp only [B,rowDegree_succ,pow_add,mul_pow]
        ring

/-- The normalized interlacing link (57). -/
def rowLink (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) : ℝ :=
  weightedLink a y x * rowH a n x / rowH a (n + 1) y

/-- The Doob transform (56), before its harmonic row sum is established. -/
def rowHKernel (a : Rates) (C : Contour) (f : ℂ → ℂ) {n : ℕ} (x y : W n) : ℂ :=
  (rowH a n y : ℂ) / (rowH a n x : ℂ) * rowMinor a C f x y

theorem rowH_ne_zero (a : Rates) {n : ℕ} (x : W n) : rowH a n x ≠ 0 :=
  (rowH_pos a x).ne'

theorem rowH_cast_ne_zero (a : Rates) {n : ℕ} (x : W n) : (rowH a n x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rowH_ne_zero a x)

theorem rowLink_nonneg (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) :
    0 ≤ rowLink a y x :=
  div_nonneg (mul_nonneg (weightedLink_nonneg a y x) (rowH_pos a x).le) (rowH_pos a y).le

theorem weightedLink_rowH_hasSum (a : Rates) {n : ℕ} (y : W (n + 1)) :
    HasSum (fun x : W n => weightedLink a y x * rowH a n x)
      (rowH a (n + 1) y) := by
  apply (summable_of_ne_finset_zero (s := interlacingRows y) ?_).hasSum_iff.mpr
  · rw [tsum_eq_sum (s := interlacingRows y) ?_, rowH_succ]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [weightedLink,ite_eq_left ((mem_interlacingRows _ _).mp hx)]
    · intro x hx
      simp [weightedLink,(mem_interlacingRows y x).not.mp hx]
  · intro x hx
    simp [weightedLink,(mem_interlacingRows y x).not.mp hx]

theorem rowLink_hasSum_one (a : Rates) {n : ℕ} (y : W (n + 1)) :
    HasSum (rowLink a y) 1 := by
  rw [show rowLink a y = fun x => weightedLink a y x * rowH a n x / rowH a (n + 1) y from rfl]
  simpa only [div_self (rowH_ne_zero a y)] using
    (weightedLink_rowH_hasSum a y).div_const (rowH a (n + 1) y)

/-- Theorem 4.11, equation (58). The positive h factors cancel term by term
and the remaining identity is the checked unnormalised intertwining (54). -/
theorem theorem411 {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1)
    {n : ℕ} (y : W (n + 1)) (x : W n) :
    (∑' z : W (n + 1), rowHKernel a C f y z * (rowLink a z x : ℂ)) =
      ∑' z : W n, (rowLink a y z : ℂ) * rowHKernel a C f z x := by
  have hleft (z : W (n + 1)) :
      rowHKernel a C f y z * (rowLink a z x : ℂ) =
      ((rowH a n x : ℂ) / (rowH a (n + 1) y : ℂ)) *
        (rowMinor a C f y z * phiDet a x.val z.val) := by
    rw [rowHKernel,rowLink,phiDet_eq_weightedLink]
    push_cast
    field_simp [rowH_cast_ne_zero a y,rowH_cast_ne_zero a z]
  have hright (z : W n) :
      (rowLink a y z : ℂ) * rowHKernel a C f z x =
      ((rowH a n x : ℂ) / (rowH a (n + 1) y : ℂ)) *
        (phiDet a z.val y.val * rowMinor a C f z x) := by
    rw [rowHKernel,rowLink,phiDet_eq_weightedLink]
    push_cast
    field_simp [rowH_cast_ne_zero a y,rowH_cast_ne_zero a z]
  simp_rw [hleft,hright,tsum_mul_left]
  rw [theorem46 hR hC hf hfzero]

end InhomogeneousModels
