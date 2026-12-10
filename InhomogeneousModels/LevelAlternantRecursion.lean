module

public import InhomogeneousModels.LevelTilt
public import InhomogeneousModels.LevelAlternantBranching
public import Mathlib.Order.Interval.Finset.Fin

/-! The finite adjacent-row recursion from (87), with the column factors
included before division. Its coefficients are finite interval products. -/
@[expose] public section

open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

open LevelAlternantBranching (segmentProduct)

/-- The polynomial factor of one interlacing step in the normalized
alternant. The incomplete first column contributes `p` at its first site. -/
def levelBranch {A : Type*} [CommRing A] (r : ℕ → A) (u : A) {n : ℕ}
    (y : W (n + 1)) (x : W n) : A :=
  segmentProduct r u 0 (y.val 0) *
    ∏ i : Fin n, r (x.val i) * segmentProduct r u (x.val i + 1) (y.val i.succ)

/-- A finite recursion for the positive orientation of the alternant. -/
def branchingLevelWeight {A : Type*} [CommRing A] (r : ℕ → A) :
    (n : ℕ) → W n → (Fin n → A) → A
  | 0, _, _ => 1
  | n + 1, y, u => ∑ x ∈ interlacingRows y,
      levelBranch r (u (Fin.last n)) y x * branchingLevelWeight r n x (u ∘ Fin.castSucc)

@[simp] theorem map_segmentProduct {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (r : ℕ → A) (u : A) (l h : ℕ) :
    f (segmentProduct r u l h) = segmentProduct (f ∘ r) (f u) l h := by
  simp [segmentProduct, map_prod]

@[simp] theorem map_levelBranch {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (r : ℕ → A) (u : A) {n : ℕ} (y : W (n + 1)) (x : W n) :
    f (levelBranch r u y x) = levelBranch (f ∘ r) (f u) y x := by
  simp [levelBranch, map_prod]

theorem map_branchingLevelWeight {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (r : ℕ → A) {n : ℕ} (y : W n) (u : Fin n → A) :
    f (branchingLevelWeight r n y u) = branchingLevelWeight (f ∘ r) n y (f ∘ u) := by
  induction n with
  | zero => simp [branchingLevelWeight]
  | succ n ih =>
    simp only [branchingLevelWeight, map_sum, map_mul, map_levelBranch, ih, Function.comp_apply]
    rfl

theorem levelSegment_pos {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {u : ℝ} (hu : 0 ≤ u) (l h : ℕ) :
    0 < segmentProduct r u l h :=
  Finset.prod_pos (fun k _ => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hr k) hu))

theorem levelBranch_pos {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) {u : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (y : W (n + 1)) (x : W n) : 0 < levelBranch r u y x :=
  mul_pos (levelSegment_pos (fun k => (hr k).le) hu _ _)
    (Finset.prod_pos (fun i _ => mul_pos (hr (x.val i)) (levelSegment_pos (fun k => (hr k).le) hu _ _)))

theorem branchingLevelWeight_pos {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {n : ℕ} (y : W n) {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 < branchingLevelWeight r n y u := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [branchingLevelWeight]
    have hp (x : W n) := mul_pos (levelBranch_pos hr (hu (Fin.last n)) y x)
      (ih x (fun i => hu i.castSucc))
    exact Finset.sum_pos' (fun x _ => (hp x).le)
      ⟨prefixRow y, (mem_interlacingRows y _).mpr (prefixRow_interlaces y), hp _⟩

theorem branchingLevelWeight_at_zero (a : Rates) {n : ℕ} (y : W n) :
    branchingLevelWeight (fun k => (a.atSite k)⁻¹) n y (fun _ => (0 : ℝ)) = rowH a n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp [branchingLevelWeight, rowH_succ, levelBranch, segmentProduct, Function.comp_def, ih]

/-- Isolating the last spectral node from the Vandermonde product. -/
theorem det_vandermonde_last {A : Type*} [CommRing A] {n : ℕ} (u : Fin (n + 1) → A) :
    (Matrix.vandermonde u).det = (∏ i : Fin n, (u (Fin.last n) - u i.castSucc)) *
      (Matrix.vandermonde (u ∘ Fin.castSucc)).det := by
  classical
  have hs (i : Fin n) : Finset.Ioi i.castSucc =
      insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    rw [Fin.map_castSuccEmb_Ioi]
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · intro hj
      by_cases he : j = Fin.last n
      · exact Or.inl he
      · exact Or.inr ⟨hj, lt_of_le_of_ne (Fin.le_last j) he⟩
    · rintro (rfl | hj)
      · exact Fin.castSucc_lt_last i
      · exact hj.1
  have hnot (i : Fin n) : Fin.last n ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
    rw [Fin.map_castSuccEmb_Ioi]
    simp
  have hend : Finset.Ioi (Fin.last n) = ∅ := by
    ext i
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
    exact not_lt_of_ge (Fin.le_last i)
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  simp only [hend, Finset.prod_empty, mul_one]
  simp_rw [hs, Finset.prod_insert (hnot _), Finset.prod_map]
  rw [Finset.prod_mul_distrib]
  rfl

end InhomogeneousModels
