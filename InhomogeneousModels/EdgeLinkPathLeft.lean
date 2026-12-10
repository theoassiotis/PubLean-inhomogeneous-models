module

public import InhomogeneousModels.EdgeLinkPathLeftGeometry

/-! Equation (108), using the weighted diagonal descents of the bottom
graph in Figure 12. The intermediate rows are strict, while the
prescribed left edge is weakly increasing. -/

@[expose] public section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace EdgeLinkPath

/-- The left-going horizontal segment before a diagonal descent ends at
one more than the landing position. These closed horizontal segments
are disjoint when the earlier path is strictly left of that endpoint. -/
def LeftStripInterlaces {n : ℕ} (x z : W n) : Prop :=
  (∀ i, z.val i < x.val i) ∧ ∀ i j, i < j → x.val i ≤ z.val j

/-- The one-strip graph has landing weights at the destinations of its
diagonal edges. Transposing the incidence matrix turns its strict descent
condition into a weak order condition after shifting the landing sites. -/
theorem left_descent_minor (a : Rates) {n : ℕ} (x z : W n) :
    (Matrix.det fun i j : Fin n => psiLeft a (x.val i) (z.val j)) =
      if LeftStripInterlaces x z then ∏ j, (a.atSite (z.val j) : ℂ)⁻¹ else 0 := by
  let u : Fin n → ℕ := fun i => z.val i + 1
  let U := KilledDiscrete.indicatorMatrix u x.val
  let V : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  have hu : StrictMono u := fun i j h => Nat.succ_lt_succ (z.property h)
  have hcond : KilledDiscrete.GeometricInterlaces u x.val ↔ LeftStripInterlaces x z := by
    constructor
    · rintro ⟨hl, hr⟩
      exact ⟨fun i => Nat.lt_of_succ_le (hl i), fun i j hij => Nat.le_of_lt_succ (hr i j hij)⟩
    · rintro ⟨hl, hr⟩
      exact ⟨fun i => Nat.succ_le_of_lt (hl i), fun i j hij => Nat.lt_succ_of_le (hr i j hij)⟩
  have hV : V.det = (if LeftStripInterlaces x z then 1 else 0 : ℂ) := by
    have hmap : ((U.det : ℝ) : ℂ) = V.det := RingHom.map_det Complex.ofRealHom U
    rw [← hmap]
    have hU : U.det = if KilledDiscrete.GeometricInterlaces u x.val then 1 else 0 :=
      KilledDiscrete.det_indicator u x.val hu x.property
    rw [hU, hcond]
    split_ifs <;> simp
  have he : (fun i j : Fin n => psiLeft a (x.val i) (z.val j)) =
      Matrix.of (fun i j => (a.atSite (z.val j) : ℂ)⁻¹ * V.transpose i j) := by
    funext i j
    change (if z.val j < x.val i then (a.atSite (z.val j) : ℂ)⁻¹ else 0) =
      (a.atSite (z.val j) : ℂ)⁻¹ * (((if z.val j + 1 ≤ x.val i then 1 else 0) : ℝ) : ℂ)
    by_cases h : z.val j < x.val i
    · simp [h, Nat.succ_le_of_lt h]
    · have hn : ¬ z.val j + 1 ≤ x.val i := by omega
      simp [h, hn]
  rw [he, Matrix.det_mul_row, Matrix.det_transpose, hV]
  split_ifs <;> simp

theorem forwardLeftHat_zero_of_source_low (a : Rates) {N : ℕ} (v : W (N + 1))
    (y : WeakW (N + 1)) (i : Fin (N + 1)) (hi : ∀ j, v.val i < y.val j) :
    forwardLeftHat a v y = 0 := by
  unfold forwardLeftHat
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j =>
    EdgeLinkInverse.leftPower_zero_of_gt a j.val _ _ (hi j))

/-- The zero-descent endpoint is the stationary top-left vertex. -/
theorem forwardLeftHat_zero_of_mismatched_first (a : Rates) {N : ℕ} (v : W (N + 1))
    (y : WeakW (N + 1)) (h : v.val 0 ≠ y.val 0) :
    forwardLeftHat a v y = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact forwardLeftHat_zero_of_source_low a v y 0
      (fun j => hlt.trans_le (y.property (Fin.zero_le j)))
  · unfold forwardLeftHat
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    have hn : v.val i ≠ y.val 0 := (hgt.trans_le (v.property.monotone (Fin.zero_le i))).ne'
    simp [kernelPower, delta, hn]

def tailTop {N : ℕ} (v : W (N + 1)) : W N :=
  ⟨fun i => v.val i.succ, fun _ _ hij => v.property (Fin.succ_lt_succ_iff.mpr hij)⟩

/-- Peel the stationary path from the first column. The remaining paths
take a strict diagonal descent and then follow the lower left graph. -/
theorem forwardLeftHat_first_descent_matrix (a : Rates) {N : ℕ} (v : W (N + 1 + 1))
    (y : WeakW (N + 1 + 1)) (h : v.val 0 = y.val 0) :
    forwardLeftHat a v y =
      Matrix.det (fun i j : Fin (N + 1) => ∑' u,
        psiLeft a ((tailTop v).val i) u *
          kernelPower (psiLeft a) j.val u ((tailLeft y).val j)) := by
  let M : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℂ :=
    fun i j => kernelPower (psiLeft a) j.val (v.val i) (y.val j)
  change M.det = _
  rw [Matrix.det_succ_column M 0, Finset.sum_eq_single 0]
  · have ha : M 0 0 = 1 := by simp [M, kernelPower, delta, h]
    rw [show ((0 : Fin (N + 1 + 1)).val + (0 : Fin (N + 1 + 1)).val) = 0 from rfl,
      pow_zero, ha, mul_one, one_mul]
    congr 1
  · intro i _ hi
    have hval : v.val i ≠ y.val 0 := by
      rw [← h]
      exact fun he => hi (v.property.injective he)
    have hm : M i 0 = 0 := by simp [M, kernelPower, delta, hval]
    rw [hm, mul_zero, zero_mul]
  · simp

private theorem left_layer_interlaces {N : ℕ} (v : W (N + 1 + 1)) (w : W (N + 1))
    (hw : v.val 0 ≤ w.val 0) :
    LeftStripInterlaces (tailTop v) w ↔ Interlaces w.val v.val := by
  constructor
  · rintro ⟨hl, hr⟩ i
    refine ⟨?_, hl i⟩
    induction i using Fin.cases with
    | zero => exact hw
    | succ j =>
      exact hr j.castSucc j.succ (Fin.castSucc_lt_succ (i := j))
  · intro h
    refine ⟨fun i => (h i).2, ?_⟩
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (v.property.monotone hij').trans (h j).1

/-- Weighted Figure 12 left path factorization. Weak ordering of the
terminal sites suffices to account for the stationary first path, since
each remaining descent is strict in its spatial coordinate. -/
theorem forwardLeftHat_peel (a : Rates) {N : ℕ} (v : W (N + 1 + 1))
    (y : WeakW (N + 1 + 1)) (h : v.val 0 = y.val 0) :
    forwardLeftHat a v y =
      ∑' w : W (N + 1), (weightedLink a v w : ℂ) * forwardLeftHat a w (tailLeft y) := by
  let M := v.val (Fin.last (N + 1))
  let A (i : Fin (N + 1)) (u : ℕ) := psiLeft a ((tailTop v).val i) u
  let B (u : ℕ) (j : Fin (N + 1)) :=
    kernelPower (psiLeft a) j.val u ((tailLeft y).val j)
  have ha (u : ℕ) (hu : M ≤ u) (i : Fin (N + 1)) : A i u = 0 := by
    have hi : ((tailTop v).val i) ≤ u :=
      (v.property.monotone (Fin.le_last i.succ)).trans hu
    simp [A, psiLeft, not_lt.mpr hi]
  rw [forwardLeftHat_first_descent_matrix a v y h,
    det_descent_layer (M := M) A B (fun u hu => Or.inl (ha u hu))]
  apply tsum_congr
  intro w
  change (Matrix.det fun i j : Fin (N + 1) => psiLeft a ((tailTop v).val i) (w.val j)) *
      forwardLeftHat a w (tailLeft y) = _
  by_cases hw : v.val 0 ≤ w.val 0
  · rw [left_descent_minor, left_layer_interlaces v w hw, weightedLink]
    split_ifs <;> push_cast <;> simp
  · have hf : forwardLeftHat a w (tailLeft y) = 0 :=
      forwardLeftHat_zero_of_source_low a w (tailLeft y) 0 (fun j =>
        (not_le.mp hw).trans_le (h.symm ▸ y.property (Fin.zero_le j.succ)))
    rw [hf, mul_zero, mul_zero]

theorem left_fibre_eq_forwardLeftHat (a : Rates) (N : ℕ) (v : W (N + 1))
    (y : WeakW (N + 1)) :
    (∑' z, fibreWeight a leftEdge v y.val z) = forwardLeftHat a v y := by
  induction N with
  | zero =>
    rw [fibreWeight_one_tsum a v leftEdge (fun z => leftEdge_top z)]
    change delta (v.val 0) (y.val 0) =
      (Matrix.of (fun i j : Fin 1 => delta (v.val i) (y.val j))).det
    rw [Matrix.det_fin_one]
    rfl
  | succ N ih =>
    by_cases h : v.val 0 = y.val 0
    · rw [left_fibre_peel a v y h, forwardLeftHat_peel a v y h]
      exact tsum_congr (fun w => congrArg (fun b => (weightedLink a v w : ℂ) * b)
        (ih w (tailLeft y)))
    · rw [forwardLeftHat_zero_of_mismatched_first a v y h]
      simp only [fibreWeight_eq_zero_of_left_top_ne a v y h, tsum_zero]

end EdgeLinkPath

/-- Proposition 9.2, weak left-edge graph, equation (108). -/
theorem proposition92_left : EdgeLinkPath.LeftHatPathIdentity := by
  intro a N v y
  exact EdgeLinkPath.left_fibre_eq_forwardLeftHat a N v y ▸
    (EdgeLinkPath.fibreWeight_summable a leftEdge v y.val).hasSum

/-- Both weighted edge projections of the fixed-top Gibbs tower. -/
theorem proposition92 : EdgeLinkPath.RightHatPathIdentity ∧ EdgeLinkPath.LeftHatPathIdentity :=
  ⟨proposition92_right, proposition92_left⟩

/-- The determinant also sums the actual diagonal landing weights over
the source left-graph families. -/
theorem proposition92_left_paths (a : Rates) {N : ℕ} (v : W (N + 1))
    (y : WeakW (N + 1)) :
    HasSum (fun c : EdgeLinkPath.LeftPathFibre v y => EdgeLinkPath.leftLandingWeight a c.val)
      (forwardLeftHat a v y) := by
  have h := EdgeLinkPath.fibreWeight_hasSum_on_projection a leftEdge v y.val
    (proposition92_left a N v y)
  let e := EdgeLinkPath.leftPathFibreEquiv v y
  have hh := e.symm.hasSum_iff.mpr h
  apply hh.congr_fun
  intro c
  have he : EdgeLinkPath.leftToChains (e.symm c).val.val = c.val :=
    congrArg Subtype.val (e.apply_symm_apply c)
  rw [← he, EdgeLinkPath.leftLandingWeight_gibbs]
  rfl

end InhomogeneousModels
