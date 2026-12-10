module

public import InhomogeneousModels.LevelDiscreteArrayNormalization
public import InhomogeneousModels.EdgeAutonomyDiscreteSlots

/-! Independent slot integration and the exact discrete marginal of the
first contiguous columns, as used in the proof of Theorem 2.44. -/
@[expose] public section

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality

/-- Marginalization of a row's independent scalar trials, fixing the
atoms at a finite subset of slots. -/
theorem row_trials_fix {n : ℕ}
    (p : Fin n → ℕ → ℝ) (hn : ∀ i y, 0 ≤ p i y) (hp : ∀ i, HasSum (p i) 1)
    (S : Finset (Fin n)) (z : Fin n → ℕ) :
    HasSum (fun y : Fin n → ℕ => if ∀ i ∈ S, y i = z i then
      ∏ i, p i (y i) else 0) (∏ i ∈ S, p i (z i)) := by
  let μ : Fin n → Measure ℕ := fun i =>
    Measure.sum (fun y => ENNReal.ofReal (p i y) • Measure.dirac y)
  let : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i => (hp i).isProbabilityMeasure_sum_dirac (hn i)
  let ν := Measure.pi μ
  have ha (y : Fin n → ℕ) : (ν {y}).toReal = ∏ i, p i (y i) := by
    rw [show ν {y} = ∏ i, μ i {y i} from Measure.pi_singleton μ y]
    simp only [μ, Measure.sum_smul_dirac_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i (y i)),
      ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => hn i (y i)))]
  have hset : {y : Fin n → ℕ | ∀ i ∈ S, y i = z i} =
      (↑S : Set (Fin n)).pi (fun i => ({z i} : Set ℕ)) := by
    ext y
    simp [Set.mem_pi]
  have ht : (ν {y | ∀ i ∈ S, y i = z i}).toReal = ∏ i ∈ S, p i (z i) := by
    rw [hset, Measure.pi_pi_finset]
    simp only [μ,Measure.sum_smul_dirac_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i (z i)),
      ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => hn i (z i)))]
  have h := observation_test_hasSum ν id measurable_id (fun y : Fin n → ℕ => ∀ i ∈ S, y i = z i)
  have hatom (y : Fin n → ℕ) : {ω : Fin n → ℕ | ω = y} = {y} := by ext ω; rfl
  simpa only [id_eq,hatom,ha,ht] using h

/-- Equality in columns strictly below k, truncated at the same depth. -/
def ColumnsAgree {N : ℕ} (k : ℕ) (x y : RawArray N) : Prop :=
  ∀ n i, i.val < k → x n i = y n i

theorem columnsAgree_snoc_iff {N : ℕ} (k : ℕ) (x y : RawArray N)
    (z w : Fin (N+1) → ℕ) :
    ColumnsAgree k (rawArraySnoc x z) (rawArraySnoc y w) ↔
      ColumnsAgree k x y ∧ (∀ i : Fin (N+1), i.val < k → z i = w i) := by
  constructor
  · intro h
    exact ⟨fun n i hi => by simpa only [rawArraySnoc_castSucc] using h n.castSucc i hi,
      fun i hi => by simpa only [rawArraySnoc_last] using h (Fin.last N) i hi⟩
  · rintro ⟨h,h'⟩ n
    apply Fin.lastCases (motive := fun n : Fin (N+1) =>
      ∀ i, i.val < k → rawArraySnoc x z n i = rawArraySnoc y w n i) _ _ n
    · simpa only [Fin.val_last,rawArraySnoc_last] using h'
    · intro j
      simpa only [Fin.val_castSucc,rawArraySnoc_castSucc] using h j

private theorem lowerRight_eq_of_columnsAgree {N : ℕ} {k : ℕ} {x y : RawArray N}
    (h : ColumnsAgree k x y) (q : Slot N) (hq : q.2.val < k) :
    lowerRight x q = lowerRight y q := by
  unfold lowerRight
  split_ifs with hcap
  · congr 1
    exact h _ _ hq
  · rfl

private theorem lowerLeftFloor_eq_of_columnsAgree {N : ℕ} {k : ℕ} {x y : RawArray N}
    (h : ColumnsAgree k x y) (q : Slot N) (hq : q.2.val < k) :
    lowerLeftFloor x q = lowerLeftFloor y q := by
  unfold lowerLeftFloor
  split_ifs with hfloor
  · congr 1
    exact h _ _ ((Nat.sub_le q.2.val 1).trans_lt hq)
  · rfl

theorem rowAtom_eq_of_columnsAgree (a : Rates) (step : DiscreteStep)
    {N k : ℕ} (old : RawArray (N+1)) {x y : RawArray N}
    (h : ColumnsAgree k x y) (i : Fin (N+1)) (hi : i.val < k) (v : ℕ) :
    step.rowAtom a old x i v = step.rowAtom a old y i v := by
  have hs : ColumnsAgree k (rawArraySnoc x (fun _ => 0)) (rawArraySnoc y (fun _ => 0)) :=
    (columnsAgree_snoc_iff k x y _ _).mpr ⟨h,fun _ _ => rfl⟩
  have hf := lowerLeftFloor_eq_of_columnsAgree hs ⟨Fin.last N,i⟩ hi
  have hc := lowerRight_eq_of_columnsAgree hs ⟨Fin.last N,i⟩ hi
  cases step <;> simp only [DiscreteStep.rowAtom,hf,hc]

/-- The first-k columns integrate the remaining slots exactly. This
recursive form uses the same bottom-to-top row factorization as the
actual LevelDiscreteArray.mass. -/
def selectedColumnMass (b : ℕ → Rates) (step : DiscreteStep) (k : ℕ) :
    (N : ℕ) → RawArray N → RawArray N → ℝ
  | 0,_,_ => 1
  | N+1,x,y =>
    selectedColumnMass b step k N (rawArrayPrefix x) (rawArrayPrefix y) *
      ∏ i ∈ (Finset.univ : Finset (Fin (N+1))).filter (fun i => i.val < k),
        step.rowAtom (b N) x (rawArrayPrefix y) i (y (Fin.last N) i)

private theorem rowAtom_hasSum_of_level_admissible (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {N : ℕ} (x : RawArray (N+1))
    (lower : RawArray N) (i : Fin (N+1)) :
    HasSum (step.rowAtom (b N) x lower i) 1 := by
  cases step with
  | bernoulli α => exact bernoulliClippedMass_hasSum (b N) α _ _ _
  | geometric β => exact geometricClippedMass_hasSum_all (b N) hs _ _

private theorem rowAtom_nonneg_of_level_admissible (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {N : ℕ} (x : RawArray (N+1))
    (lower : RawArray N) (i : Fin (N+1)) (v : ℕ) :
    0 ≤ step.rowAtom (b N) x lower i v := by
  cases step with
  | bernoulli α => exact bernoulliClippedMass_nonneg (b N) (hs N) _ _ _ _
  | geometric β => exact geometricClippedMass_nonneg (b N) hs _ _ _

/-- The exact first-column-prefix marginal, on the actual legal array law. -/
theorem rawMass_columns_hasSum (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (k : ℕ) {N : ℕ}
    (x : Array N) (y : RawArray N) :
    HasSum (fun z : RawArray N =>
      if ColumnsAgree k z y then LevelDiscreteArray.rawMass b step x.val z else 0)
      (selectedColumnMass b step k N x.val y) := by
  induction N with
  | zero =>
    have he (z : RawArray 0) : ColumnsAgree k z y := fun n => Fin.elim0 n
    simpa only [he,ite_true,selectedColumnMass] using LevelDiscreteArray.rawMass_hasSum b step hs x
  | succ N ih =>
    let lowerY := rawArrayPrefix y
    let S := (Finset.univ : Finset (Fin (N+1))).filter (fun i => i.val < k)
    let lastMass := ∏ i ∈ S, step.rowAtom (b N) x.val lowerY i (y (Fin.last N) i)
    let F (z : RawArray (N+1)) :=
      if ColumnsAgree k z y then LevelDiscreteArray.rawMass b step x.val z else 0
    have hF : Summable F := by
      apply Summable.of_nonneg_of_le _ _ (LevelDiscreteArray.rawMass_hasSum b step hs x).summable
      · intro z
        unfold F
        split_ifs
        · exact LevelDiscreteArray.rawMass_nonneg b step hs _ _
        · exact le_rfl
      · intro z
        unfold F
        split_ifs
        · exact le_rfl
        · exact LevelDiscreteArray.rawMass_nonneg b step hs _ _
    have hprod : Summable (fun p : RawArray N × (Fin (N+1) → ℕ) =>
        F ((rawArraySplit N).symm p)) := hF.comp_injective (rawArraySplit N).symm.injective
    have hinner (lower : RawArray N) :
        (∑' z : Fin (N+1) → ℕ, F (rawArraySnoc lower z)) =
          (if ColumnsAgree k lower lowerY then LevelDiscreteArray.rawMass b step
            (arrayPrefix x).val lower else 0) * lastMass := by
      by_cases hl : ColumnsAgree k lower lowerY
      · have hb := row_trials_fix _ (rowAtom_nonneg_of_level_admissible b step hs x.val lower)
          (rowAtom_hasSum_of_level_admissible b step hs x.val lower) S (y (Fin.last N))
        have hlast : (∏ i ∈ S, step.rowAtom (b N) x.val lower i (y (Fin.last N) i)) = lastMass := by
          apply Finset.prod_congr rfl
          intro i hi
          exact rowAtom_eq_of_columnsAgree (b N) step x.val hl i (Finset.mem_filter.mp hi).2 _
        rw [hlast] at hb
        rw [ite_eq_left hl]
        calc
          _ = ∑' z : Fin (N+1) → ℕ, LevelDiscreteArray.rawMass b step (arrayPrefix x).val lower *
              (if ∀ i ∈ S, z i = y (Fin.last N) i then ∏ i,
                step.rowAtom (b N) x.val lower i (z i) else 0) := by
            apply tsum_congr
            intro z
            have he : ColumnsAgree k (rawArraySnoc lower z) y ↔
                ∀ i ∈ S, z i = y (Fin.last N) i := by
              conv_lhs => rw [← rawArraySnoc_prefix_last y,columnsAgree_snoc_iff]
              simp only [lowerY,hl,true_and,S,Finset.mem_filter,Finset.mem_univ,true_and]
            dsimp only [F]
            rw [he,LevelDiscreteArray.rawMass_snoc,LevelDiscreteArray.rowFactor,
              DiscreteStep.rowFactor_eq_atoms]
            split_ifs <;> simp [arrayPrefix]
          _ = _ := (hb.mul_left _).tsum_eq
      · have hz (z : Fin (N+1) → ℕ) : ¬ ColumnsAgree k (rawArraySnoc lower z) y := by
          intro h
          apply hl
          rw [← rawArraySnoc_prefix_last y,columnsAgree_snoc_iff] at h
          exact h.1
        simp only [F,hz,ite_false,tsum_zero,zero_mul,ite_eq_right hl]
    apply hF.hasSum_iff.mpr
    change (∑' z, F z) = _
    rw [← (rawArraySplit N).symm.tsum_eq,hprod.tsum_prod]
    change (∑' lower : RawArray N, ∑' z : Fin (N+1) → ℕ, F (rawArraySnoc lower z)) = _
    simp_rw [hinner]
    rw [tsum_mul_right,(ih (arrayPrefix x) lowerY).tsum_eq]
    rfl

theorem arrayMass_columns_hasSum (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (k : ℕ) {N : ℕ}
    (x : Array N) (y : RawArray N) :
    HasSum (fun z : Array N =>
      if ColumnsAgree k z.val y then LevelDiscreteArray.mass b step x z else 0)
      (selectedColumnMass b step k N x.val y) := by
  let F (z : RawArray N) :=
    if ColumnsAgree k z y then LevelDiscreteArray.rawMass b step x.val z else 0
  have hF : Function.support F ⊆ {z | Legal z} := by
    intro z hz
    have hmass : LevelDiscreteArray.rawMass b step x.val z ≠ 0 := by
      intro h
      exact hz (by simp [F,h])
    cases step with
    | bernoulli α => exact (LevelDiscreteArray.bernoulli_support b α x z hmass).1
    | geometric β => exact (LevelDiscreteArray.geometric_support b β x z hmass).1
  exact (hasSum_subtype_iff_of_support_subset hF).mpr
    (rawMass_columns_hasSum b step hs k x y)

end InhomogeneousModels.HeightDuality
