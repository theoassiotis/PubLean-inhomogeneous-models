module

public import InhomogeneousModels.HeightDualityDiscreteMarginal
public import InhomogeneousModels.HeightDualityDiscretePhysical
public import InhomogeneousModels.HeightDualityDiscretePathGeometric

/-! Nonzero first-column marginals have exactly the shifted source column
support. The proof extracts a genuine legal finite-array transition from
the checked marginal sum; no positivity of a formal contour weight is used. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDuality
open FiniteColumn

theorem selectedColumnMass_ne_zero_exists (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (K : ℕ) {N : ℕ}
    (x : Array N) (y : RawArray N)
    (hm : selectedColumnMass b step K N x.val y ≠ 0) :
    ∃ z : Array N, ColumnsAgree K z.val y ∧ LevelDiscreteArray.mass b step x z ≠ 0 := by
  have hsum := arrayMass_columns_hasSum b step hs K x y
  by_contra hn
  apply hm
  rw [← hsum.tsum_eq]
  have hzero (z : Array N) :
      (if ColumnsAgree K z.val y then LevelDiscreteArray.mass b step x z else 0) = 0 := by
    by_cases ha : ColumnsAgree K z.val y
    · rw [if_pos ha]
      by_contra hz
      exact hn ⟨z,ha,hz⟩
    · rw [if_neg ha]
  simp only [hzero,tsum_zero]

theorem previousColumn_le (x : StableArray) (i r : ℕ) :
    (previousColumn x i).value r ≤ (column x i).value r := by
  by_cases hi : i=0
  · simp [previousColumn,hi,HeightDualityBirthWindow.zeroColumn]
  · simp only [previousColumn,hi,if_false]
    exact columnValue_mono_index x.val r (Nat.sub_le i 1)

private theorem column_floor_of_increase {x y : StableArray} {i r : ℕ}
    (h : (column x i).value r ≤ (column y i).value r) :
    max ((column x i).value r) ((previousColumn y i).value r) ≤ (column y i).value r :=
  max_le h (previousColumn_le y i r)

private theorem agreed_position {K N : ℕ} (y : StableArray) (z : Array N)
    (ha : ColumnsAgree K z.val (y.val.truncate N).val) (i r : ℕ) (hi : i<K)
    (hN : i+r<N) :
    z.val (physicalSlot i r hN).1 (physicalSlot i r hN).2 = i+(column y i).value r :=
  (ha _ _ hi).trans (physicalSlot_position y i r hN)

/-- Exact geometric column support from a nonzero finite selected-column
transition. N includes the extra blocking row at shifted level L. -/
theorem geometricSupport_of_selectedColumnMass_ne_zero
    (b : ℕ → Rates) (β : ℝ) (hβ : 0 ≤ β)
    (x y : StableArray) (K L N : ℕ) (hN : K+L+1 ≤ N)
    (hx : ∀ i<K, ∀ r, L≤r → (column x i).value r=0)
    (hy : ∀ i<K, ∀ r, L≤r → (column y i).value r=0)
    (hm : selectedColumnMass b (.geometric β) K N
      (x.val.truncate N).val (y.val.truncate N).val ≠ 0) :
    ∀ i<K, GeometricSupport (column x i) (previousColumn y i) (column y i) := by
  obtain ⟨z,ha,hz⟩ := selectedColumnMass_ne_zero_exists b (.geometric β) hβ K
    (x.val.truncate N) (y.val.truncate N).val hm
  have hs := LevelDiscreteArray.geometric_support b β (x.val.truncate N) z.val hz
  intro i hi
  constructor
  · intro r
    apply column_floor_of_increase
    by_cases hr : L≤r
    · rw [hx i hi r hr,hy i hi r hr]
    · have hir : i+r<N := by omega
      have hm := hs.2.1 (physicalSlot i r hir).1 (physicalSlot i r hir).2
      rw [physicalSlot_position,agreed_position y z ha i r hi hir] at hm
      omega
  · intro r
    by_cases hr : L≤r
    · rw [hx i hi r hr,hy i hi (r+1) (by omega)]
    · have hir : i+(r+1)<N := by omega
      have hc : lowerRight (x.val.truncate N).val (physicalSlot i (r+1) hir) =
          some (i+(column x i).value r) := by
        rw [physicalSlot_cap]
        simp
      have hm := HeightDualityDiscretePath.geometric_old_cap b β (x.val.truncate N) z hz
        (physicalSlot i (r+1) hir) (i+(column x i).value r) hc
      rw [agreed_position y z ha i (r+1) hi hir] at hm
      omega

/-- Exact Bernoulli column support from the same actual integrated finite
transition, with the source updated lower floor and unit displacement. -/
theorem bernoulliSupport_of_selectedColumnMass_ne_zero
    (b : ℕ → Rates) (α : ℝ) (hα : LevelDiscreteArray.Admissible b (.bernoulli α))
    (x y : StableArray) (K L N : ℕ) (hN : K+L+1 ≤ N)
    (hx : ∀ i<K, ∀ r, L≤r → (column x i).value r=0)
    (hy : ∀ i<K, ∀ r, L≤r → (column y i).value r=0)
    (hm : selectedColumnMass b (.bernoulli α) K N
      (x.val.truncate N).val (y.val.truncate N).val ≠ 0) :
    ∀ i<K, BernoulliSupport (column x i) (previousColumn y i) (column y i) := by
  obtain ⟨z,ha,hz⟩ := selectedColumnMass_ne_zero_exists b (.bernoulli α) hα K
    (x.val.truncate N) (y.val.truncate N).val hm
  have hs := LevelDiscreteArray.bernoulli_support b α (x.val.truncate N) z.val hz
  intro i hi
  have hrow (r : ℕ) (hr : r<L) :
      (column x i).value r ≤ (column y i).value r ∧
      (column y i).value r ≤ (column x i).value r+1 := by
    have hir : i+r<N := by omega
    have hm := hs.2 (physicalSlot i r hir).1 (physicalSlot i r hir).2
    change _ ≤ _ ∧ _ ≤ _ at hm
    rw [physicalSlot_position,agreed_position y z ha i r hi hir] at hm
    omega
  constructor
  · intro r
    apply column_floor_of_increase
    by_cases hr : r<L
    · exact (hrow r hr).1
    · rw [hx i hi r (by omega),hy i hi r (by omega)]
  · intro r
    by_cases hr : r<L
    · exact (hrow r hr).2
    · rw [hx i hi r (by omega),hy i hi r (by omega)]
      omega

end InhomogeneousModels.HeightDuality
