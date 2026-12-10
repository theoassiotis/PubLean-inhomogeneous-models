module

public import InhomogeneousModels.GeometricCouplingProduct
public import InhomogeneousModels.DiscreteTwoLevel

@[expose] public section
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

/-- The conditional product in Proposition 5.13, with Blk expanded as T*b.
The blocking coordinate is the OLD lower row; the push uses the NEW lower row. -/
def geometricSourceConditional (a : Rates) (β : ℝ) {n : ℕ}
    (old next : Fin (n + 1) → ℕ) (lower z : Fin n → ℕ) : ℝ :=
  geometricMass a β (old 0) (next 0) *
    ∏ i : Fin n, geometricBlockFactor a β (z i) (next i.castSucc) *
      geometricPushFactor a β (next i.succ) (old i.succ) (lower i)

private theorem mass_support (a : Rates) (β : ℝ) {x y : ℕ}
    (h : geometricMass a β x y ≠ 0) : x ≤ y := by
  by_contra hn
  exact h (by simp [geometricMass,hn])

private theorem block_support (a : Rates) (β : ℝ) {x q : ℕ}
    (h : geometricBlockFactor a β x q ≠ 0) : q ≤ x := by
  by_contra hn
  have hx : ¬q<x := by omega
  have he : q≠x := by omega
  exact h (by simp [geometricBlockFactor,hx,he])

private theorem push_support (a : Rates) (β : ℝ) {finish old lower : ℕ}
    (h : geometricPushFactor a β finish old lower ≠ 0) :
    old ≤ finish ∧ lower < finish := by
  rw [geometricPushFactor_eq_restart] at h
  have hs := mass_support a β h
  exact ⟨(le_max_left _ _).trans hs,by have := (le_max_right old (lower+1)).trans hs; omega⟩

/-- Literal grid membership, retaining the minimum endpoint from p.58. -/
theorem mem_geometricCouplingIntervals {n : ℕ} (old : W (n+1))
    (next : Fin (n+1) → ℕ) (lower z : Fin n → ℕ) :
    z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next lower) ↔
      ∀ i, next i.castSucc ≤ z i ∧ z i ≤ lower i ∧ z i < old.val i.succ := by
  simp only [Fintype.mem_piFinset,geometricCouplingIntervals,Finset.mem_Ico]
  constructor
  · intro h i
    have hi := h i
    have hp := old.property (Fin.castSucc_lt_succ (i:=i))
    refine ⟨hi.1,?_,?_⟩ <;> omega
  · intro h i
    have hi := h i
    omega

/-- The surviving restricted summands reconstruct the old chamber and the
closed-staircase geometric nonintersection rule; source proof of (76), p.58. -/
theorem geometricRestrictedWeight_support (a : Rates) (β : ℝ) {n : ℕ}
    (old next : W (n+1)) (lower z : Fin n → ℕ)
    (hz : z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next.val lower))
    (hne : geometricRestrictedWeight a β old.val next.val lower z ≠ 0) :
    Interlaces z old.val ∧ StrictMono z ∧ KilledDiscrete.GeometricInterlaces z lower := by
  have hz' := (mem_geometricCouplingIntervals old next.val lower z).mp hz
  have hfirst := mass_support a β (mul_ne_zero_iff.mp hne).1
  have hp (i : Fin n) := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).2) i (Finset.mem_univ i)
  have hpush (i : Fin n) := push_support a β (mul_ne_zero_iff.mp (hp i)).2
  have hu : ∀ j, old.val j ≤ next.val j := by
    intro j
    exact Fin.cases hfirst (fun i => (hpush i).1) j
  have hint : Interlaces z old.val := fun i => ⟨(hu i.castSucc).trans (hz' i).1,(hz' i).2.2⟩
  have hstrict : StrictMono z := by
    intro i j hij
    have hidx : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact hij
    exact (hint i).2.trans_le ((old.property.monotone hidx).trans (hint j).1)
  refine ⟨hint,hstrict,fun i => (hz' i).2.1,?_⟩
  intro i j hij
  have hidx : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact hij
  exact (hpush i).2.trans_le ((next.property.monotone hidx).trans (hz' j).1)

/-- The old-chamber summand, extended to arbitrary coordinate vectors by
its two source support indicators. -/
def geometricChamberWeight (a : Rates) (β : ℝ) {n : ℕ}
    (old next : Fin (n+1) → ℕ) (lower z : Fin n → ℕ) : ℝ :=
  if Interlaces z old ∧ KilledDiscrete.GeometricInterlaces z lower then
    geometricRestrictedWeight a β old next lower z else 0

private theorem restricted_block_support (a : Rates) (β : ℝ) {n : ℕ}
    (old next : Fin (n+1) → ℕ) (lower z : Fin n → ℕ)
    (h : geometricRestrictedWeight a β old next lower z ≠ 0) :
    ∀ i, next i.castSucc ≤ z i := by
  intro i
  have hp := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2) i (Finset.mem_univ i)
  exact block_support a β (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2

/-- Source p.58, restriction to the independent finite coordinate intervals.
Zero-weight boundary cases are retained, so beta=0 requires no exception. -/
theorem geometricChamberWeight_eq_grid_indicator (a : Rates) (β : ℝ) {n : ℕ}
    (old next : W (n+1)) (lower z : Fin n → ℕ) :
    geometricChamberWeight a β old.val next.val lower z =
      (Fintype.piFinset (geometricCouplingIntervals old.val next.val lower) :
        Set (Fin n → ℕ)).indicator (geometricRestrictedWeight a β old.val next.val lower) z := by
  by_cases hz : z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next.val lower)
  · rw [Set.indicator_of_mem hz]
    by_cases hn : geometricRestrictedWeight a β old.val next.val lower z = 0
    · simp [geometricChamberWeight,hn]
    · have hs := geometricRestrictedWeight_support a β old next lower z hz hn
      simp [geometricChamberWeight,hs.1,hs.2.2]
  · rw [Set.indicator_of_notMem hz]
    unfold geometricChamberWeight
    split_ifs with hs
    · by_contra hn
      apply hz
      apply (mem_geometricCouplingIntervals old next.val lower z).mpr
      intro i
      exact ⟨restricted_block_support a β old.val next.val lower z hn i,
        hs.2.1 i,(hs.1 i).2⟩
    · rfl

private theorem interlaces_strict {n : ℕ} (old : W (n+1))
    {z : Fin n → ℕ} (h : Interlaces z old.val) : StrictMono z := by
  intro i j hij
  have hidx : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact hij
  exact (h i).2.trans_le ((old.property.monotone hidx).trans (h j).1)

/-- The original chamber has a genuinely finite supported sum, and its value
is exactly the restricted grid sum isolated in the source proof of (76). -/
theorem geometricChamberWeight_hasSum (a : Rates) (β : ℝ) {n : ℕ}
    (old next : W (n+1)) (lower : Fin n → ℕ) :
    HasSum (fun z : W n => geometricChamberWeight a β old.val next.val lower z.val)
      (∑ z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next.val lower),
        geometricRestrictedWeight a β old.val next.val lower z) := by
  have hs : Function.support (geometricChamberWeight a β old.val next.val lower) ⊆
      {z | StrictMono z} := by
    intro z hz
    by_cases h : Interlaces z old.val ∧ KilledDiscrete.GeometricInterlaces z lower
    · exact interlaces_strict old h.1
    · exact (hz (by simp [geometricChamberWeight,h])).elim
  apply (hasSum_subtype_iff_of_support_subset hs).2
  have hg := (Fintype.piFinset (geometricCouplingIntervals old.val next.val lower)).hasSum
    (geometricRestrictedWeight a β old.val next.val lower)
  have hi := hasSum_subtype_iff_indicator.mp hg
  exact hi.congr_fun (fun z => geometricChamberWeight_eq_grid_indicator a β old next lower z)

/-- The extended chamber summand is the literal link, killed row, and
conditional-product summand of (76). -/
theorem geometricChamberWeight_eq_source (a : Rates) (β : ℝ) {n : ℕ}
    (old next : W (n+1)) (lower z : W n) :
    geometricChamberWeight a β old.val next.val lower.val z.val =
      weightedLink a old z * KilledDiscrete.killedMass a (.geometric β) z.val lower.val *
        geometricSourceConditional a β old.val next.val lower.val z.val := by
  have hiff := KilledDiscrete.staircase_survives_iff_interlaces z.val lower.val z.property
  simp only [geometricChamberWeight,weightedLink,KilledDiscrete.killedMass,
    KilledDiscrete.SurvivesStep,z.property,true_and,hiff]
  by_cases hi : Interlaces z.val old.val <;>
    by_cases hg : KilledDiscrete.GeometricInterlaces z.val lower.val <;> simp only [hi,hg,and_self,
      and_false,false_and,ite_true,ite_false,mul_zero,zero_mul]
  simp only [geometricRestrictedWeight,geometricSourceConditional,
    KilledDiscrete.independentMass,KilledDiscrete.mass,Finset.prod_mul_distrib]
  ring

/-- Original chamber to restricted coordinate grid, with actual finite
support rather than an assumed interchange of infinite sums. -/
theorem geometric_chamber_restriction (a : Rates) (β : ℝ) {n : ℕ}
    (old next : W (n+1)) (lower : W n) :
    HasSum (fun z : W n => weightedLink a old z *
      KilledDiscrete.killedMass a (.geometric β) z.val lower.val *
        geometricSourceConditional a β old.val next.val lower.val z.val)
      (∑ z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next.val lower.val),
        geometricRestrictedWeight a β old.val next.val lower.val z) := by
  exact (geometricChamberWeight_hasSum a β old next lower.val).congr_fun
    (fun z => (geometricChamberWeight_eq_source a β old next lower z).symm)

/-- Proposition 5.13: the printed Blk/b/Psh product is the actual conditional
geometric update. Blocking uses z (the OLD lower row), pushing uses lower
(the NEW lower row). The old interlacing and closed staircase support supply
exactly the compatibility needed by the clipped atoms. -/
theorem proposition513_geometric (a : Rates) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    (old next : Fin (n+1) → ℕ) (lower z : Fin n → ℕ)
    (hint : Interlaces z old)
    (hcross : ∀ i j : Fin n, i < j → lower i < z j) :
    geometricSourceConditional a β old next lower z =
      geometricRowMass a β old z lower next := by
  let b : Fin (n+1) → ℝ := fun j => match rowCap z j with
    | none => 1
    | some cap => geometricBlockFactor a β cap (next j)
  have hslot (j : Fin (n+1)) :
      geometricClippedMass a β (max (old j) (rowFloor lower j)) (rowCap z j) (next j) =
        geometricMass a β (max (old j) (rowFloor lower j)) (next j) * b j := by
    cases hc : rowCap z j with
    | none => simp [geometricClippedMass,b,hc]
    | some cap =>
      rw [← geometricBlockKernel_eq_clipped a hβ
        (geometric_pushedStart_le_oldCap z lower old hint hcross j cap hc)]
      simp [geometricBlockKernel,b,hc]
  have ht : (∏ j : Fin (n+1), geometricMass a β (max (old j) (rowFloor lower j)) (next j)) =
      geometricMass a β (old 0) (next 0) *
        ∏ i : Fin n, geometricPushFactor a β (next i.succ) (old i.succ) (lower i) := by
    rw [Fin.prod_univ_succ]
    simp only [rowFloor_zero,max_eq_left (Nat.zero_le _),rowFloor_succ,
      geometricPushFactor_eq_restart]
  have hb : (∏ j : Fin (n+1), b j) =
      ∏ i : Fin n, geometricBlockFactor a β (z i) (next i.castSucc) := by
    rw [Fin.prod_univ_castSucc]
    simp [b]
  simp only [geometricRowMass,hslot,Finset.prod_mul_distrib,ht,hb,
    geometricSourceConditional]
  ring

/-- The conditional formula is used only where the old link and killed row
are supported. Outside that set their product is exactly zero. -/
theorem geometric_source_summand_eq_actual (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old next : W (n+1)) (lower z : W n) :
    weightedLink a old z * KilledDiscrete.killedMass a (.geometric β) z.val lower.val *
      geometricSourceConditional a β old.val next.val lower.val z.val =
    weightedLink a old z * KilledDiscrete.killedMass a (.geometric β) z.val lower.val *
      geometricRowMass a β old.val z.val lower.val next.val := by
  by_cases hi : Interlaces z.val old.val
  · by_cases hg : KilledDiscrete.GeometricInterlaces z.val lower.val
    · rw [proposition513_geometric a hβ old.val next.val lower.val z.val hi hg.2]
    · have hiff := KilledDiscrete.staircase_survives_iff_interlaces z.val lower.val z.property
      simp [KilledDiscrete.killedMass,KilledDiscrete.SurvivesStep,hiff,hg]
  · simp [weightedLink,hi]

/-- Unnormalised Proposition 5.15 (76), for the actual geometric row update.
Both sums are genuine finite-supported HasSum statements. -/
theorem proposition515_geometric_unnormalized (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old next : W (n+1)) (lower : W n) :
    HasSum (fun z : W n => weightedLink a old z *
      KilledDiscrete.killedMass a (.geometric β) z.val lower.val *
        geometricRowMass a β old.val z.val lower.val next.val)
      (KilledDiscrete.killedMass a (.geometric β) old.val next.val * weightedLink a next lower) := by
  have hs := geometric_chamber_restriction a β old next lower
  rw [proposition515_restricted_product a hβ old next lower,
    KilledDiscrete.det_geometricMass a hβ old next] at hs
  exact hs.congr_fun (fun z => (geometric_source_summand_eq_actual a hβ old next lower z).symm)

/-- Proposition 5.15 (76): the actual geometric two-level coupling preserves
the positive Gibbs link after the harmonic normalization. -/
theorem proposition515_geometric_hasSum (a : Rates) {β : ℝ} (hβ : 0 ≤ β) :
    DiscreteTwoLevelLink a (.geometric β) := by
  intro n old next lower
  have hs := (proposition515_geometric_unnormalized a hβ old next lower).mul_left
    (rowH a n lower / rowH a (n+1) old)
  have hterm (z : W n) :
      rowLink a old z * discreteRowKernel a (.geometric β) z lower *
        discreteUpperMass a (.geometric β) z lower old next =
      (rowH a n lower / rowH a (n+1) old) *
        (weightedLink a old z * KilledDiscrete.killedMass a (.geometric β) z.val lower.val *
          geometricRowMass a β old.val z.val lower.val next.val) := by
    unfold rowLink discreteRowKernel discreteUpperMass
    field_simp [rowH_ne_zero a z,rowH_ne_zero a old]
  have htotal :
      discreteRowKernel a (.geometric β) old next * rowLink a next lower =
      (rowH a n lower / rowH a (n+1) old) *
        (KilledDiscrete.killedMass a (.geometric β) old.val next.val * weightedLink a next lower) := by
    unfold rowLink discreteRowKernel
    field_simp [rowH_ne_zero a old,rowH_ne_zero a next]
  rw [htotal]
  exact hs.congr_fun hterm

/-- Literal determinant version of the chamber restriction at source lines
6624–6654. The determinant identity discharges the killed-path convention. -/
theorem geometric_chamber_restriction_determinant (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old next : W (n+1)) (lower : W n) :
    HasSum (fun z : W n => weightedLink a old z *
      (Matrix.of (fun i j : Fin n => geometricMass a β (z.val i) (lower.val j))).det *
        geometricSourceConditional a β old.val next.val lower.val z.val)
      (∑ z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next.val lower.val),
        geometricRestrictedWeight a β old.val next.val lower.val z) := by
  simpa only [KilledDiscrete.det_geometricMass a hβ] using
    geometric_chamber_restriction a β old next lower

                                                                             
                                                                     
theorem proposition515_geometric_source_product (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old next : W (n+1)) (lower : W n) :
    (∑' z : W n, weightedLink a old z *
      (Matrix.of (fun i j : Fin n => geometricMass a β (z.val i) (lower.val j))).det *
        geometricSourceConditional a β old.val next.val lower.val z.val) =
      (Matrix.of (fun i j : Fin (n+1) => geometricMass a β (old.val i) (next.val j))).det *
        weightedLink a next lower := by
  rw [(geometric_chamber_restriction_determinant a hβ old next lower).tsum_eq]
  exact proposition515_restricted_product a hβ old next lower

/-- Proposition 5.15 (75), the autonomous lower-row marginal of the actual
geometric coupling. Impossible lower moves have exactly zero mass. -/
theorem proposition515_geometric_lower_hasSum (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old : W (n+1)) (oldLower lower : W n)
    (hint : Interlaces oldLower.val old.val) :
    HasSum (fun next : W (n+1) => discreteRowKernel a (.geometric β) oldLower lower *
      geometricRowMass a β old.val oldLower.val lower.val next.val)
      (discreteRowKernel a (.geometric β) oldLower lower) := by
  by_cases hk : KilledDiscrete.killedMass a (.geometric β) oldLower.val lower.val = 0
  · simp only [discreteRowKernel,hk,mul_zero,zero_mul]
    exact hasSum_zero
  · have hsur : KilledDiscrete.SurvivesStep (.geometric β) oldLower.val lower.val := by
      by_contra hn
      exact hk (by simp [KilledDiscrete.killedMass,hn])
    have hg := (KilledDiscrete.staircase_survives_iff_interlaces
      oldLower.val lower.val oldLower.property).mp hsur.2
    simpa only [mul_one] using (geometricRowMass_chamber_hasSum a hβ old oldLower lower
      hint hg.1 hg.2).mul_left (discreteRowKernel a (.geometric β) oldLower lower)

end InhomogeneousModels
