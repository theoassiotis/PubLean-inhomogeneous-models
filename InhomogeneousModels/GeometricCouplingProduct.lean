module

public import InhomogeneousModels.GeometricCouplingLocal
public import InhomogeneousModels.RowGibbs

@[expose] public section
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

private theorem prod_indicator {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : ℝ) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The one-coordinate contraction obtained from Proposition 5.14 without
cancelling a possibly zero transition. The diagonal transition is positive. -/
theorem geometric_coordinate_sum (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {q x old finish : ℕ} (hold : 0 < old) :
    (∑ z ∈ Finset.Ico q (min x (old - 1) + 1),
      (a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockFactor a β z q *
        geometricPushFactor a β finish old x) =
      (a.atSite x)⁻¹ * geometricMass a β old finish *
        (if q < old ∧ old ≤ finish then 1 else 0) *
        (if q ≤ x ∧ x < finish then 1 else 0) := by
  have h := proposition514 a hβ (y := q) (q := q) (x := x) (finish := finish) hold
  have hfactor :
      (∑ z ∈ Finset.Ico q (min x (old - 1) + 1),
        (a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockKernel a β q q z *
          geometricPushFactor a β finish old x) =
      geometricMass a β q q * (∑ z ∈ Finset.Ico q (min x (old - 1) + 1),
        (a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockFactor a β z q *
          geometricPushFactor a β finish old x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    unfold geometricBlockKernel
    ring
  rw [hfactor] at h
  have hdiag : geometricMass a β q q ≠ 0 := by
    simp only [geometricMass,le_refl,ite_true,geometricTail,Finset.Ico_self,Finset.prod_empty]
    exact one_div_ne_zero (KilledDiscrete.geometric_denominator_pos a hβ q).ne'
  apply mul_left_cancel₀ hdiag
  rw [h]
  simp only [le_refl,true_and]
  ring

/-- The coordinate intervals isolated on p.58 in the proof of (76). -/
def geometricCouplingIntervals {n : ℕ} (old next : Fin (n + 1) → ℕ) (lower : Fin n → ℕ)
    (i : Fin n) : Finset ℕ :=
  Finset.Ico (next i.castSucc) (min (lower i) (old i.succ - 1) + 1)

/-- The source restricted summand, reordered into independent old lower
coordinates. It includes the initial Blk transition only once. -/
def geometricRestrictedWeight (a : Rates) (β : ℝ) {n : ℕ}
    (old next : Fin (n + 1) → ℕ) (lower : Fin n → ℕ) (z : Fin n → ℕ) : ℝ :=
  geometricMass a β (old 0) (next 0) * ∏ i : Fin n,
    (a.atSite (z i))⁻¹ * geometricMass a β (z i) (lower i) *
      geometricBlockFactor a β (z i) (next i.castSucc) *
      geometricPushFactor a β (next i.succ) (old i.succ) (lower i)

/-- Finite-coordinate factorization and repeated use of Proposition 5.14,
with both families of support conditions retained explicitly. -/
theorem geometricCoupling_product_contraction (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old : W (n + 1)) (next : Fin (n + 1) → ℕ) (lower : Fin n → ℕ) :
    (∑ z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next lower),
      geometricRestrictedWeight a β old.val next lower z) =
      geometricMass a β (old.val 0) (next 0) * ∏ i : Fin n,
        (a.atSite (lower i))⁻¹ * geometricMass a β (old.val i.succ) (next i.succ) *
          (if next i.castSucc < old.val i.succ ∧ old.val i.succ ≤ next i.succ then 1 else 0) *
          (if next i.castSucc ≤ lower i ∧ lower i < next i.succ then 1 else 0) := by
  unfold geometricRestrictedWeight
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.prod_univ_sum (geometricCouplingIntervals old.val next lower)
    (fun i z => (a.atSite z)⁻¹ * geometricMass a β z (lower i) *
      geometricBlockFactor a β z (next i.castSucc) *
      geometricPushFactor a β (next i.succ) (old.val i.succ) (lower i))]
  apply Finset.prod_congr rfl
  intro i _
  exact geometric_coordinate_sum a hβ (by
    have h := old.property (Fin.castSucc_lt_succ (i := i))
    omega)

/-- The source support transformation in (76). The first scalar transition
supplies the missing bottom endpoint inequality. -/
theorem geometricCoupling_product_support (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old : W (n + 1)) (next : Fin (n + 1) → ℕ) (lower : Fin n → ℕ) :
    (∑ z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next lower),
      geometricRestrictedWeight a β old.val next lower z) =
      (∏ i : Fin n, (a.atSite (lower i))⁻¹) *
        (∏ j : Fin (n + 1), geometricMass a β (old.val j) (next j)) *
        (if SameSizeInterlaces old.val next then 1 else 0) *
        (if Interlaces lower next then 1 else 0) := by
  rw [geometricCoupling_product_contraction a hβ old next lower]
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_indicator (fun i : Fin n => next i.castSucc < old.val i.succ ∧ old.val i.succ ≤ next i.succ),
    prod_indicator (fun i : Fin n => next i.castSucc ≤ lower i ∧ lower i < next i.succ)]
  rw [Fin.prod_univ_succ]
  have heq : (∀ i : Fin n, next i.castSucc < old.val i.succ ∧ old.val i.succ ≤ next i.succ) ↔
      ((∀ i : Fin n, next i.castSucc < old.val i.succ) ∧
        ∀ i : Fin n, old.val i.succ ≤ next i.succ) := by aesop
  simp only [heq]
  have hlower : (∀ i : Fin n, next i.castSucc ≤ lower i ∧ lower i < next i.succ) ↔
      Interlaces lower next := Iff.rfl
  simp only [hlower]
  by_cases hfirst : old.val 0 ≤ next 0
  · have hsame : ((∀ i : Fin n, next i.castSucc < old.val i.succ) ∧
          ∀ i : Fin n, old.val i.succ ≤ next i.succ) ↔ SameSizeInterlaces old.val next := by
      constructor
      · rintro ⟨hcross,hup⟩
        refine ⟨?_,hcross⟩
        intro j
        exact Fin.cases hfirst hup j
      · intro h
        exact ⟨h.2,fun i => h.1 i.succ⟩
    simp only [hsame]
    ring
  · have hmass : geometricMass a β (old.val 0) (next 0) = 0 := by
      simp [geometricMass,hfirst]
    rw [hmass]
    ring

/-- The unnormalised determinant/link identity after restricting the old
lower coordinates as on p.58, lines 6644–6654. -/
theorem proposition515_restricted_product (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old next : W (n + 1)) (lower : W n) :
    (∑ z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next.val lower.val),
      geometricRestrictedWeight a β old.val next.val lower.val z) =
      (Matrix.of (fun i j : Fin (n + 1) => geometricMass a β (old.val i) (next.val j))).det *
        weightedLink a next lower := by
  rw [geometricCoupling_product_support a hβ old next.val lower.val,
    KilledDiscrete.det_geometricMass a hβ old next]
  simp only [KilledDiscrete.killedMass,KilledDiscrete.SurvivesStep,old.property,true_and,
    KilledDiscrete.staircase_survives_iff_sameSizeInterlaces old.val next.val old.property,
    KilledDiscrete.independentMass,KilledDiscrete.mass,weightedLink]
  by_cases hu : SameSizeInterlaces old.val next.val <;>
    by_cases hl : Interlaces lower.val next.val <;> simp [hu,hl]; ring

/-- The positive harmonic normalizations cancel to the right-hand side of
(76) once the restricted product identity is in place. -/
theorem proposition515_restricted_normalized (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old next : W (n + 1)) (lower : W n) :
    (rowH a n lower / rowH a (n + 1) old) *
      (∑ z ∈ Fintype.piFinset (geometricCouplingIntervals old.val next.val lower.val),
        geometricRestrictedWeight a β old.val next.val lower.val z) =
      (rowH a (n + 1) next / rowH a (n + 1) old *
        (Matrix.of (fun i j : Fin (n + 1) => geometricMass a β (old.val i) (next.val j))).det) *
          rowLink a next lower := by
  rw [proposition515_restricted_product a hβ old next lower,rowLink]
  field_simp [rowH_ne_zero a old,rowH_ne_zero a next]

end InhomogeneousModels
