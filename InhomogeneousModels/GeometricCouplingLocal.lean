module

public import InhomogeneousModels.DiscreteArraySupport

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- The b factor in Proposition 5.13. -/
def geometricBlockFactor (a : Rates) (β : ℝ) (x q : ℕ) : ℝ :=
  (if q < x then 1 else 0) + (1 + β * a.atSite q) * (if q = x then 1 else 0)

/-- The Psh factor in Proposition 5.13. -/
def geometricPushFactor (a : Rates) (β : ℝ) (finish old lower : ℕ) : ℝ :=
  if lower < old then geometricMass a β old finish else geometricMass a β (lower + 1) finish

theorem geometricMass_first_step (a : Rates) (β : ℝ) {x y : ℕ} (hxy : x < y) :
    geometricMass a β x y =
      (β * a.atSite x / (1 + β * a.atSite x)) * geometricMass a β (x + 1) y := by
  unfold geometricMass geometricTail
  rw [ite_eq_left hxy.le,ite_eq_left (Nat.succ_le_of_lt hxy),
    Finset.prod_eq_prod_Ico_succ_bot hxy]
  ring

/-- The local recurrence displayed at the end of the proof of Proposition
5.14, written with m+1 in place of m to avoid truncated subtraction. -/
theorem geometric_weighted_recurrence (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {m x : ℕ} (hmx : m < x) :
    (a.atSite (m + 1))⁻¹ * geometricMass a β (m + 1) x * (1 + β * a.atSite (m + 1)) =
      (a.atSite (m + 1))⁻¹ * geometricMass a β (m + 1) x +
        (a.atSite m)⁻¹ * geometricMass a β m x * (1 + β * a.atSite m) := by
  rw [geometricMass_first_step a β hmx]
  field_simp [(a.atSite_pos m).ne',(a.atSite_pos (m+1)).ne',
    (KilledDiscrete.geometric_denominator_pos a hβ m).ne']

/-- Splitting a geometric path at the crossed site, valid also at β=0. -/
theorem geometricMass_crossing (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {u x v : ℕ} (hux : u ≤ x) (hxv : x < v) :
    geometricMass a β u v =
      β * a.atSite x * geometricMass a β u x * geometricMass a β (x + 1) v := by
  have huv : u ≤ v := hux.trans hxv.le
  unfold geometricMass geometricTail
  rw [ite_eq_left huv,ite_eq_left hux,ite_eq_left (Nat.succ_le_of_lt hxv)]
  rw [← Finset.prod_Ico_consecutive _ (hux.trans (Nat.le_succ x)) (Nat.succ_le_of_lt hxv),
    Finset.prod_Ico_succ_top hux]
  field_simp [(KilledDiscrete.geometric_denominator_pos a hβ x).ne',
    (KilledDiscrete.geometric_denominator_pos a hβ v).ne']

/-- The weighted interval sum after cancelling the Blk transition in the
proof of Proposition 5.14. -/
theorem geometric_weighted_block_sum (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {q M x : ℕ} (hqM : q ≤ M) (hMx : M ≤ x) :
    (∑ z ∈ Finset.Ico q (M + 1),
      (a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockFactor a β z q) =
      (a.atSite M)⁻¹ * geometricMass a β M x * (1 + β * a.atSite M) := by
  induction M,hqM using Nat.le_induction with
  | base => simp [geometricBlockFactor]
  | succ M hqM ih =>
    rw [Finset.sum_Ico_succ_top (show q ≤ M + 1 by omega),ih (by omega)]
    have hq : q < M + 1 := by omega
    simp only [geometricBlockFactor,ite_eq_left hq,ite_eq_right hq.ne,mul_zero,add_zero,mul_one]
    rw [add_comm]
    exact (geometric_weighted_recurrence a hβ (show M < x by omega)).symm

/-- E(q) from the proof of Proposition 5.14. The upper endpoint is the
minimum of x' and the old blocking site minus one. -/
def geometricLocalE (a : Rates) (β : ℝ) (q x old finish : ℕ) : ℝ :=
  ∑ z ∈ Finset.Ico q (min x (old - 1) + 1),
    a.atSite x / a.atSite z * geometricMass a β z x * geometricBlockFactor a β z q *
      geometricPushFactor a β finish old x

theorem geometricLocalE_eq_endpoint (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {q x old finish : ℕ} (hq : q ≤ min x (old - 1)) :
    geometricLocalE a β q x old finish =
      a.atSite x * ((a.atSite (min x (old - 1)))⁻¹ *
        geometricMass a β (min x (old - 1)) x *
        (1 + β * a.atSite (min x (old - 1)))) * geometricPushFactor a β finish old x := by
  unfold geometricLocalE
  have heq (z : ℕ) : a.atSite x / a.atSite z * geometricMass a β z x * geometricBlockFactor a β z q *
      geometricPushFactor a β finish old x =
      a.atSite x * ((a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockFactor a β z q) *
        geometricPushFactor a β finish old x := by ring
  simp_rw [heq,← Finset.sum_mul,← Finset.mul_sum]
  rw [geometric_weighted_block_sum a hβ hq (min_le_left _ _)]

/-- The lower endpoint can advance without changing E. -/
theorem geometricLocalE_succ (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {q x old finish : ℕ} (hq : q + 1 ≤ min x (old - 1)) :
    geometricLocalE a β q x old finish = geometricLocalE a β (q + 1) x old finish := by
  rw [geometricLocalE_eq_endpoint a hβ (Nat.le_trans (Nat.le_succ q) hq),
    geometricLocalE_eq_endpoint a hβ hq]

theorem geometricLocalE_endpoint_unpushed (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {x old finish : ℕ} (hx : x < old) :
    geometricLocalE a β (min x (old - 1)) x old finish = geometricMass a β old finish := by
  have hmin : min x (old - 1) = x := min_eq_left (by omega)
  rw [geometricLocalE_eq_endpoint a hβ le_rfl,hmin,geometricPushFactor,ite_eq_left hx]
  simp only [geometricMass,ite_eq_left (le_refl x),geometricTail,Finset.Ico_self,Finset.prod_empty]
  field_simp [(a.atSite_pos x).ne',(KilledDiscrete.geometric_denominator_pos a hβ x).ne']
  field_simp [show 1 + a.atSite x * β ≠ 0 by nlinarith [a.atSite_pos x]]

theorem geometricLocalE_endpoint_pushed (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {x old finish : ℕ} (hold : 0 < old) (hx : old ≤ x) (hfinish : x < finish) :
    geometricLocalE a β (min x (old - 1)) x old finish = geometricMass a β old finish := by
  have hmin : min x (old - 1) = old - 1 := min_eq_right (by omega)
  rw [geometricLocalE_eq_endpoint a hβ le_rfl,hmin,geometricPushFactor,
    ite_eq_right (not_lt.mpr hx),geometricMass_first_step a β (show old - 1 < x by omega),
    show old - 1 + 1 = old by omega,geometricMass_crossing a hβ hx hfinish]
  field_simp [(a.atSite_pos (old - 1)).ne',
    (KilledDiscrete.geometric_denominator_pos a hβ (old - 1)).ne']
  field_simp [show 1 + a.atSite (old - 1) * β ≠ 0 by nlinarith [a.atSite_pos (old - 1)]]
  apply (div_eq_iff (KilledDiscrete.geometric_denominator_pos a hβ (old - 1)).ne').mpr
  ring

/-- The claim E(q)=T(old,finish) in Proposition 5.14. Both endpoint cases
are proved independently, including β=0 throughout. -/
theorem geometricLocalE_eq_mass (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {q x old finish : ℕ} (hq : q ≤ min x (old - 1)) (hold : 0 < old)
    (hfinish : x < finish) :
    geometricLocalE a β q x old finish = geometricMass a β old finish := by
  calc
    _ = geometricLocalE a β (min x (old - 1)) x old finish :=
      (geometricLocalE_eq_endpoint a hβ hq).trans
        (geometricLocalE_eq_endpoint a hβ le_rfl).symm
    _ = _ := by
      by_cases hx : x < old
      · exact geometricLocalE_endpoint_unpushed a hβ hx
      · exact geometricLocalE_endpoint_pushed a hβ hold (Nat.le_of_not_gt hx) hfinish

/-- The Blk factor in the source, expressed without a ratio of transition
probabilities. -/
def geometricBlockKernel (a : Rates) (β : ℝ) (finish old cap : ℕ) : ℝ :=
  geometricMass a β old finish * geometricBlockFactor a β cap finish

theorem geometricBlockKernel_eq_clipped (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {finish old cap : ℕ} (hcap : old ≤ cap) :
    geometricBlockKernel a β finish old cap = geometricClippedMass a β old (some cap) finish := by
  by_cases hlt : finish < cap
  · simp [geometricBlockKernel,geometricBlockFactor,geometricClippedMass,hlt,hlt.ne]
  · by_cases heq : finish = cap
    · subst finish
      simp only [geometricBlockKernel,geometricBlockFactor,geometricClippedMass,
        lt_self_iff_false,ite_false,ite_true,mul_one,zero_add,geometricMass,ite_eq_left hcap]
      exact div_mul_cancel₀ _ (KilledDiscrete.geometric_denominator_pos a hβ cap).ne'
    · simp [geometricBlockKernel,geometricBlockFactor,geometricClippedMass,hlt,heq]

theorem geometricPushFactor_eq_restart (a : Rates) (β : ℝ) (finish old lower : ℕ) :
    geometricPushFactor a β finish old lower = geometricMass a β (max old (lower + 1)) finish := by
  by_cases h : lower < old
  · simp [geometricPushFactor,h]
  · simp [geometricPushFactor,h,max_eq_right (show old ≤ lower + 1 by omega)]

/-- Proposition 5.14 on the interlacing support isolated in its proof. The
minimum endpoint is literal and no division by β is used. -/
theorem proposition514_on_support (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {y q x old finish : ℕ} (hqold : q < old) (hqx : q ≤ x) (hfinish : x < finish) :
    (∑ z ∈ Finset.Ico q (min x (old - 1) + 1),
      (a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockKernel a β q y z *
        geometricPushFactor a β finish old x) =
      (a.atSite x)⁻¹ * geometricMass a β y q * geometricMass a β old finish := by
  have hE := geometricLocalE_eq_mass a hβ
    (show q ≤ min x (old - 1) by omega) (show 0 < old by omega) hfinish
  have hfactor :
      (∑ z ∈ Finset.Ico q (min x (old - 1) + 1),
        (a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockKernel a β q y z *
          geometricPushFactor a β finish old x) =
        (a.atSite x)⁻¹ * geometricMass a β y q * geometricLocalE a β q x old finish := by
    unfold geometricLocalE geometricBlockKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    field_simp [(a.atSite_pos x).ne']
  rw [hfactor,hE]

/-- Proposition 5.14 with the two printed interlacing indicators and every
zero-support case. The positive old upper site follows from strict old
upper-row order in the application. -/
theorem proposition514 (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {y q x old finish : ℕ} (hold : 0 < old) :
    (∑ z ∈ Finset.Ico q (min x (old - 1) + 1),
      (a.atSite z)⁻¹ * geometricMass a β z x * geometricBlockKernel a β q y z *
        geometricPushFactor a β finish old x) =
      (a.atSite x)⁻¹ * geometricMass a β y q * geometricMass a β old finish *
        (if y ≤ q ∧ q < old ∧ old ≤ finish then 1 else 0) *
        (if q ≤ x ∧ x < finish then 1 else 0) := by
  by_cases hqold : q < old
  · by_cases hqx : q ≤ x
    · by_cases hxf : x < finish
      · rw [proposition514_on_support a hβ hqold hqx hxf]
        by_cases hyq : y ≤ q <;> by_cases hof : old ≤ finish <;>
          simp [hyq,hof,hqold,hqx,hxf,geometricMass]
      · have hp : geometricPushFactor a β finish old x = 0 := by
          unfold geometricPushFactor
          split_ifs with hxold
          · simp [geometricMass,show ¬ old ≤ finish by omega]
          · simp [geometricMass,show ¬ x + 1 ≤ finish by omega]
        simp [hp,hxf]
    · have hmin : min x (old - 1) + 1 ≤ q := by have := min_le_left x (old - 1); omega
      rw [Finset.Ico_eq_empty_of_le hmin]
      simp [hqx]
  · have hmin : min x (old - 1) + 1 ≤ q := by have := min_le_right x (old - 1); omega
    rw [Finset.Ico_eq_empty_of_le hmin]
    simp [hqold]

end InhomogeneousModels
