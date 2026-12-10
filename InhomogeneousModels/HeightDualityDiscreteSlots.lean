module

public import InhomogeneousModels.HeightDualityDiscreteWeights

/-! Site and level factors for the discrete correspondence. The geometric
tail is the product of passed sites, and the Bernoulli cap uses the new
previous row. -/
@[expose] public section

noncomputable section
open scoped BigOperators Finset
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality.FiniteColumn

/-- Equation (5) in shifted column coordinates, on its support. -/
def geometricSlotFactor (θ : ℕ → ℕ → ℝ) (f l g : FiniteColumn) (r : ℕ) : ℝ :=
  (∏ c ∈ Finset.Ico (max (f.value r) (l.value r)) (g.value r), θ c r) *
    (if r = 0 ∨ g.value r < f.value (r - 1) then 1 - θ (g.value r) r else 1)

/-- Equation (4) in shifted column coordinates. The pushed floor and the
blocking cap both refer to the updated lower level. -/
def bernoulliSlotFactor (θ : ℕ → ℕ → ℝ) (f l g : FiniteColumn) (r : ℕ) : ℝ :=
  let hi := if r = 0 then none else some (g.value (r - 1))
  (1 - θ (f.value r) r) * delta (capAt hi (max (f.value r) (l.value r))) (g.value r) +
    θ (f.value r) r * delta (capAt hi (max (f.value r + 1) (l.value r))) (g.value r)

private theorem bernoulliSlotFactor_free (θ : ℕ → ℕ → ℝ) {f l g : FiniteColumn}
    (h : BernoulliSupport f l g) (r : ℕ) :
    bernoulliSlotFactor θ f l g r =
      if BernoulliFree f l g r then
        if f.value r < g.value r then θ (f.value r) r else 1 - θ (f.value r) r
      else 1 := by
  obtain ⟨hf,hl⟩ := max_le_iff.mp (h.floor r)
  have hu := h.unit r
  by_cases hpush : f.value r < l.value r
  · have hlg : l.value r = g.value r := by omega
    have hfl : f.value r + 1 ≤ l.value r := by omega
    have hfree : ¬ BernoulliFree f l g r := fun hh => (not_le_of_gt hpush) hh.1
    have hcap : g.value r ≤ g.value (r - 1) := g.antitone (Nat.sub_le r 1)
    unfold bernoulliSlotFactor
    rw [ite_eq_right hfree, max_eq_right hpush.le, max_eq_right hfl, hlg]
    by_cases hr : r = 0 <;> simp [hr, capAt, min_eq_right hcap, delta]
  · have hlf : l.value r ≤ f.value r := le_of_not_gt hpush
    have hmax : max (f.value r + 1) (l.value r) = f.value r + 1 :=
      max_eq_left (hlf.trans (Nat.le_succ _))
    unfold bernoulliSlotFactor
    rw [max_eq_left hlf, hmax]
    by_cases hr : r = 0
    · have hfree : BernoulliFree f l g r := ⟨hlf,Or.inl hr⟩
      rw [ite_eq_left hfree, ite_eq_left hr]
      simp only [capAt, Option.elim_none]
      rcases lt_or_eq_of_le hf with hstep | hhold
      · have he : f.value r + 1 = g.value r := by omega
        simp [delta, hstep, he, Nat.ne_of_lt hstep]
      · simp [delta, hhold]
    · have hcap : g.value r ≤ g.value (r - 1) := g.antitone (Nat.sub_le r 1)
      simp only [hr, ite_false, capAt, Option.elim_some, min_eq_right (hf.trans hcap)]
      by_cases hb : f.value r < g.value (r - 1)
      · have hfree : BernoulliFree f l g r := ⟨hlf,Or.inr hb⟩
        have hfit : f.value r + 1 ≤ g.value (r - 1) := by omega
        rw [ite_eq_left hfree, min_eq_right hfit]
        rcases lt_or_eq_of_le hf with hstep | hhold
        · have he : f.value r + 1 = g.value r := by omega
          simp [delta, hstep, he, Nat.ne_of_lt hstep]
        · simp [delta, hhold]
      · have he : g.value (r - 1) = f.value r := by omega
        have hhold : f.value r = g.value r := by omega
        have hfree : ¬ BernoulliFree f l g r := fun h => h.2.elim hr hb
        rw [ite_eq_right hfree, he, min_eq_left (Nat.le_succ _), hhold]
        simp [delta]

/-- Group the Bernoulli trials into level-factor order, with all forced
updates contributing one. The bound allows checked finite-depth use. -/
theorem bernoulliColumnWeight_eq_prod_slots (θ : ℕ → ℕ → ℝ)
    {f l g : FiniteColumn} (h : BernoulliSupport f l g) (R : ℕ) (hR : g.cutoff 0 < R) :
    bernoulliColumnWeight θ f l g =
      ∏ r ∈ Finset.range R, bernoulliSlotFactor θ f l g r := by
  let F (r : ℕ) :=
    if BernoulliFree f l g r then
      if f.value r < g.value r then θ (f.value r) r else 1 - θ (f.value r) r
    else 1
  have hF (r : ℕ) : bernoulliSlotFactor θ f l g r = F r := bernoulliSlotFactor_free θ h r
  simp_rw [hF]
  unfold bernoulliColumnWeight bernoulliTrialSet
  rw [Finset.prod_filter]
  change ∏ r ∈ Finset.range (g.cutoff 0 + 1), F r = ∏ r ∈ Finset.range R, F r
  apply Finset.prod_subset
  · exact Finset.range_mono (Nat.succ_le_of_lt hR)
  · intro r _ hsmall
    have hfree : ¬ BernoulliFree f l g r := by
      intro he
      have hmem : r ∈ bernoulliTrialSet f l g := mem_bernoulliTrialSet.mpr he
      exact hsmall (Finset.mem_filter.mp hmem).1
    exact ite_eq_right hfree

private theorem geometric_factors_at_level (θ : ℕ → ℕ → ℝ) (f l g : FiniteColumn) (r : ℕ) :
    (∏ c ∈ (Finset.range (g.value 0 + 1)).filter
        (fun c => GeometricYes f l g r c ∨ GeometricNo f g r c),
      if GeometricYes f l g r c then θ c r else 1 - θ c r) =
      geometricSlotFactor θ f l g r := by
  let a := max (f.value r) (l.value r)
  let b := g.value r
  have hb : b ≤ g.value 0 := g.antitone (Nat.zero_le r)
  let B : Finset ℕ := if r = 0 ∨ b < f.value (r-1) then {b} else ∅
  have hB (c : ℕ) : c ∈ B ↔ GeometricNo f g r c := by
    rw [GeometricNo]
    change c ∈ B ↔ c = b ∧ (r = 0 ∨ c < f.value (r-1))
    by_cases hc : c = b
    · subst c
      by_cases hstop : r = 0 ∨ b < f.value (r-1) <;> simp [B, hstop]
    · by_cases hstop : r = 0 ∨ b < f.value (r-1) <;> simp [B, hstop, hc]
  have he : (Finset.range (g.value 0 + 1)).filter
      (fun c => GeometricYes f l g r c ∨ GeometricNo f g r c) = Finset.Ico a b ∪ B := by
    ext c
    rw [Finset.mem_filter, Finset.mem_union, hB]
    simp only [GeometricYes, Finset.mem_Ico, a, b]
    constructor
    · exact And.right
    · intro hc
      refine ⟨Finset.mem_range.mpr ?_,hc⟩
      rcases hc with hc | hc
      · exact (hc.2.trans_le hb).trans (Nat.lt_succ_self _)
      · exact Nat.lt_succ_of_le (hc.1.trans_le hb)
  have hd : Disjoint (Finset.Ico a b) B := by
    refine Finset.disjoint_left.mpr ?_
    intro c hca hcb
    have he := ((hB c).mp hcb).1
    have hn := (Finset.mem_Ico.mp hca).2
    omega
  rw [he, Finset.prod_union hd]
  have hpass : (∏ c ∈ Finset.Ico a b,
      if GeometricYes f l g r c then θ c r else 1 - θ c r) = ∏ c ∈ Finset.Ico a b, θ c r := by
    apply Finset.prod_congr rfl
    intro c hc
    exact ite_eq_left (Finset.mem_Ico.mp hc)
  rw [hpass, geometricSlotFactor]
  change _ * (∏ c ∈ B, if GeometricYes f l g r c then θ c r else 1 - θ c r) = _
  by_cases hstop : r = 0 ∨ b < f.value (r-1)
  · have hnot : ¬ GeometricYes f l g r b := fun h => (lt_irrefl b) h.2
    simp [B, b, a, hstop, hnot]
  · simp [B, b, a, hstop]

/-- Group all geometric trials by the level of the moving particle.
Rows beyond the first packed cap use no free trial. -/
theorem geometricColumnWeight_eq_prod_slots (θ : ℕ → ℕ → ℝ)
    {f l g : FiniteColumn} (h : GeometricSupport f l g) (R : ℕ) (hR : f.cutoff 0 < R) :
    geometricColumnWeight θ f l g =
      ∏ r ∈ Finset.range R, geometricSlotFactor θ f l g r := by
  unfold geometricColumnWeight geometricTrialSet
  rw [Finset.prod_filter]
  change (∏ q ∈ (Finset.range (f.cutoff 0 + 1)) ×ˢ (Finset.range (g.value 0 + 1)),
      if GeometricYes f l g q.1 q.2 ∨ GeometricNo f g q.1 q.2 then
        if GeometricYes f l g q.1 q.2 then θ q.2 q.1 else 1 - θ q.2 q.1 else 1) = _
  rw [Finset.prod_product]
  simp_rw [← Finset.prod_filter, geometric_factors_at_level]
  apply Finset.prod_subset
  · exact Finset.range_mono (Nat.succ_le_of_lt hR)
  · intro r _ hr
    have hbound : f.cutoff 0 + 1 ≤ r := Nat.le_of_not_lt (fun h => hr (Finset.mem_range.mpr h))
    have hr0 : r ≠ 0 := by omega
    have hp : f.value (r-1) = 0 := by
      have hf := f.antitone (show f.cutoff 0 ≤ r-1 by omega)
      have he := f.cutoff_spec 0
      omega
    have hg : g.value r = 0 := by
      have hc := h.cap (r-1)
      rw [show r-1+1 = r by omega, hp] at hc
      omega
    have hlo : max (f.value r) (l.value r) = 0 := by
      have hle := h.floor r
      omega
    simp [geometricSlotFactor, hr0, hp, hg, hlo]

end InhomogeneousModels.HeightDuality.FiniteColumn
