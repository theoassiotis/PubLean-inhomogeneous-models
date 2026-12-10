module

public import InhomogeneousModels.RowKilledDiscrete

@[expose] public section

open Set
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- The two clipped atoms in the Bernoulli update (4), before choosing
the surrounding rows. -/
def bernoulliClippedMass (a : Rates) (α : ℝ) (old floor : ℕ)
    (cap : Option ℕ) (finish : ℕ) : ℝ :=
  (1 - α * a.atSite old) * delta (capAt cap (max old floor)) finish +
    (α * a.atSite old) * delta (capAt cap (max (old + 1) floor)) finish

theorem bernoulliSlotMass_eq_clipped {N : ℕ} (a : Rates) (α : ℝ)
    (x y : RawArray N) (q : Slot N) :
    bernoulliSlotMass a α x y q =
      bernoulliClippedMass a α (x q.1 q.2) (lowerLeftFloor y q)
        (lowerRight y q) (y q.1 q.2) := rfl

theorem bernoulliClippedMass_nonneg (a : Rates) {α : ℝ} (hα : BernoulliBound a α)
    (old floor : ℕ) (cap : Option ℕ) (finish : ℕ) :
    0 ≤ bernoulliClippedMass a α old floor cap finish := by
  have hp : 0 ≤ α * a.atSite old := mul_nonneg hα.1 (a.atSite_pos _).le
  have hq : 0 ≤ 1 - α * a.atSite old := sub_nonneg.mpr (KilledDiscrete.bernoulli_rate_bound a hα old)
  unfold bernoulliClippedMass delta
  split_ifs <;> positivity

theorem bernoulliClippedMass_hasSum (a : Rates) (α : ℝ)
    (old floor : ℕ) (cap : Option ℕ) :
    HasSum (bernoulliClippedMass a α old floor cap) 1 := by
  have h₀ := (hasSum_ite_eq (capAt cap (max old floor)) (1 - α * a.atSite old))
  have h₁ := (hasSum_ite_eq (capAt cap (max (old + 1) floor)) (α * a.atSite old))
  have heq : bernoulliClippedMass a α old floor cap =
      fun y => (if y = capAt cap (max old floor) then 1 - α * a.atSite old else 0) +
        (if y = capAt cap (max (old + 1) floor) then α * a.atSite old else 0) := by
    funext y
    have atom (c : ℝ) (k : ℕ) : c * delta k y = if y = k then c else 0 := by
      by_cases h : y = k
      · subst y; simp [delta]
      · simp [delta, h, Ne.symm h]
    simp only [bernoulliClippedMass, atom]
  rw [heq]
  convert h₀.add h₁ using 1
  ring

theorem bernoulliClippedMass_support (a : Rates) (α : ℝ)
    (old floor : ℕ) (cap : Option ℕ) {finish : ℕ}
    (h : bernoulliClippedMass a α old floor cap finish ≠ 0) :
    finish = capAt cap (max old floor) ∨ finish = capAt cap (max (old + 1) floor) := by
  by_contra hn
  push Not at hn
  exact h (by simp [bernoulliClippedMass, delta, Ne.symm hn.1, Ne.symm hn.2])

/-- The Warren–Windridge tail at the old blocking site, as in (5). -/
def geometricClippedMass (a : Rates) (β : ℝ) (start : ℕ)
    (cap : Option ℕ) (finish : ℕ) : ℝ :=
  match cap with
  | none => geometricMass a β start finish
  | some stop => if finish < stop then geometricMass a β start finish
    else if finish = stop then geometricTail a β start stop else 0

theorem geometricSlotMass_eq_clipped {N : ℕ} (a : Rates) (β : ℝ)
    (x y : RawArray N) (q : Slot N) :
    geometricSlotMass a β x y q =
      geometricClippedMass a β (max (x q.1 q.2) (lowerLeftFloor y q))
        (lowerRight x q) (y q.1 q.2) := rfl

theorem geometricClippedMass_nonneg (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    (start : ℕ) (cap : Option ℕ) (finish : ℕ) :
    0 ≤ geometricClippedMass a β start cap finish := by
  cases cap with
  | none => exact KilledDiscrete.geometricMass_nonneg a hβ _ _
  | some stop =>
    simp only [geometricClippedMass]
    split_ifs
    · exact KilledDiscrete.geometricMass_nonneg a hβ _ _
    · exact Finset.prod_nonneg fun k _ => KilledDiscrete.geometric_pass_nonneg a hβ k
    · exact le_rfl

private theorem geometric_prefix_sum (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {start stop : ℕ} (h : start ≤ stop) :
    (∑ y ∈ Finset.range stop, geometricMass a β start y) =
      1 - geometricTail a β start stop := by
  have hsmall : (∑ y ∈ Finset.range start, geometricMass a β start y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [geometricMass, show ¬ start ≤ y by have := Finset.mem_range.mp hy; omega]
  have hsum := KilledDiscrete.geometric_partial_sum a hβ start (stop - start)
  rw [Nat.add_sub_of_le h] at hsum
  rw [← Finset.sum_range_add_sum_Ico _ h, hsmall, zero_add]
  rw [Finset.sum_Ico_eq_sum_range]
  exact hsum

theorem geometricClippedMass_hasSum (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    (start : ℕ) (cap : Option ℕ) (hcap : ∀ stop, cap = some stop → start ≤ stop) :
    HasSum (geometricClippedMass a β start cap) 1 := by
  cases cap with
  | none => exact KilledDiscrete.geometricMass_hasSum a hβ start
  | some stop =>
    have hs : Summable (geometricClippedMass a β start (some stop)) := by
      apply summable_of_ne_finset_zero (s := Finset.range (stop + 1))
      intro y hy
      have hle : stop < y := by have := Finset.mem_range.not.mp hy; omega
      simp [geometricClippedMass, not_lt.mpr hle.le, hle.ne']
    apply hs.hasSum_iff.mpr
    rw [tsum_eq_sum (s := Finset.range (stop + 1)) ?_, Finset.sum_range_succ]
    · have hprefix : (∑ y ∈ Finset.range stop, geometricClippedMass a β start (some stop) y) =
          ∑ y ∈ Finset.range stop, geometricMass a β start y := by
        exact Finset.sum_congr rfl (fun y hy => by
          simp [geometricClippedMass, Finset.mem_range.mp hy])
      rw [hprefix, geometric_prefix_sum a hβ (hcap stop rfl)]
      simp [geometricClippedMass]
    · intro y hy
      have hle : stop < y := by have := Finset.mem_range.not.mp hy; omega
      simp [geometricClippedMass, not_lt.mpr hle.le, hle.ne']

theorem geometricClippedMass_support (a : Rates) (β : ℝ)
    (start : ℕ) (cap : Option ℕ) (hcap : ∀ stop, cap = some stop → start ≤ stop)
    {finish : ℕ} (h : geometricClippedMass a β start cap finish ≠ 0) :
    start ≤ finish ∧ ∀ stop, cap = some stop → finish ≤ stop := by
  cases cap with
  | none =>
    refine ⟨?_, by simp⟩
    by_contra hn
    exact h (by simp [geometricClippedMass, geometricMass, hn])
  | some stop =>
    have hsc := hcap stop rfl
    by_cases hf : finish < stop
    · have hs : start ≤ finish := by
        by_contra hn
        exact h (by simp [geometricClippedMass, hf, geometricMass, hn])
      exact ⟨hs, fun z he => Option.some.inj he ▸ hf.le⟩
    · by_cases he : finish = stop
      · exact ⟨he ▸ hsc, fun z hz => by rw [he, Option.some.inj hz]⟩
      · exact (h (by simp [geometricClippedMass, hf, he])).elim

/-- The lower-left push floor for an upper row coordinate. -/
def rowFloor {n : ℕ} (lower : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  if hi : 0 < i.val then lower ⟨i.val - 1, by omega⟩ + 1 else 0

/-- The blocking coordinate of the lower row. -/
def rowCap {n : ℕ} (lower : Fin n → ℕ) (i : Fin (n + 1)) : Option ℕ :=
  if hi : i.val < n then some (lower ⟨i.val, hi⟩) else none

@[simp] theorem rowFloor_zero {n : ℕ} (lower : Fin n → ℕ) : rowFloor lower 0 = 0 := by
  simp [rowFloor]

@[simp] theorem rowFloor_succ {n : ℕ} (lower : Fin n → ℕ) (i : Fin n) :
    rowFloor lower i.succ = lower i + 1 := by simp [rowFloor]

@[simp] theorem rowCap_castSucc {n : ℕ} (lower : Fin n → ℕ) (i : Fin n) :
    rowCap lower i.castSucc = some (lower i) := by simp [rowCap, i.isLt]

@[simp] theorem rowCap_last {n : ℕ} (lower : Fin n → ℕ) :
    rowCap lower (Fin.last n) = none := by simp [rowCap]

/-- Legal updated lower rows make the two clipping bounds compatible. -/
theorem rowFloor_le_cap {n : ℕ} (lower : W n) (i : Fin (n + 1))
    (stop : ℕ) (hstop : rowCap lower.val i = some stop) :
    rowFloor lower.val i ≤ stop := by
  unfold rowCap at hstop
  split_ifs at hstop with hi
  · have he : stop = lower.val ⟨i.val, hi⟩ := (Option.some.inj hstop).symm
    rw [he]
    unfold rowFloor
    split_ifs with hip
    · have hl : (⟨i.val - 1, by omega⟩ : Fin n) < ⟨i.val, hi⟩ := by
        change i.val - 1 < i.val
        omega
      exact Nat.succ_le_of_lt (lower.property hl)
    · exact Nat.zero_le _

/-- Pointwise intervals against the new lower row imply interlacing
and strict order of the updated upper row. -/
theorem row_bounds_interlace {n : ℕ} (lower : W n) (upper : Fin (n + 1) → ℕ)
    (hfloor : ∀ i, rowFloor lower.val i ≤ upper i)
    (hcap : ∀ i stop, rowCap lower.val i = some stop → upper i ≤ stop) :
    Interlaces lower.val upper ∧ StrictMono upper := by
  have hint : Interlaces lower.val upper := by
    intro i
    refine ⟨hcap i.castSucc _ (rowCap_castSucc _ _), ?_⟩
    have h := hfloor i.succ
    rw [rowFloor_succ] at h
    omega
  refine ⟨hint, ?_⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (hint i).1.trans_lt (hint i).2

/-- A simultaneous Bernoulli row update moves each particle by zero or one. -/
def BernoulliRowMoves {n : ℕ} (old new : Fin n → ℕ) : Prop :=
  ∀ i, old i ≤ new i ∧ new i ≤ old i + 1

/-- The Bernoulli update after the lower row has been updated. -/
def bernoulliRowUpdate {n : ℕ} (old : Fin (n + 1) → ℕ)
    (lower : Fin n → ℕ) (draw : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  fun i => capAt (rowCap lower i) (max (old i + draw i) (rowFloor lower i))

private theorem capAt_lower_bound {cap : Option ℕ} {v lo : ℕ}
    (hv : lo ≤ v) (hcap : ∀ stop, cap = some stop → lo ≤ stop) :
    lo ≤ capAt cap v := by
  cases cap with
  | none => exact hv
  | some stop => exact le_min (hcap stop rfl) hv

private theorem capAt_le (cap : Option ℕ) (v : ℕ) : capAt cap v ≤ v := by
  cases cap with
  | none => exact le_rfl
  | some stop => exact min_le_right _ _

private theorem capAt_le_cap {cap : Option ℕ} {stop v : ℕ} (h : cap = some stop) :
    capAt cap v ≤ stop := by rw [h]; exact min_le_left _ _

private theorem rowCap_old_le {n : ℕ} {lower oldLower : Fin n → ℕ}
    {old : Fin (n + 1) → ℕ} (hint : Interlaces oldLower old)
    (hlower : ∀ i, oldLower i ≤ lower i) (i : Fin (n + 1)) :
    ∀ stop, rowCap lower i = some stop → old i ≤ stop := by
  intro stop h
  unfold rowCap at h
  split_ifs at h with hi
  have he := Option.some.inj h
  have hx := (hint ⟨i.val, hi⟩).1.trans (hlower ⟨i.val, hi⟩)
  simpa only [Fin.castSucc_mk, he] using hx

private theorem rowFloor_le_old_succ {n : ℕ} {lower oldLower : Fin n → ℕ}
    {old : Fin (n + 1) → ℕ} (hint : Interlaces oldLower old)
    (hmoves : BernoulliRowMoves oldLower lower) (i : Fin (n + 1)) :
    rowFloor lower i ≤ old i + 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [rowFloor_succ]
    have h₀ := hmoves j
    have h₁ := (hint j).2
    omega

/-- The Bernoulli clipping in (4) preserves the unit-move bounds,
interlacing with the new lower row and strict upper-row order. -/
theorem bernoulliRowUpdate_legal {n : ℕ} (old : W (n + 1)) (oldLower lower : W n)
    (hint : Interlaces oldLower.val old.val)
    (hlower : BernoulliRowMoves oldLower.val lower.val)
    (draw : Fin (n + 1) → ℕ) (hdraw : ∀ i, draw i ≤ 1) :
    BernoulliRowMoves old.val (bernoulliRowUpdate old.val lower.val draw) ∧
      Interlaces lower.val (bernoulliRowUpdate old.val lower.val draw) ∧
      StrictMono (bernoulliRowUpdate old.val lower.val draw) := by
  have hfloor (i : Fin (n + 1)) :
      rowFloor lower.val i ≤ bernoulliRowUpdate old.val lower.val draw i := by
    exact capAt_lower_bound (le_max_right _ _)
      (fun stop hstop => rowFloor_le_cap lower i stop hstop)
  have hcap (i : Fin (n + 1)) (stop : ℕ) (hstop : rowCap lower.val i = some stop) :
      bernoulliRowUpdate old.val lower.val draw i ≤ stop := capAt_le_cap hstop
  have hlegal := row_bounds_interlace lower _ hfloor hcap
  refine ⟨?_, hlegal⟩
  intro i
  refine ⟨?_, ?_⟩
  · exact capAt_lower_bound ((Nat.le_add_right _ _).trans (le_max_left _ _))
      (rowCap_old_le hint (fun j => (hlower j).1) i)
  · exact (capAt_le _ _).trans (max_le
      (Nat.add_le_add_left (hdraw i) _)
      (rowFloor_le_old_succ hint hlower i))

/-- The old and updated lower rows in a geometric step make the pushed
starting point lie below the old blocking site. -/
theorem geometric_pushedStart_le_oldCap {n : ℕ} (oldLower lower : Fin n → ℕ)
    (old : Fin (n + 1) → ℕ) (hint : Interlaces oldLower old)
    (hnocross : ∀ i j : Fin n, i < j → lower i < oldLower j)
    (i : Fin (n + 1)) (stop : ℕ) (hstop : rowCap oldLower i = some stop) :
    max (old i) (rowFloor lower i) ≤ stop := by
  apply max_le
  · exact rowCap_old_le hint (fun _ => le_rfl) i stop hstop
  · unfold rowCap at hstop
    split_ifs at hstop with hi
    rw [← Option.some.inj hstop]
    unfold rowFloor
    split_ifs with hip
    · apply Nat.succ_le_of_lt
      apply hnocross ⟨i.val - 1, by omega⟩ ⟨i.val, hi⟩
      change i.val - 1 < i.val
      omega
    · exact Nat.zero_le _

/-- The all-pairs same-size path condition follows from its adjacent form. -/
theorem sameSizeInterlaces_allPairs {n : ℕ} {old lower : Fin (n + 1) → ℕ}
    (hold : StrictMono old) (h : SameSizeInterlaces old lower) :
    ∀ i j, i < j → lower i < old j := by
  intro i j hij
  have hi : i.val < n := by have := j.isLt; change i.val < j.val at hij; omega
  let k : Fin n := ⟨i.val, hi⟩
  have h₀ := h.2 k
  have h₁ : k.succ ≤ j := hij
  exact h₀.trans_le (hold.monotone h₁)

/-- Bounds from the capped geometric draw imply the interlacing in (5)
with both the new lower row and the old upper row. -/
theorem geometricRow_bounds_legal {n : ℕ} (old : W (n + 1))
    (oldLower lower : W n) (hint : Interlaces oldLower.val old.val)
    (hlower : ∀ i, oldLower.val i ≤ lower.val i)
    (new : Fin (n + 1) → ℕ)
    (hstart : ∀ i, max (old.val i) (rowFloor lower.val i) ≤ new i)
    (hcap : ∀ i stop, rowCap oldLower.val i = some stop → new i ≤ stop) :
    Interlaces lower.val new ∧ StrictMono new ∧
      (∀ i, old.val i ≤ new i) ∧
      (∀ i : Fin n, new i.castSucc < old.val i.succ) := by
  have hfloor (i) : rowFloor lower.val i ≤ new i := (le_max_right _ _).trans (hstart i)
  have hnewCap (i : Fin (n + 1)) (stop : ℕ) (hs : rowCap lower.val i = some stop) :
      new i ≤ stop := by
    unfold rowCap at hs
    split_ifs at hs with hi
    have he := Option.some.inj hs
    have h := hcap i (oldLower.val ⟨i.val, hi⟩) (by simp [rowCap, hi])
    exact h.trans (by simpa only [he] using hlower ⟨i.val, hi⟩)
  have hlegal := row_bounds_interlace lower new hfloor hnewCap
  refine ⟨hlegal.1, hlegal.2, fun i => (le_max_left _ _).trans (hstart i), ?_⟩
  intro i
  exact (hcap i.castSucc _ (rowCap_castSucc _ _)).trans_lt (hint i).2

private theorem productMass_hasSum {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hnonneg : ∀ i y, 0 ≤ f i y) (hsum : ∀ i, HasSum (f i) 1) :
    HasSum (fun y : Fin n → ℕ => ∏ i, f i (y i)) 1 := by
  let μ : Fin n → MeasureTheory.Measure ℕ := fun i =>
    MeasureTheory.Measure.sum (fun y => ENNReal.ofReal (f i y) • MeasureTheory.Measure.dirac y)
  let : ∀ i, MeasureTheory.IsProbabilityMeasure (μ i) :=
    fun i => (hsum i).isProbabilityMeasure_sum_dirac (hnonneg i)
  let ν := MeasureTheory.Measure.pi μ
  let p := ν.toPMF
  have hp (y : Fin n → ℕ) : p y = ENNReal.ofReal (∏ i, f i (y i)) := by
    rw [MeasureTheory.Measure.toPMF_apply, MeasureTheory.Measure.pi_singleton]
    simp only [μ, MeasureTheory.Measure.sum_smul_dirac_singleton,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hnonneg i (y i))]
  have hs := ENNReal.summable_toReal p.tsum_coe_ne_top
  have he : (fun y => (p y).toReal) = fun y : Fin n → ℕ => ∏ i, f i (y i) := by
    funext y
    rw [hp, ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => hnonneg i (y i)))]
  rw [← he]
  apply hs.hasSum_iff.mpr
  rw [← ENNReal.tsum_toReal_eq (fun y => p.apply_ne_top y), p.tsum_coe, ENNReal.toReal_one]

/-- Conditional law of an upper Bernoulli row, with the new lower row fixed. -/
def bernoulliRowMass (a : Rates) (α : ℝ) {n : ℕ} (old : Fin (n + 1) → ℕ)
    (lower : Fin n → ℕ) (new : Fin (n + 1) → ℕ) : ℝ :=
  ∏ i, bernoulliClippedMass a α (old i) (rowFloor lower i) (rowCap lower i) (new i)

theorem bernoulliRowMass_nonneg (a : Rates) {α : ℝ} (hα : BernoulliBound a α)
    {n : ℕ} (old : Fin (n + 1) → ℕ) (lower : Fin n → ℕ) (new : Fin (n + 1) → ℕ) :
    0 ≤ bernoulliRowMass a α old lower new :=
  Finset.prod_nonneg fun _ _ => bernoulliClippedMass_nonneg a hα _ _ _ _

theorem bernoulliRowMass_hasSum (a : Rates) {α : ℝ} (hα : BernoulliBound a α)
    {n : ℕ} (old : Fin (n + 1) → ℕ) (lower : Fin n → ℕ) :
    HasSum (bernoulliRowMass a α old lower) 1 :=
  productMass_hasSum _ (fun _ _ => bernoulliClippedMass_nonneg a hα _ _ _ _)
    (fun _ => bernoulliClippedMass_hasSum a α _ _ _)

theorem bernoulliRowMass_support (a : Rates) (α : ℝ) {n : ℕ}
    (old : W (n + 1)) (oldLower lower : W n)
    (hint : Interlaces oldLower.val old.val)
    (hlower : BernoulliRowMoves oldLower.val lower.val)
    (new : Fin (n + 1) → ℕ) (h : bernoulliRowMass a α old.val lower.val new ≠ 0) :
    BernoulliRowMoves old.val new ∧ Interlaces lower.val new ∧ StrictMono new := by
  have hs (i : Fin (n + 1)) := bernoulliClippedMass_support a α (old.val i)
    (rowFloor lower.val i) (rowCap lower.val i)
    ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i))
  let draw : Fin (n + 1) → ℕ := fun i =>
    if new i = capAt (rowCap lower.val i) (max (old.val i) (rowFloor lower.val i)) then 0 else 1
  have hdraw : ∀ i, draw i ≤ 1 := by intro i; dsimp [draw]; split_ifs <;> omega
  have heq : new = bernoulliRowUpdate old.val lower.val draw := by
    funext i
    by_cases h₀ : new i = capAt (rowCap lower.val i) (max (old.val i) (rowFloor lower.val i))
    · simp only [bernoulliRowUpdate, draw, ite_eq_left h₀, Nat.add_zero]
      exact h₀
    · simp only [bernoulliRowUpdate, draw, ite_eq_right h₀]
      exact (hs i).resolve_left h₀
  rw [heq]
  exact bernoulliRowUpdate_legal old oldLower lower hint hlower draw hdraw

/-- Conditional geometric upper-row law. The draw begins at the pushed
site and is capped at the old lower-row coordinate. -/
def geometricRowMass (a : Rates) (β : ℝ) {n : ℕ} (old : Fin (n + 1) → ℕ)
    (oldLower lower : Fin n → ℕ) (new : Fin (n + 1) → ℕ) : ℝ :=
  ∏ i, geometricClippedMass a β (max (old i) (rowFloor lower i)) (rowCap oldLower i) (new i)

theorem geometricRowMass_nonneg (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old : Fin (n + 1) → ℕ) (oldLower lower : Fin n → ℕ)
    (new : Fin (n + 1) → ℕ) :
    0 ≤ geometricRowMass a β old oldLower lower new :=
  Finset.prod_nonneg fun _ _ => geometricClippedMass_nonneg a hβ _ _ _

theorem geometricRowMass_hasSum (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old : W (n + 1)) (oldLower lower : W n)
    (hint : Interlaces oldLower.val old.val)
    (hnocross : ∀ i j : Fin n, i < j → lower.val i < oldLower.val j) :
    HasSum (geometricRowMass a β old.val oldLower.val lower.val) 1 :=
  productMass_hasSum _ (fun _ _ => geometricClippedMass_nonneg a hβ _ _ _)
    (fun i => geometricClippedMass_hasSum a hβ _ _
      (geometric_pushedStart_le_oldCap oldLower.val lower.val old.val hint hnocross i))

theorem geometricRowMass_support (a : Rates) (β : ℝ) {n : ℕ}
    (old : W (n + 1)) (oldLower lower : W n)
    (hint : Interlaces oldLower.val old.val)
    (hlower : ∀ i, oldLower.val i ≤ lower.val i)
    (hnocross : ∀ i j : Fin n, i < j → lower.val i < oldLower.val j)
    (new : Fin (n + 1) → ℕ) (h : geometricRowMass a β old.val oldLower.val lower.val new ≠ 0) :
    Interlaces lower.val new ∧ StrictMono new ∧
      (∀ i, old.val i ≤ new i) ∧
      (∀ i : Fin n, new i.castSucc < old.val i.succ) := by
  have hs (i : Fin (n + 1)) := geometricClippedMass_support a β
    (max (old.val i) (rowFloor lower.val i)) (rowCap oldLower.val i)
    (geometric_pushedStart_le_oldCap oldLower.val lower.val old.val hint hnocross i)
    ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i))
  exact geometricRow_bounds_legal old oldLower lower hint hlower new
    (fun i => (hs i).1) (fun i => (hs i).2)

theorem bernoulliRowMass_chamber_hasSum (a : Rates) {α : ℝ} (hα : BernoulliBound a α)
    {n : ℕ} (old : W (n + 1)) (oldLower lower : W n)
    (hint : Interlaces oldLower.val old.val)
    (hlower : BernoulliRowMoves oldLower.val lower.val) :
    HasSum (fun new : W (n + 1) => bernoulliRowMass a α old.val lower.val new.val) 1 := by
  have hs : Function.support (bernoulliRowMass a α old.val lower.val) ⊆
      {new | StrictMono new} := fun new hn =>
    (bernoulliRowMass_support a α old oldLower lower hint hlower new hn).2.2
  exact (hasSum_subtype_iff_of_support_subset hs).2
    (bernoulliRowMass_hasSum a hα old.val lower.val)

theorem geometricRowMass_chamber_hasSum (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (old : W (n + 1)) (oldLower lower : W n)
    (hint : Interlaces oldLower.val old.val)
    (hlower : ∀ i, oldLower.val i ≤ lower.val i)
    (hnocross : ∀ i j : Fin n, i < j → lower.val i < oldLower.val j) :
    HasSum (fun new : W (n + 1) => geometricRowMass a β old.val oldLower.val lower.val new.val) 1 := by
  have hs : Function.support (geometricRowMass a β old.val oldLower.val lower.val) ⊆
      {new | StrictMono new} := fun new hn =>
    (geometricRowMass_support a β old oldLower lower hint hlower hnocross new hn).2.1
  exact (hasSum_subtype_iff_of_support_subset hs).2
    (geometricRowMass_hasSum a hβ old oldLower lower hint hnocross)

/-- The site coordinates from the literal array definition agree with
the row clipping conventions after identifying the previous row. -/
theorem lowerRight_eq_rowCap {N : ℕ} (z : RawArray N) (n : ℕ) (hn : n + 1 < N)
    (i : Fin (n + 1 + 1)) :
    lowerRight z ⟨⟨n + 1, hn⟩, i⟩ = rowCap (z ⟨n, by omega⟩) i := by
  unfold lowerRight rowCap
  simp only [Fin.val_mk]
  split_ifs <;> rfl

theorem lowerLeftFloor_eq_rowFloor {N : ℕ} (z : RawArray N) (n : ℕ) (hn : n + 1 < N)
    (i : Fin (n + 1 + 1)) :
    lowerLeftFloor z ⟨⟨n + 1, hn⟩, i⟩ = rowFloor (z ⟨n, by omega⟩) i := by
  unfold lowerLeftFloor rowFloor
  simp only [Fin.val_mk]
  split_ifs <;> rfl

theorem bernoulliSlotMass_bottom {N : ℕ} (a : Rates) (α : ℝ)
    (x y : RawArray N) (hN : 0 < N) :
    bernoulliSlotMass a α x y ⟨⟨0, hN⟩, 0⟩ =
      bernoulliMass a α (x ⟨0, hN⟩ 0) (y ⟨0, hN⟩ 0) := by
  unfold bernoulliSlotMass lowerLeftFloor lowerRight capAt
  simp only [Fin.val_zero, Nat.lt_irrefl]
  unfold bernoulliMass delta
  by_cases h₀ : y ⟨0, hN⟩ 0 = x ⟨0, hN⟩ 0
  · have h₁ : y ⟨0, hN⟩ 0 ≠ x ⟨0, hN⟩ 0 + 1 := by omega
    simp [h₀]
  · by_cases h₁ : y ⟨0, hN⟩ 0 = x ⟨0, hN⟩ 0 + 1
    · simp [h₁]
    · simp [h₀, h₁, Ne.symm h₀, Ne.symm h₁]

theorem geometricSlotMass_bottom {N : ℕ} (a : Rates) (β : ℝ)
    (x y : RawArray N) (hN : 0 < N) :
    geometricSlotMass a β x y ⟨⟨0, hN⟩, 0⟩ =
      geometricMass a β (x ⟨0, hN⟩ 0) (y ⟨0, hN⟩ 0) := by
  simp [geometricSlotMass, lowerLeftFloor, lowerRight]

/-- Equation (4), grouped into the conditional row law. -/
theorem bernoulliRowMass_eq_slot_product {N : ℕ} (a : Rates) (α : ℝ)
    (x y : RawArray N) (n : ℕ) (hn : n + 1 < N) :
    bernoulliRowMass a α (x ⟨n + 1, hn⟩) (y ⟨n, by omega⟩) (y ⟨n + 1, hn⟩) =
      ∏ i : Fin (n + 1 + 1), bernoulliSlotMass a α x y ⟨⟨n + 1, hn⟩, i⟩ := by
  apply Finset.prod_congr rfl
  intro i _
  rw [bernoulliSlotMass_eq_clipped, lowerRight_eq_rowCap, lowerLeftFloor_eq_rowFloor]

/-- Equation (5), grouped into the conditional row law with old blocking. -/
theorem geometricRowMass_eq_slot_product {N : ℕ} (a : Rates) (β : ℝ)
    (x y : RawArray N) (n : ℕ) (hn : n + 1 < N) :
    geometricRowMass a β (x ⟨n + 1, hn⟩) (x ⟨n, by omega⟩)
      (y ⟨n, by omega⟩) (y ⟨n + 1, hn⟩) =
      ∏ i : Fin (n + 1 + 1), geometricSlotMass a β x y ⟨⟨n + 1, hn⟩, i⟩ := by
  apply Finset.prod_congr rfl
  intro i _
  rw [geometricSlotMass_eq_clipped, lowerRight_eq_rowCap, lowerLeftFloor_eq_rowFloor]

/-- Raw triangular point masses, used to state support before legality
of the new array has been proved. -/
def bernoulliArrayRawMass {N : ℕ} (a : Rates) (α : ℝ) (x y : RawArray N) : ℝ :=
  ∏ q : Slot N, bernoulliSlotMass a α x y q

def geometricArrayRawMass {N : ℕ} (a : Rates) (β : ℝ) (x y : RawArray N) : ℝ :=
  ∏ q : Slot N, geometricSlotMass a β x y q

theorem bernoulliArrayRawMass_support {N : ℕ} (a : Rates) (α : ℝ)
    (x : Array N) (y : RawArray N) (h : bernoulliArrayRawMass a α x.val y ≠ 0) :
    Legal y ∧ ∀ n, BernoulliRowMoves (x.val n) (y n) := by
  have hslot (q : Slot N) : bernoulliSlotMass a α x.val y q ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp h) q (Finset.mem_univ q)
  have hrow : ∀ n (hn : n < N), StrictMono (y ⟨n, hn⟩) ∧
      BernoulliRowMoves (x.val ⟨n, hn⟩) (y ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        change i.val < j.val at hij
        omega
      · intro i
        have hi : i = 0 := by
          apply Fin.ext
          change i.val = 0
          have hi : i.val < 1 := i.isLt
          omega
        subst i
        have hs := hslot ⟨⟨0, hn⟩, 0⟩
        rw [bernoulliSlotMass_bottom] at hs
        exact KilledDiscrete.bernoulliMass_support a α _ _ hs
    | succ n ih =>
      intro hn
      have hp := ih (Nat.lt_of_succ_lt hn)
      let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
      let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
      have hm : bernoulliRowMass a α old.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
        rw [bernoulliRowMass_eq_slot_product]
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
      have hs := bernoulliRowMass_support a α old ol lo (x.property.2 n hn) hp.2 _ hm
      exact ⟨hs.2.2, hs.1⟩
  refine ⟨⟨fun n => (hrow n.val n.isLt).1, ?_⟩, fun n => (hrow n.val n.isLt).2⟩
  intro n hn
  have hp := hrow n (Nat.lt_of_succ_lt hn)
  let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
  let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
  let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
  have hm : bernoulliRowMass a α old.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
    rw [bernoulliRowMass_eq_slot_product]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
  exact (bernoulliRowMass_support a α old ol lo (x.property.2 n hn) hp.2 _ hm).2.1

theorem geometricArrayRawMass_support {N : ℕ} (a : Rates) (β : ℝ)
    (x : Array N) (y : RawArray N) (h : geometricArrayRawMass a β x.val y ≠ 0) :
    Legal y ∧ (∀ n i, x.val n i ≤ y n i) ∧
      ∀ n (i j : Fin (n.val + 1)), i < j → y n i < x.val n j := by
  have hslot (q : Slot N) : geometricSlotMass a β x.val y q ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp h) q (Finset.mem_univ q)
  have hrow : ∀ n (hn : n < N), StrictMono (y ⟨n, hn⟩) ∧
      (∀ i, x.val ⟨n, hn⟩ i ≤ y ⟨n, hn⟩ i) ∧
      ∀ i j, i < j → y ⟨n, hn⟩ i < x.val ⟨n, hn⟩ j := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        change i.val < j.val at hij
        omega
      · intro i
        have hi : i = 0 := by
          apply Fin.ext
          change i.val = 0
          have hi : i.val < 1 := i.isLt
          omega
        subst i
        have hs := hslot ⟨⟨0, hn⟩, 0⟩
        rw [geometricSlotMass_bottom] at hs
        by_contra hlt
        exact hs (by simp [geometricMass, hlt])
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        change i.val < j.val at hij
        omega
    | succ n ih =>
      intro hn
      have hp := ih (Nat.lt_of_succ_lt hn)
      let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
      let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
      have hm : geometricRowMass a β old.val ol.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
        rw [geometricRowMass_eq_slot_product]
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
      have hs := geometricRowMass_support a β old ol lo (x.property.2 n hn) hp.2.1 hp.2.2 _ hm
      exact ⟨hs.2.1, hs.2.2.1, sameSizeInterlaces_allPairs old.property ⟨hs.2.2.1, hs.2.2.2⟩⟩
  refine ⟨⟨fun n => (hrow n.val n.isLt).1, ?_⟩, fun n => (hrow n.val n.isLt).2.1,
    fun n => (hrow n.val n.isLt).2.2⟩
  intro n hn
  have hp := hrow n (Nat.lt_of_succ_lt hn)
  let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
  let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
  let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
  have hm : geometricRowMass a β old.val ol.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
    rw [geometricRowMass_eq_slot_product]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
  exact (geometricRowMass_support a β old ol lo (x.property.2 n hn) hp.2.1 hp.2.2 _ hm).1

theorem DiscreteStep.arrayMass_nonneg {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x y : Array N) : 0 ≤ step.arrayMass a x y := by
  cases step with
  | bernoulli α =>
    apply Finset.prod_nonneg
    intro q _
    exact bernoulliClippedMass_nonneg a hstep _ _ _ _
  | geometric β =>
    apply Finset.prod_nonneg
    intro q _
    exact geometricClippedMass_nonneg a hstep.1 _ _ _

theorem DiscreteStep.arrayMass_noBackward {N : ℕ} (a : Rates) (step : DiscreteStep)
    (x y : Array N) (h : step.arrayMass a x y ≠ 0) :
    ∀ n i, x.val n i ≤ y.val n i := by
  cases step with
  | bernoulli α => exact fun n i => ((bernoulliArrayRawMass_support a α x y.val h).2 n i).1
  | geometric β => exact (geometricArrayRawMass_support a β x y.val h).2.1

end InhomogeneousModels
