module

public import KM.Graphical.BlockRawHistory
public import KM.Graphical.BlockRawQuiet

/-! Finite-grid stopping domination. A uniform positive chance of surviving
from each possible first-hit state turns bounds on living paths into bounds
on paths which may be killed later. All probabilities are taken under the
actual finite-history PMFs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawDomination
open BlockRawKernel BlockRawHistory

variable {α β : Type*}

def expect (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

def probability (p : PMF α) (E : α → Prop) : ℝ≥0∞ := expect p fun a => if E a then 1 else 0

theorem expect_map (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    expect (p.map g) f = expect p (f ∘ g) := by
  simp only [expect, PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  simp only [ite_mul, zero_mul]
  rw [tsum_ite_eq]
  rfl

theorem expect_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    expect (p.bind q) f = expect p (fun a => expect (q a) f) := by
  simp only [expect, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  exact mul_assoc _ _ _

@[simp] theorem expect_const_one (p : PMF α) : expect p (fun _ => 1) = 1 := by
  simp [expect]

@[simp] theorem expect_const_zero (p : PMF α) : expect p (fun _ => 0) = 0 := by
  simp [expect]

theorem historyPMF_map_last (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (hzero : ∀ x, P 0 x = PMF.pure x) (x : α) (ts : List ℝ≥0) :
    (historyPMF P x ts).map (fun ys => ys.getLastD x) = P ts.sum x := by
  induction ts generalizing x with
  | nil => simp [historyPMF, hzero, PMF.pure_map]
  | cons t ts ih =>
    simp only [historyPMF, PMF.map_bind]
    have he (y : α) : (fun ys : List α => ys.getLastD x) ∘ List.cons y =
        (fun ys => ys.getLastD y) := by
      funext ys
      cases ys <;> rfl
    simp only [PMF.map_comp, he, ih]
    exact hcomp t ts.sum x

@[simp] theorem expect_pure (x : α) (f : α → ℝ≥0∞) : expect (PMF.pure x) f = f x := by
  simp only [expect, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]

@[simp] theorem probability_pure (x : α) (E : α → Prop) :
    probability (PMF.pure x) E = if E x then 1 else 0 := expect_pure x _

/-- The successive current states use reverse history for the stopping test. -/
def hitsOn (hit : List α → α → Prop) : List α → α → List α → Prop
  | hist, x, [] => hit hist x
  | hist, x, y :: ys => hit hist x ∨ hitsOn hit (x :: hist) y ys

def surviving (live : α → Prop) (x : α) (ys : List α) : Prop := live (ys.getLastD x)

theorem hit_probability_cons (P : ℝ≥0 → α → PMF α) (hit : List α → α → Prop)
    (hist : List α) (x : α) (hx : ¬hit hist x) (t : ℝ≥0) (ts : List ℝ≥0) :
    probability (historyPMF P x (t::ts)) (hitsOn hit hist x) =
      ∑' y, P t x y * probability (historyPMF P y ts) (hitsOn hit (x::hist) y) := by
  unfold probability
  rw [historyPMF, expect_bind]
  apply tsum_congr
  intro y
  dsimp only
  rw [expect_map]
  congr 1
  apply congrArg (expect (historyPMF P y ts))
  funext ys
  simp [Function.comp_def, hitsOn, hx]

theorem hit_surviving_probability_cons (P : ℝ≥0 → α → PMF α)
    (hit : List α → α → Prop) (live : α → Prop)
    (hist : List α) (x : α) (hx : ¬hit hist x) (t : ℝ≥0) (ts : List ℝ≥0) :
    probability (historyPMF P x (t::ts)) (fun ys => hitsOn hit hist x ys ∧ surviving live x ys) =
      ∑' y, P t x y * probability (historyPMF P y ts)
        (fun ys => hitsOn hit (x::hist) y ys ∧ surviving live y ys) := by
  unfold probability
  rw [historyPMF, expect_bind]
  apply tsum_congr
  intro y
  dsimp only
  rw [expect_map]
  congr 1
  apply congrArg (expect (historyPMF P y ts))
  funext ys
  have he : (y::ys).getLastD x = ys.getLastD y := by cases ys <;> rfl
  simp only [Function.comp_apply, hitsOn, hx, false_or, surviving, he]
  split_ifs <;> rfl

/-- A uniform positive future-survival lower bound at stopping states
controls the probability of hitting, including trajectories killed later. -/
theorem hit_survival_domination (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (hzero : ∀ x, P 0 x = PMF.pure x) (hit : List α → α → Prop) (live : α → Prop)
    (δ : ℝ≥0∞) (T : ℝ≥0)
    (hδ : ∀ hist x, hit hist x → ∀ t : ℝ≥0, t ≤ T → δ ≤ probability (P t x) live)
    (hist : List α) (x : α) (ts : List ℝ≥0) (hT : ts.sum ≤ T) :
    δ * probability (historyPMF P x ts) (hitsOn hit hist x) ≤
      probability (historyPMF P x ts) (fun ys => hitsOn hit hist x ys ∧ surviving live x ys) := by
  induction ts generalizing hist x with
  | nil =>
    by_cases hx : hit hist x
    · simpa only [historyPMF_nil, probability_pure, hitsOn, hx, ite_true, mul_one,
        surviving, List.getLastD_nil, true_and, hzero] using hδ hist x hx 0 hT
    · simp only [historyPMF_nil, probability_pure, hitsOn, hx, ite_false, false_and,
        mul_zero, le_refl]
  | cons t ts ih =>
    by_cases hx : hit hist x
    · have hhit : ∀ ys : List α, hitsOn hit hist x ys := by
        intro ys
        cases ys <;> simp [hitsOn, hx]
      have he : probability (historyPMF P x (t::ts))
          (fun ys => hitsOn hit hist x ys ∧ surviving live x ys) =
          probability (P (t::ts).sum x) live := by
        unfold probability
        simp only [hhit, true_and]
        have hm := expect_map (historyPMF P x (t::ts)) (fun ys => ys.getLastD x)
          (fun y => if live y then 1 else 0)
        rw [historyPMF_map_last P hcomp hzero] at hm
        exact hm.symm
      rw [he]
      have hprob : probability (historyPMF P x (t::ts)) (hitsOn hit hist x) = 1 := by
        simp only [probability, hhit, ite_true, expect_const_one]
      rw [hprob, mul_one]
      exact hδ hist x hx _ hT
    · rw [hit_probability_cons P hit hist x hx t ts,
        hit_surviving_probability_cons P hit live hist x hx t ts, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro y
      rw [mul_left_comm δ]
      gcongr
      exact ih (x::hist) y ((le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ t from zero_le)).trans hT)

theorem probability_eq_toMeasure [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (E : α → Prop) :
    probability p E = p.toMeasure {a | E a} := by
  rw [PMF.toMeasure_apply _ ((Set.to_countable _).measurableSet)]
  apply tsum_congr
  intro a
  by_cases h : E a <;> simp [probability, expect, Set.indicator_apply, h]

theorem probability_live (p : PMF (Option α)) :
    probability p (fun z => z ≠ none) = ∑' a, p (some a) := by
  unfold probability expect
  rw [tsum_option]
  simp

/-- A finite set of killed-dual lower states gives one domination constant
for every Up grid and every stopping predicate whose hit states lie there. -/
theorem up_hit_survival_domination (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0)
    (hit : List (Option (BlockKernels.UpState R n)) → Option (BlockKernels.UpState R n) → Prop)
    (hB : ∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ hist x ts, (List.sum ts ≤ T) →
      δ * probability (BlockRawHistory.upHistory R hA x ts) (hitsOn hit hist x) ≤
        probability (BlockRawHistory.upHistory R hA x ts)
          (fun ys => hitsOn hit hist x ys ∧ surviving (fun z => z ≠ none) x ys) := by
  obtain ⟨δ, hδpos, hδ⟩ := lowerRow_uniform_survival R hA true B T
  refine ⟨δ, hδpos, ?_⟩
  intro hist x ts hT
  apply hit_survival_domination (upRow R hA) (upRow_bind R hA) (upRow_zero R hA)
    hit (fun z => z ≠ none) δ T _ hist x ts hT
  intro hist z hz t ht
  obtain ⟨a, rfl, ha⟩ := hB hist z hz
  rw [probability_live]
  simpa only [upRow_live, completeRow_some_some, lowerRow] using
    (upRow_survival R hA t a).symm ▸ hδ a.y ha t ht

/-- The analogous bound uses the original lower row in the Same direction. -/
theorem same_hit_survival_domination (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (B : Finset (Chamber R.lattice n)) (T : ℝ≥0)
    (hit : List (Option (BlockKernels.SameState R n)) → Option (BlockKernels.SameState R n) → Prop)
    (hB : ∀ hist z, hit hist z → ∃ a, z = some a ∧ a.y ∈ B) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ hist x ts, (List.sum ts ≤ T) →
      δ * probability (BlockRawHistory.sameHistory R hA x ts) (hitsOn hit hist x) ≤
        probability (BlockRawHistory.sameHistory R hA x ts)
          (fun ys => hitsOn hit hist x ys ∧ surviving (fun z => z ≠ none) x ys) := by
  obtain ⟨δ, hδpos, hδ⟩ := lowerRow_uniform_survival R hA false B T
  refine ⟨δ, hδpos, ?_⟩
  intro hist x ts hT
  apply hit_survival_domination (sameRow R hA) (sameRow_bind R hA) (sameRow_zero R hA)
    hit (fun z => z ≠ none) δ T _ hist x ts hT
  intro hist z hz t ht
  obtain ⟨a, rfl, ha⟩ := hB hist z hz
  rw [probability_live]
  simpa only [sameRow_live, completeRow_some_some, lowerRow] using
    (sameRow_survival R hA t a).symm ▸ hδ a.y ha t ht

end KM.Graphical.BlockRawDomination
