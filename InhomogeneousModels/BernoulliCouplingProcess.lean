module

public import InhomogeneousModels.BernoulliCouplingResolution

/-! Proposition 5.10 for a finite Bernoulli schedule: the block determinant
is the transition mass of the finite independent-draw process, killed on a
lower collision and updated by the literal clipping rule. The proof is the
source backward induction using (70)--(73), rather than a replacement
factorization argument. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

/-- Legal two-level configurations, with the paper's literal interlacing. -/
abbrev State (n : ℕ) := { q : W n × W (n + 1) // Interlaces q.1.val q.2.val }

/-- After a lower free draw survives, the upper draw is clipped according to
(4). The legality theorem checks every support/collision case. -/
def advance {n : ℕ} (q : State n) (draw : Index n → Bool)
    (h : StrictMono (drawnLower q.val.1.val draw)) : State n := by
  let x : W n := ⟨_, h⟩
  let v := bernoulliRowUpdate q.val.2.val x.val (fun j => if draw (Sum.inl j) then 1 else 0)
  have hdraw (j : Fin (n + 1)) : (if draw (Sum.inl j) then 1 else 0) ≤ (1 : ℕ) := by
    split <;> omega
  have hv := bernoulliRowUpdate_legal q.val.2 q.val.1 x q.property (drawnLower_moves _ _) _ hdraw
  exact ⟨(x, ⟨v, hv.2.2⟩), hv.2.1⟩

/-- Finite independent Bernoulli choices at each time, killed on lower
collision, followed by the literal upper-row push/block update. -/
def killedProcessMass (a : Rates) {n : ℕ} : List ℝ → State n → State n → ℝ
  | [], q, r => (delta q.val.1 r.val.1 : ℝ) * delta q.val.2 r.val.2
  | α :: steps, q, r => ∑ draw : Index n → Bool,
      drawWeight a α q.val.1.val q.val.2.val draw *
        if h : StrictMono (drawnLower q.val.1.val draw) then
          killedProcessMass a steps (advance q draw h) r else 0

/-- Proposition 5.10, proved by backward induction in the number of steps.
All parameters may be real; admissible Bernoulli parameters give its
probabilistic interpretation. -/
theorem Q_eq_killedProcessMass (a : Rates) {n : ℕ} (steps : List ℝ) (q r : State n) :
    Q a steps q.val.1.val r.val.1.val q.val.2.val r.val.2.val =
      killedProcessMass a steps q r := by
  induction steps generalizing q with
  | nil => exact Q_nil a q.val.1 r.val.1 q.val.2 r.val.2 q.property r.property
  | cons α steps ih =>
    rw [Q_cons, killedProcessMass]
    apply Finset.sum_congr rfl
    intro draw _
    congr 1
    split_ifs with h
    · have hb := blockKernel_resolve (scalarKernel_prefixDual a steps) q.val.1 q.val.2
        q.property draw h r.val.1.val r.val.2.val
      exact hb.trans (ih (advance q draw h))
    · obtain ⟨i, j, hij, he⟩ := bernoulli_not_strict_collision q.val.1 _ (drawnLower_moves _ _) h
      exact Q_lower_collision a steps _ _ _ _ i j hij he

/-- Each factor in the independent draw weight is nonnegative under the
paper's Bernoulli parameter restriction. -/
theorem drawWeight_nonneg (a : Rates) {α : ℝ} (hα : BernoulliBound a α)
    {n : ℕ} (x : Row n) (y : Row (n + 1)) (draw : Index n → Bool) :
    0 ≤ drawWeight a α x y draw := by
  apply Finset.prod_nonneg
  intro c _
  split_ifs
  · exact mul_nonneg hα.1 (a.atSite_pos _).le
  · exact sub_nonneg.mpr (KilledDiscrete.bernoulli_rate_bound a hα _)

/-- The determinant is nonnegative because it is the actual killed
independent-draw mass, rather than by an unproved positivity assertion. -/
theorem Q_nonneg (a : Rates) {n : ℕ} (steps : List ℝ)
    (hsteps : ∀ α ∈ steps, BernoulliBound a α) (q r : State n) :
    0 ≤ Q a steps q.val.1.val r.val.1.val q.val.2.val r.val.2.val := by
  rw [Q_eq_killedProcessMass]
  induction steps generalizing q with
  | nil => simp only [killedProcessMass, delta]; positivity
  | cons α steps ih =>
    rw [killedProcessMass]
    apply Finset.sum_nonneg
    intro draw _
    apply mul_nonneg (drawWeight_nonneg a (hsteps α (by simp)) _ _ _)
    split_ifs with h
    · exact ih (fun β hβ => hsteps β (by simp [hβ])) _
    · exact le_rfl

end BernoulliCoupling
end InhomogeneousModels
