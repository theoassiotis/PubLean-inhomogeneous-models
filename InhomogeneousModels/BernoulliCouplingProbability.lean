module

public import InhomogeneousModels.BernoulliCouplingContour
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The probability interpretation of Proposition 5.10. Independent Bernoulli
choices have exactly the product weights in (70); collision killing maps to
an absorbing cemetery, and surviving choices use the literal clipped update.
The point probability is the Q determinant already proved by backward induction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

/-- The independent choices in (70) have total weight one. -/
theorem sum_drawWeight (a : Rates) (α : ℝ) {n : ℕ} (x : Row n) (y : Row (n + 1)) :
    (∑ draw : Index n → Bool, drawWeight a α x y draw) = 1 := by
  have h := Fintype.prod_sum (fun (c : Index n) (b : Bool) =>
    if b then α * a.atSite (sourceValue x y c) else 1 - α * a.atSite (sourceValue x y c))
  have hs (c : Index n) :
      (∑ b : Bool, if b then α * a.atSite (sourceValue x y c)
        else 1 - α * a.atSite (sourceValue x y c)) = 1 := by simp
  simp only [hs, Finset.prod_const_one] at h
  exact h.symm

/-- The finite product law of all independent Bernoulli choices. -/
def drawPMF (a : Rates) (α : ℝ) (hα : BernoulliBound a α) {n : ℕ}
    (q : State n) : PMF (Index n → Bool) :=
  PMF.ofFintype (fun draw => ENNReal.ofReal (drawWeight a α q.val.1.val q.val.2.val draw)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun draw _ => drawWeight_nonneg a hα _ _ draw), sum_drawWeight]
    simp)

/-- A genuine finite-horizon PMF, with an absorbing lower-collision cemetery.
Its recursion is the probabilistic G recursion used in the source proof. -/
def evolutionPMF (a : Rates) {n : ℕ} :
    (steps : List ℝ) → (∀ α ∈ steps, BernoulliBound a α) → Option (State n) → PMF (Option (State n))
  | [], _, q => PMF.pure q
  | α :: steps, hs, none => PMF.pure none
  | α :: steps, hs, some q => (drawPMF a α (hs α (by simp)) q).bind (fun draw =>
      if h : StrictMono (drawnLower q.val.1.val draw) then
        evolutionPMF a steps (fun β hβ => hs β (by simp [hβ])) (some (advance q draw h))
      else PMF.pure none)

/-- The finite real recursion equals the actual surviving point probability. -/
theorem evolutionPMF_some (a : Rates) {n : ℕ} (steps : List ℝ)
    (hs : ∀ α ∈ steps, BernoulliBound a α) (q r : State n) :
    evolutionPMF a steps hs (some q) (some r) = ENNReal.ofReal (killedProcessMass a steps q r) := by
  induction steps generalizing q with
  | nil =>
    simp only [evolutionPMF, killedProcessMass, PMF.pure_apply]
    by_cases he : q = r
    · subst r; simp [delta]
    · have hp : q.val.1 ≠ r.val.1 ∨ q.val.2 ≠ r.val.2 := by
        by_contra hn
        push Not at hn
        exact he (Subtype.ext (Prod.ext hn.1 hn.2))
      rcases hp with hx | hy
      · simp [delta, Ne.symm he, hx]
      · simp [delta, Ne.symm he, hy]
  | cons α steps ih =>
    rw [evolutionPMF, PMF.bind_apply, tsum_fintype, killedProcessMass]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro draw _
      simp only [drawPMF, PMF.ofFintype_apply]
      split_ifs with h
      · rw [ih, ENNReal.ofReal_mul (drawWeight_nonneg a (hs α (by simp)) _ _ _)]
      · simp
    · intro draw _
      apply mul_nonneg (drawWeight_nonneg a (hs α (by simp)) _ _ _)
      split_ifs with h
      · rw [← Q_eq_killedProcessMass]
        exact Q_nonneg a steps (fun β hβ => hs β (by simp [hβ])) _ _
      · exact le_rfl

/-- Proposition 5.10 as an equality with a genuine killed-process point
probability. The determinant was identified by (70)--(73), not assumed. -/
theorem Q_eq_evolutionPMF (a : Rates) {n : ℕ} (steps : List ℝ)
    (hs : ∀ α ∈ steps, BernoulliBound a α) (q r : State n) :
    ENNReal.ofReal (Q a steps q.val.1.val r.val.1.val q.val.2.val r.val.2.val) =
      evolutionPMF a steps hs (some q) (some r) := by
  rw [evolutionPMF_some, Q_eq_killedProcessMass]

/-- The absorbing cemetery records a lower collision at an earlier time. -/
theorem evolutionPMF_none (a : Rates) {n : ℕ} (steps : List ℝ)
    (hs : ∀ α ∈ steps, BernoulliBound a α) :
    evolutionPMF a steps hs (none : Option (State n)) = PMF.pure none := by
  cases steps <;> rfl

/-- The real-valued form of the source transition-probability formula. -/
theorem Q_eq_evolutionPMF_toReal (a : Rates) {n : ℕ} (steps : List ℝ)
    (hs : ∀ α ∈ steps, BernoulliBound a α) (q r : State n) :
    Q a steps q.val.1.val r.val.1.val q.val.2.val r.val.2.val =
      (evolutionPMF a steps hs (some q) (some r)).toReal := by
  rw [← Q_eq_evolutionPMF, ENNReal.toReal_ofReal (Q_nonneg a steps hs q r)]

/-- An actual killed point probability is at most one. -/
theorem Q_le_one (a : Rates) {n : ℕ} (steps : List ℝ)
    (hs : ∀ α ∈ steps, BernoulliBound a α) (q r : State n) :
    Q a steps q.val.1.val r.val.1.val q.val.2.val r.val.2.val ≤ 1 := by
  apply ENNReal.ofReal_le_one.mp
  rw [Q_eq_evolutionPMF a steps hs q r]
  exact PMF.coe_le_one _ _

/-- The singleton point probability is exactly the literal lower-killed /
upper-clipped Bernoulli coupling used in the array definitions. -/
theorem evolutionPMF_singleton (a : Rates) (α : ℝ) (hα : BernoulliBound a α)
    {n : ℕ} (q r : State n) :
    evolutionPMF a [α] (fun β hβ => by simpa only [List.mem_singleton.mp hβ] using hα)
      (some q) (some r) = ENNReal.ofReal
        (KilledDiscrete.killedMass a (.bernoulli α) q.val.1.val r.val.1.val *
          bernoulliRowMass a α q.val.2.val r.val.1.val r.val.2.val) := by
  rw [← Q_eq_evolutionPMF, Q_singleton_eq_killed_coupling a α _ _ _ _ q.property r.property]

/-- Source Proposition 5.10 with its exact contour entries and actual
independent Bernoulli probability, for every finite admissible schedule. -/
theorem proposition510_bernoulli {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {n : ℕ} (steps : List ℝ)
    (hs : ∀ α ∈ steps, BernoulliBound a α) (q r : State n) :
    blockKernel a (contourScalarKernel a C steps) q.val.1.val r.val.1.val
      q.val.2.val r.val.2.val = (evolutionPMF a steps hs (some q) (some r)).toReal := by
  rw [contourScalarKernel_eq hR hC]
  exact Q_eq_evolutionPMF_toReal a steps hs q r

end BernoulliCoupling
end InhomogeneousModels
