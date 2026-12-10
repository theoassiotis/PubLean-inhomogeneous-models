module

public import DetStructures.Projection
public import DetStructures.Uniformization.BoundsIndependence
public import DetStructures.Uniformization.Lumping

/-! Projecting the literal finite dynamics to all lower levels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem countingPushforward_discreteStep {β : Type*} (E : Environment) (N : ℕ)
    (π : State N → β) (a : State N) (b : β) :
    countingPushforward π (discreteStep E N a) b =
      (1 - (∑ c, clockRate E a c) / clockBound E N) * delta (π a) b +
      ∑ c : Fin N × Fin N,
        clockRate E a c / clockBound E N * delta (π (jump a c.1 c.2)) b := by
  have hd (s : State N) (v : ℝ) :
      HasSum (fun a' => (v * delta s a') * delta (π a') b) (v * delta (π s) b) := by
    convert hasSum_single s (fun a' ha' => ?_) using 1
    · simp [delta]
    · simp [delta, Ne.symm ha']
  have hs := (hd a (1 - (∑ c, clockRate E a c) / clockBound E N)).add
    (hasSum_sum (s := (Finset.univ : Finset (Fin N × Fin N)))
      (fun c _ => hd (jump a c.1 c.2) (clockRate E a c / clockBound E N)))
  rw [countingPushforward_eq_delta]
  convert hs.tsum_eq using 1
  congr 1
  funext a'
  simp only [discreteStep, add_mul, Finset.sum_mul]

theorem countingPushforward_discreteStep_generator {β : Type*} (E : Environment)
    (N : ℕ) (π : State N → β) (a : State N) (b : β) :
    countingPushforward π (discreteStep E N a) b = delta (π a) b +
      (∑ c : Fin N × Fin N, clockRate E a c *
        (delta (π (jump a c.1 c.2)) b - delta (π a) b)) / clockBound E N := by
  rw [countingPushforward_discreteStep]
  have hsum : (∑ c : Fin N × Fin N,
      clockRate E a c / clockBound E N * delta (π (jump a c.1 c.2)) b) =
      (∑ c : Fin N × Fin N, clockRate E a c * delta (π (jump a c.1 c.2)) b) /
        clockBound E N := by
    simp_rw [div_mul_eq_mul_div]
    exact (Finset.sum_div _ _ _).symm
  rw [hsum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

def projectionEnvironment (E : Environment) (M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) :
    Environment where
  rate := E.rate
  lower := E.lower
  upper := ((N * N : ℕ) : ℝ) / ((M * M : ℕ) : ℝ) * E.upper
  lower_pos := E.lower_pos
  lower_le := E.lower_le
  le_upper := by
    intro x
    have hden : (0 : ℝ) < ((M * M : ℕ) : ℝ) := by positivity
    have hsq : ((M * M : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hMN hMN
    exact (E.le_upper x).trans
      (le_mul_of_one_le_left (upper_pos E).le ((one_le_div hden).2 hsq))

theorem clockBound_projectionEnvironment (E : Environment) (M N : ℕ)
    (hM : 0 < M) (hMN : M ≤ N) :
    clockBound (projectionEnvironment E M N hM hMN) M = clockBound E N := by
  have hden : (((M * M : ℕ) : ℝ)) ≠ 0 := by positivity
  simp only [clockBound, projectionEnvironment]
  field_simp

theorem projection_generator {M N : ℕ} (hMN : M ≤ N) (E F : Environment)
    (hrate : E.rate = F.rate) (a : State N) (b : State M) :
    (∑ c : Fin N × Fin N, clockRate E a c *
      (delta (project M (jump a c.1 c.2)) b - delta (project M a) b)) =
    ∑ c : Fin M × Fin M, clockRate F (project M a) c *
      (delta (jump (project M a) c.1 c.2) b - delta (project M a) b) := by
  let e : Fin M × Fin M → Fin N × Fin N := fun c =>
    (Fin.castLE hMN c.1, Fin.castLE hMN c.2)
  have he : Function.Injective e := by
    intro c d h
    exact Prod.ext (Fin.ext (congrArg (fun z : Fin N × Fin N => z.1.val) h))
      (Fin.ext (congrArg (fun z : Fin N × Fin N => z.2.val) h))
  symm
  apply Fintype.sum_of_injective e he
  · intro c hc
    by_cases hn : M ≤ c.1.val
    · rw [project_jump_of_le hMN a c.1 c.2 hn, sub_self, mul_zero]
    · have hi : M ≤ c.2.val := by
        by_contra hi
        apply hc
        exact ⟨(⟨c.1.val, by omega⟩, ⟨c.2.val, by omega⟩), rfl⟩
      have hni : ¬ c.2 ≤ c.1 := by simp only [Fin.le_def]; omega
      simp [clockRate, hni]
  · intro c
    have hnN : c.1.val < N := lt_of_lt_of_le c.1.isLt hMN
    have hiN : c.2.val < N := lt_of_lt_of_le c.2.isLt hMN
    have hj := project_jump_of_lt hMN a (e c).1 (e c).2 c.1.isLt c.2.isLt
    rw [hj]
    congr 1
    simp only [clockRate, e, Fin.le_def, project, entry, hnN, hiN, ↓reduceDIte, hrate]
    rfl

theorem discreteStep_projection {M N : ℕ} (hMN : M ≤ N) (E F : Environment)
    (hrate : E.rate = F.rate) (hclock : clockBound E N = clockBound F M)
    (a : State N) (b : State M) :
    countingPushforward (project M) (discreteStep E N a) b =
      discreteStep F M (project M a) b := by
  rw [countingPushforward_discreteStep_generator, projection_generator hMN E F hrate, hclock]
  have h := pushBlock_generator_eq F M (project M a) b
  have hc : clockBound F M ≠ 0 := (clockBound_pos F M).ne'
  have h' : discreteStep F M (project M a) b - delta (project M a) b =
      (∑ c : Fin M × Fin M, clockRate F (project M a) c *
        (delta (jump (project M a) c.1 c.2) b - delta (project M a) b)) /
          clockBound F M := (eq_div_iff hc).2 (by nlinarith [h])
  linarith

theorem pushBlock_projection_pos {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (E : Environment) (t : ℝ) (ht : 0 ≤ t) (a : State N) (b : State M) :
    countingPushforward (project M) (pushBlock E N t a) b =
      pushBlock E M t (project M a) b := by
  let F := projectionEnvironment E M N hM hMN
  have hr : E.rate = F.rate := rfl
  have hc : clockBound E N = clockBound F M :=
    (clockBound_projectionEnvironment E M N hM hMN).symm
  have h := poissonEvolution_lumping (discreteStep_countingProbability E N)
    (discreteStep_countingProbability F M) (project M)
    (discreteStep_projection hMN E F hr hc) (clockBound E N) t
    (mul_nonneg (clockBound_pos E N).le ht) a b
  change countingPushforward (project M) (pushBlock E N t a) b =
    poissonEvolution (clockBound E N) (discreteStep F M) t (project M a) b at h
  rw [hc] at h
  change countingPushforward (project M) (pushBlock E N t a) b =
    pushBlock F M t (project M a) b at h
  rw [← pushBlock_bounds_independent E F hr M] at h
  exact h

theorem pushBlock_projection {M N : ℕ} (hMN : M ≤ N)
    (E : Environment) (t : ℝ) (ht : 0 ≤ t) (a : State N) (b : State M) :
    countingPushforward (project M) (pushBlock E N t a) b =
      pushBlock E M t (project M a) b := by
  by_cases hM : 0 < M
  · exact pushBlock_projection_pos hM hMN E t ht a b
  · have hM0 : M = 0 := by omega
    subst M
    have hproj (a' : State N) : project 0 a' = b := Subsingleton.elim _ _
    simp only [countingPushforward, hproj, ite_true]
    rw [(pushBlock_countingProbability E N t ht a).2.2]
    have hs := (pushBlock_countingProbability E 0 t ht (project 0 a)).2.2
    rw [tsum_eq_single b (fun c hc => False.elim (hc (Subsingleton.elim c b)))] at hs
    simpa only [hproj a] using hs.symm

theorem projectionConsistency : ProjectionConsistencyTarget := by
  intro E M N hMN a _ t ht b
  rw [← pushBlock_projection hMN E t ht a b]
  unfold countingPushforward
  apply tsum_congr
  intro a'
  split_ifs <;> rfl

end DetStructures
