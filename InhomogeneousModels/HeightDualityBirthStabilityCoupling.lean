module

public import InhomogeneousModels.HeightDualityBirthStabilityMarked
public import DetStructures.MarkovFunctions.Lumping

/-! The marked finite proposal chain is an actual coupling: array and coupon
marginals are identified through literal stochastic matrix projections. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityBirthStability

theorem bound_le_proposalClock (b : ℕ → Rates) (N : ℕ) (R : ℝ)
    (hb : ∀ n, (b n).upper ≤ R) : LevelBirthArray.bound b N ≤ proposalClock N R := by
  apply le_trans (Finset.sum_le_sum (fun q _ => hb q.1.val))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,proposalClock]
    using (le_max_right (1:ℝ) ((N*N:ℕ)*R))

theorem flagsStep_countingProbability {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ n, (b n).upper ≤ R) (label : Square N → Option (Fin m)) (f : Flags m) :
    DetStructures.CountingProbability (flagsStep R label f) := by
  have h := DetStructures.countingPushforward_countingProbability Prod.snd
    (markedStep_countingProbability b R hR hb label ((fun _ _ => 0),f))
  have he : DetStructures.countingPushforward Prod.snd (markedStep b R label ((fun _ _ => 0),f)) =
      flagsStep R label f := funext (markedStep_flags_projection b R label _)
  rw [he] at h
  exact h

def markedBirth {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (label : Square N → Option (Fin m)) (t : ℝ) :
    MarkedState N m → MarkedState N m → ℝ :=
  DetStructures.poissonEvolution (proposalClock N R) (markedStep b R label) t

theorem markedBirth_countingProbability {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ n, (b n).upper ≤ R) (label : Square N → Option (Fin m)) (t : ℝ) (ht : 0 ≤ t)
    (z : MarkedState N m) : DetStructures.CountingProbability (markedBirth b R label t z) :=
  DetStructures.poissonEvolution_countingProbability (markedStep_countingProbability b R hR hb label)
    _ _ (mul_nonneg (proposalClock_pos N R).le ht) z

theorem markedBirth_array_projection {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ n, (b n).upper ≤ R) (label : Square N → Option (Fin m)) (t : ℝ) (ht : 0 ≤ t)
    (z : MarkedState N m) (y : DetStructures.State N) :
    DetStructures.countingPushforward Prod.fst (markedBirth b R label t z) y =
      LevelBirthArray.squareBirth b N t z.1 y := by
  have h := DetStructures.poissonEvolution_lumping (markedStep_countingProbability b R hR hb label)
    (LevelBirthArray.squareStep_countingProbability b N _ (proposalClock_pos N R) (bound_le_proposalClock b N R hb))
    Prod.fst (markedStep_array_projection b R label) _ t (mul_nonneg (proposalClock_pos N R).le ht) z y
  change _ = DetStructures.poissonEvolution (proposalClock N R) (LevelBirthArray.squareStep b N (proposalClock N R)) t z.1 y at h
  unfold markedBirth
  rw [h]
  exact LevelBirthArray.squareStep_clock_independent b N _ _ (proposalClock_pos N R).ne'
    (LevelBirthArray.clock_pos b N).ne' t z.1 y

theorem markedBirth_flags_projection {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ n, (b n).upper ≤ R) (label : Square N → Option (Fin m)) (t : ℝ) (ht : 0 ≤ t)
    (z : MarkedState N m) (g : Flags m) :
    DetStructures.countingPushforward Prod.snd (markedBirth b R label t z) g =
      DetStructures.poissonEvolution (proposalClock N R) (flagsStep R label) t z.2 g :=
  DetStructures.poissonEvolution_lumping (markedStep_countingProbability b R hR hb label)
    (flagsStep_countingProbability b R hR hb label) Prod.snd (markedStep_flags_projection b R label)
    _ t (mul_nonneg (proposalClock_pos N R).le ht) z g

theorem mark_zero_iff {N m : ℕ} (label : Square N → Option (Fin m)) (f : Flags m) (q : Square N) (j : Fin m) :
    mark label f q j = 0 ↔ f j = 0 ∧ label q ≠ some j := by
  cases hq : label q with
  | none => simp [mark,hq]
  | some k =>
    by_cases hj : j = k
    · subst j; simp [mark,hq]
    · simp [mark,hq,Function.update_of_ne hj,Ne.symm hj]

/-- Potential diagonal influence is structural; it does not depend on rates
or particle positions. Every actual pushed particle satisfies this relation. -/
def Influences {N : ℕ} (q s : Square N) : Prop :=
  q.2 ≤ q.1 ∧ q.1.val ≤ s.1.val ∧ s.2.val = q.2.val+(s.1.val-q.1.val)

theorem jump_eq_of_not_influences {N : ℕ} (x : DetStructures.State N) (q s : Square N)
    (hn : ¬Influences q s) : DetStructures.jump x q.1 q.2 s.1 s.2 = x s.1 s.2 := by
  unfold DetStructures.jump
  split_ifs with hq
  · have hp : ¬DetStructures.Pushes x q.1 q.2 s.1 s.2 := by
      rintro ⟨h₁,h₂,_⟩
      exact hn ⟨hq.1,h₁,h₂⟩
    simp only [hp,ite_false]
  · rfl

def UnhitUnchanged {N m : ℕ} (target : Fin m → Square N) (v : Fin m → ℕ) (z : MarkedState N m) : Prop :=
  ∀ j, z.2 j = 0 → z.1 (target j).1 (target j).2 = v j

/-- Unhit diagonal groups retain their exact initial target coordinate. -/
theorem proposalOutcome_unhitUnchanged {N m : ℕ} (label : Square N → Option (Fin m))
    (target : Fin m → Square N) (v : Fin m → ℕ)
    (hcover : ∀ q j, Influences q (target j) → label q = some j)
    (z : MarkedState N m) (hz : UnhitUnchanged target v z) (p : Proposal N) :
    UnhitUnchanged target v (proposalOutcome label z p) := by
  cases p with
  | none => exact hz
  | some p =>
    obtain ⟨q,a⟩ := p
    cases a with
    | false =>
      intro j hj
      exact hz j ((mark_zero_iff label z.2 q j).1 hj).1
    | true =>
      intro j hj
      obtain ⟨hzero,hne⟩ := (mark_zero_iff label z.2 q j).1 hj
      have hn : ¬Influences q (target j) := fun h => hne (hcover q j h)
      change DetStructures.jump z.1 q.1 q.2 (target j).1 (target j).2 = v j
      rw [jump_eq_of_not_influences z.1 q (target j) hn]
      exact hz j hzero

/-- The actual marked semigroup is supported on the preceding invariant. -/
theorem markedBirth_unhitUnchanged_support {N m : ℕ} (b : ℕ → Rates) (R : ℝ)
    (label : Square N → Option (Fin m)) (target : Fin m → Square N) (v : Fin m → ℕ)
    (hcover : ∀ q j, Influences q (target j) → label q = some j)
    (z w : MarkedState N m) (hz : UnhitUnchanged target v z) (hw : ¬UnhitUnchanged target v w)
    (t : ℝ) : markedBirth b R label t z w = 0 := by
  apply DetStructures.poissonEvolution_invariant_support (A := UnhitUnchanged target v) ?_ _ _ _ _ hz hw
  intro a b ha hb
  unfold markedStep
  apply Finset.sum_eq_zero
  intro p _
  have hp : proposalOutcome label a p ≠ b := by
    rintro rfl
    exact hb (proposalOutcome_unhitUnchanged label target v hcover a ha p)
  simp [DetStructures.delta,hp]

end InhomogeneousModels.HeightDualityBirthStability
