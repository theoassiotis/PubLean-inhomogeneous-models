module

public import InhomogeneousModels.LevelBirthArray
public import DetStructures.Uniformization.Lumping

/-! Actual finite-depth birth dynamics with explicit independent dominating
proposal marks. The array coordinate retains exactly the source generator. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityBirthStability

abbrev Square (N : ℕ) := Fin N × Fin N
abbrev Flags (m : ℕ) := Fin m → Fin 2
abbrev MarkedState (N m : ℕ) := DetStructures.State N × Flags m
abbrev Proposal (N : ℕ) := Option (Square N × Bool)

def proposalClock (N : ℕ) (R : ℝ) : ℝ := max 1 ((N*N : ℕ)*R)

theorem proposalClock_pos (N : ℕ) (R : ℝ) : 0 < proposalClock N R :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

def mark {N m : ℕ} (label : Square N → Option (Fin m)) (f : Flags m) (q : Square N) : Flags m :=
  match label q with
  | none => f
  | some j => Function.update f j 1

def proposalWeight {N : ℕ} (b : ℕ → Rates) (R : ℝ) (x : DetStructures.State N) : Proposal N → ℝ
  | none => 1-((N*N : ℕ)*R)/proposalClock N R
  | some (q,true) => LevelBirthArray.clockRate b x q / proposalClock N R
  | some (q,false) => (R-LevelBirthArray.clockRate b x q) / proposalClock N R

def proposalOutcome {N m : ℕ} (label : Square N → Option (Fin m))
    (z : MarkedState N m) : Proposal N → MarkedState N m
  | none => z
  | some (q,true) => (DetStructures.jump z.1 q.1 q.2, mark label z.2 q)
  | some (q,false) => (z.1, mark label z.2 q)

def markedStep {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (label : Square N → Option (Fin m))
    (z w : MarkedState N m) : ℝ :=
  ∑ p : Proposal N, proposalWeight b R z.1 p * DetStructures.delta (proposalOutcome label z p) w

/-- A finite mixture of literal atoms commutes with every deterministic projection. -/
theorem countingPushforward_atoms {I A B : Type*} [Fintype I]
    (π : A → B) (w : I → ℝ) (out : I → A) (v : B) :
    DetStructures.countingPushforward π (fun z => ∑ i, w i * DetStructures.delta (out i) z) v =
      ∑ i, w i * DetStructures.delta (π (out i)) v := by
  have ha (i : I) : HasSum (fun z => (w i * DetStructures.delta (out i) z) *
      DetStructures.delta (π z) v) (w i * DetStructures.delta (π (out i)) v) := by
    convert (hasSum_single (out i) (fun z hz => ?_)) using 1
    · simp [DetStructures.delta]
    · simp [DetStructures.delta, Ne.symm hz]
  have hs := hasSum_sum (s := Finset.univ) (fun i _ => ha i)
  rw [DetStructures.countingPushforward_eq_delta]
  convert hs.tsum_eq using 1
  congr 1
  funext z
  exact Finset.sum_mul _ _ _

theorem proposalWeight_sum {N : ℕ} (b : ℕ → Rates) (R : ℝ) (x : DetStructures.State N) :
    (∑ p : Proposal N, proposalWeight b R x p) = 1 := by
  rw [Fintype.sum_option]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, proposalWeight]
  have he (q : Square N) : LevelBirthArray.clockRate b x q/proposalClock N R +
      (R-LevelBirthArray.clockRate b x q)/proposalClock N R = R/proposalClock N R := by ring
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  ring

theorem proposalWeight_nonneg {N : ℕ} (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ n, (b n).upper ≤ R) (x : DetStructures.State N) (p : Proposal N) :
    0 ≤ proposalWeight b R x p := by
  have hc := (proposalClock_pos N R).le
  cases p with
  | none =>
    dsimp only [proposalWeight]
    exact sub_nonneg.mpr ((div_le_one (proposalClock_pos N R)).2 (le_max_right _ _))
  | some p =>
    obtain ⟨q,a⟩ := p
    cases a with
    | false => exact div_nonneg (sub_nonneg.mpr
        ((LevelBirthArray.clockRate_le_upper b x q).trans (hb q.1.val))) hc
    | true => exact div_nonneg (LevelBirthArray.clockRate_nonneg b x q) hc

theorem markedStep_countingProbability {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ n, (b n).upper ≤ R) (label : Square N → Option (Fin m)) (z : MarkedState N m) :
    DetStructures.CountingProbability (markedStep b R label z) := by
  have ha (p : Proposal N) := ((DetStructures.delta_countingProbability (proposalOutcome label z p)).2.1.hasSum_iff.mpr
    (DetStructures.delta_countingProbability (proposalOutcome label z p)).2.2).mul_left (proposalWeight b R z.1 p)
  have hs := hasSum_sum (s := Finset.univ) (fun p _ => ha p)
  simp only [mul_one,proposalWeight_sum] at hs
  refine ⟨fun w => Finset.sum_nonneg (fun p _ => mul_nonneg
    (proposalWeight_nonneg b R hR hb z.1 p) (DetStructures.delta_nonneg _ _)), hs.summable, hs.tsum_eq⟩

/-- Ignoring the marks gives exactly the existing source one-attempt law at
this larger finite-depth auxiliary clock. -/
theorem markedStep_array_projection {N m : ℕ} (b : ℕ → Rates) (R : ℝ)
    (label : Square N → Option (Fin m)) (z : MarkedState N m) (y : DetStructures.State N) :
    DetStructures.countingPushforward Prod.fst (markedStep b R label z) y =
      LevelBirthArray.squareStep b N (proposalClock N R) z.1 y := by
  unfold markedStep
  rw [countingPushforward_atoms,Fintype.sum_option]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,proposalWeight,proposalOutcome]
  unfold LevelBirthArray.squareStep
  have he (q : Square N) :
      LevelBirthArray.clockRate b z.1 q/proposalClock N R *
        DetStructures.delta (DetStructures.jump z.1 q.1 q.2) y +
      (R-LevelBirthArray.clockRate b z.1 q)/proposalClock N R * DetStructures.delta z.1 y =
      R/proposalClock N R * DetStructures.delta z.1 y +
      LevelBirthArray.clockRate b z.1 q/proposalClock N R *
        (DetStructures.delta (DetStructures.jump z.1 q.1 q.2) y-DetStructures.delta z.1 y) := by ring
  simp only [he,Finset.sum_add_distrib,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  rw [←Finset.sum_div]
  ring

def flagsStep {N m : ℕ} (R : ℝ) (label : Square N → Option (Fin m)) : Matrix (Flags m) (Flags m) ℝ := fun f g =>
  (1-((N*N : ℕ)*R)/proposalClock N R)*DetStructures.delta f g +
    ∑ q : Square N, R/proposalClock N R * DetStructures.delta (mark label f q) g

/-- Every dominating proposal is recorded, even when the physical jump is
blocked or rejected. Its flag transition has no array-state dependence. -/
theorem markedStep_flags_projection {N m : ℕ} (b : ℕ → Rates) (R : ℝ)
    (label : Square N → Option (Fin m)) (z : MarkedState N m) (g : Flags m) :
    DetStructures.countingPushforward Prod.snd (markedStep b R label z) g = flagsStep R label z.2 g := by
  unfold markedStep
  rw [countingPushforward_atoms,Fintype.sum_option]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,proposalWeight,proposalOutcome]
  unfold flagsStep
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  ring

end InhomogeneousModels.HeightDualityBirthStability
