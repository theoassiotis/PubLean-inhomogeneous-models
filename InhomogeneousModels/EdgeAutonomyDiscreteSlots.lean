module

public import InhomogeneousModels.EdgeAutonomyContinuousGeometry
public import InhomogeneousModels.DiscreteArrayNormalization
public import InhomogeneousModels.DiscreteRowCorrelationsHistory

/-! Independent-coordinate integration for the literal edge updates. -/
@[expose] public section
open MeasureTheory Set
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels

/-- The literal cap atom also normalizes for an incompatible pushed start:
then all mass is at the cap. This only extends the auxiliary raw-row law. -/
theorem geometricClippedMass_hasSum_all (a : Rates) {β : ℝ} (hβ : 0 ≤ β)
    (start : ℕ) (cap : Option ℕ) : HasSum (geometricClippedMass a β start cap) 1 := by
  cases cap with
  | none => exact geometricClippedMass_hasSum a hβ start none (by simp)
  | some stop =>
    by_cases hs : start ≤ stop
    · exact geometricClippedMass_hasSum a hβ start (some stop) (by intro _ h; cases h; exact hs)
    · have he : geometricClippedMass a β start (some stop) =
          fun y => if y = stop then 1 else 0 := by
        funext y
        by_cases hy : y = stop
        · subst y
          simp [geometricClippedMass,geometricTail,Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hs)]
        · by_cases hys : y < stop
          · simp [geometricClippedMass,hys,geometricMass,show ¬start ≤ y by omega,hy]
          · simp [geometricClippedMass,hys,hy]
      rw [he]
      exact hasSum_ite_eq stop 1

/-- The selected coordinate of an independent normalized finite row has
its original atom, with all other coordinates integrated out. -/
theorem independentRow_coordinate_hasSum {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hn : ∀ i y, 0 ≤ f i y) (hs : ∀ i, HasSum (f i) 1) (k : Fin n) (v : ℕ) :
    HasSum (fun z : Fin n → ℕ => if z k = v then ∏ i, f i (z i) else 0) (f k v) := by
  let μ : Fin n → Measure ℕ := fun i =>
    Measure.sum (fun y => ENNReal.ofReal (f i y) • Measure.dirac y)
  let : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i => (hs i).isProbabilityMeasure_sum_dirac (hn i)
  let ν := Measure.pi μ
  have ha (z : Fin n → ℕ) : (ν {z}).toReal = ∏ i, f i (z i) := by
    rw [show ν {z} = ∏ i, μ i {z i} from Measure.pi_singleton μ z]
    simp only [μ,Measure.sum_smul_dirac_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i (z i)),
      ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => hn i (z i)))]
  have ht : ν {z | z k = v} = μ k {v} := by
    calc
      _ = (ν.map (Function.eval k)) {v} :=
        (Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton v)).symm
      _ = μ k {v} := congrArg (fun m : Measure ℕ => m {v}) (measurePreserving_eval μ k).map_eq
  have h := observation_test_hasSum ν id measurable_id (fun z : Fin n → ℕ => z k = v)
  have hatom (z : Fin n → ℕ) : {ω : Fin n → ℕ | ω = z} = {z} := by ext ω; rfl
  simp only [id_eq,hatom,ha,ht] at h
  simpa only [μ,Measure.sum_smul_dirac_singleton,ENNReal.toReal_ofReal (hn k v)] using h

/-- The single literal row atom, before multiplying over the row. -/
def DiscreteStep.rowAtom {N : ℕ} (a : Rates) (step : DiscreteStep)
    (old : RawArray (N+1)) (lower : RawArray N) (i : Fin (N+1)) (v : ℕ) : ℝ :=
  match step with
  | .bernoulli α => bernoulliClippedMass a α (old (Fin.last N) i)
      (lowerLeftFloor (rawArraySnoc lower (fun _ => 0)) ⟨Fin.last N,i⟩)
      (lowerRight (rawArraySnoc lower (fun _ => 0)) ⟨Fin.last N,i⟩) v
  | .geometric β => geometricClippedMass a β
      (max (old (Fin.last N) i)
        (lowerLeftFloor (rawArraySnoc lower (fun _ => 0)) ⟨Fin.last N,i⟩))
      (lowerRight old ⟨Fin.last N,i⟩) v

private theorem lowerRight_snoc_last {N : ℕ} (lower : RawArray N)
    (z w : Fin (N+1) → ℕ) (i : Fin (N+1)) :
    lowerRight (rawArraySnoc lower z) ⟨Fin.last N,i⟩ =
      lowerRight (rawArraySnoc lower w) ⟨Fin.last N,i⟩ := by
  unfold lowerRight
  dsimp only
  by_cases hi : i.val < N
  · have hN : 0 < N := by omega
    simp [hi,rawArraySnoc,Fin.snoc,hN]
  · simp [hi]

private theorem lowerLeftFloor_snoc_last {N : ℕ} (lower : RawArray N)
    (z w : Fin (N+1) → ℕ) (i : Fin (N+1)) :
    lowerLeftFloor (rawArraySnoc lower z) ⟨Fin.last N,i⟩ =
      lowerLeftFloor (rawArraySnoc lower w) ⟨Fin.last N,i⟩ := by
  unfold lowerLeftFloor
  dsimp only
  by_cases hi : 0 < i.val
  · have hN : 0 < N := by have := i.isLt; omega
    simp [hi,rawArraySnoc,Fin.snoc,hN]
  · simp [hi]

theorem DiscreteStep.rowFactor_eq_atoms {N : ℕ} (a : Rates) (step : DiscreteStep)
    (old : RawArray (N+1)) (lower : RawArray N) (z : Fin (N+1) → ℕ) :
    step.rowFactor a old lower z = ∏ i, step.rowAtom a old lower i (z i) := by
  cases step <;> unfold DiscreteStep.rowFactor DiscreteStep.rowAtom
  · apply Finset.prod_congr rfl
    intro i _
    rw [bernoulliSlotMass_eq_clipped,lowerLeftFloor_snoc_last lower z (fun _ => 0) i,
      lowerRight_snoc_last lower z (fun _ => 0) i]
    simp only [rawArraySnoc_last]
  · apply Finset.prod_congr rfl
    intro i _
    rw [geometricSlotMass_eq_clipped,lowerLeftFloor_snoc_last lower z (fun _ => 0) i]
    simp only [rawArraySnoc_last]

                                                                   
                                                                           
theorem DiscreteStep.rowAtom_eq_last_slotMass {N : ℕ} (a : Rates) (step : DiscreteStep)
    (old next : RawArray (N+1)) (i : Fin (N+1)) :
    step.rowAtom a old (rawArrayPrefix next) i (next (Fin.last N) i) =
      match step with
      | .bernoulli α => bernoulliSlotMass a α old next ⟨Fin.last N,i⟩
      | .geometric β => geometricSlotMass a β old next ⟨Fin.last N,i⟩ := by
  have hf := lowerLeftFloor_snoc_last (rawArrayPrefix next) (next (Fin.last N)) (fun _ => 0) i
  have hc := lowerRight_snoc_last (rawArrayPrefix next) (next (Fin.last N)) (fun _ => 0) i
  rw [rawArraySnoc_prefix_last] at hf hc
  cases step with
  | bernoulli α =>
    change _ = bernoulliSlotMass a α old next ⟨Fin.last N,i⟩
    rw [bernoulliSlotMass_eq_clipped, DiscreteStep.rowAtom, hf, hc]
  | geometric β =>
    change _ = geometricSlotMass a β old next ⟨Fin.last N,i⟩
    rw [geometricSlotMass_eq_clipped, DiscreteStep.rowAtom, hf]

theorem DiscreteStep.rowAtom_nonneg {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (old : RawArray (N+1)) (lower : RawArray N)
    (i : Fin (N+1)) (v : ℕ) : 0 ≤ step.rowAtom a old lower i v := by
  cases step with
  | bernoulli α => exact bernoulliClippedMass_nonneg a hstep _ _ _ _
  | geometric β => exact geometricClippedMass_nonneg a hstep.1 _ _ _

theorem DiscreteStep.rowAtom_hasSum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (old : RawArray (N+1)) (lower : RawArray N)
    (i : Fin (N+1)) : HasSum (step.rowAtom a old lower i) 1 := by
  cases step with
  | bernoulli α => exact bernoulliClippedMass_hasSum a α _ _ _
  | geometric β => exact geometricClippedMass_hasSum_all a hstep.1 _ _

/-- Independent upper-row slots, including the selected endpoint. -/
theorem DiscreteStep.rowFactor_coordinate_hasSum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (old : RawArray (N+1)) (lower : RawArray N)
    (i : Fin (N+1)) (v : ℕ) :
    HasSum (fun z : Fin (N+1) → ℕ => if z i = v then step.rowFactor a old lower z else 0)
      (step.rowAtom a old lower i v) := by
  simpa only [step.rowFactor_eq_atoms] using independentRow_coordinate_hasSum
    (step.rowAtom a old lower) (step.rowAtom_nonneg a hstep old lower)
    (step.rowAtom_hasSum a hstep old lower) i v

end InhomogeneousModels
