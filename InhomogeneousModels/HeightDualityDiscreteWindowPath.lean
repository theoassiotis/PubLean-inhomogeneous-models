module

public import InhomogeneousModels.HeightDualityDiscreteWindowPathKernel
public import InhomogeneousModels.HeightDualityDiscretePathSupport

/-! Exact finite-window/overflow Markov projection of the actual arbitrary-start
discrete infinite-array law, with its complete observed cylinder FDD. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityDiscreteWindowPath
open HeightDuality HeightDualityBirthWindow

/-- Whole finite-depth path law, including the prescribed arbitrary start. -/
theorem pathMeasure_truncatePath (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray) (N : ℕ) :
    (HeightDualityDiscretePath.pathMeasure b step hs x).map
      (fun ω t => (ω t).truncate N) = HeightDualityDiscretePath.finiteMeasure b step hs x N := by
  have hm : Measurable (fun (ω : ℕ → InfiniteArray) t => (ω t).truncate N) :=
    Measurable.of_eval (fun t => (HeightDualityDiscretePath.measurableTruncate N).comp (measurable_pi_apply t))
  rw [HeightDualityDiscretePath.pathMeasure,Measure.map_map hm DiscreteArrayProcess.measurable_depthPathToArray]
  have he : (fun (ω : DiscreteArrayProcess.TraceDepthTrajectory) t =>
      (DiscreteArrayProcess.depthPathToArray ω t).truncate N) =ᵐ[
        HeightDualityDiscretePath.depthMeasure b step hs x] (fun ω => ω N) := by
    filter_upwards [HeightDualityDiscretePath.depthMeasure_coherent b step hs x] with ω hω
    funext t
    exact DiscreteArrayProcess.truncate_depthPathToArray hω t N
  exact (Measure.map_congr he).trans (HeightDualityDiscretePath.depthMeasure_marginal b step hs x N)

/-- A finite-depth window observation of every time, with cemetery retained. -/
def observedPath {K L D N : ℕ} (hN : K+L ≤ N) (ω : ℕ → InfiniteArray) : ℕ → WindowState K L D :=
  fun t => observe (D:=D) hN ((ω t).truncate N)

theorem measurable_observedPath {K L D N : ℕ} (hN : K+L ≤ N) : Measurable (observedPath (D:=D) hN) :=
  Measurable.of_eval (fun t => (measurable_of_countable (observe (D:=D) hN)).comp
    ((HeightDualityDiscretePath.measurableTruncate N).comp (measurable_pi_apply t)))

/-- The entire observed trajectory has the actual stochastic window-chain law. -/
theorem pathMeasure_observedPathLaw (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray)
    {K L D N : ℕ} (hN : K+L ≤ N) :
    (HeightDualityDiscretePath.pathMeasure b step hs x).map (observedPath (D:=D) hN) =
      DetStructures.Path.trajectoryMeasure (kernel b step (D:=D) hN) (kernel_countingProbability b step hs (D:=D) hN)
        (observe (D:=D) hN (x.truncate N)) := by
  let finiteObs : (ℕ → Array N) → (ℕ → WindowState K L D) := fun ω t => observe (D:=D) hN (ω t)
  let truncPath : (ℕ → InfiniteArray) → (ℕ → Array N) := fun ω t => (ω t).truncate N
  have hfiniteObs : Measurable finiteObs :=
    Measurable.of_eval (fun t => (measurable_of_countable (observe (D:=D) hN)).comp (measurable_pi_apply t))
  have htrunc : Measurable truncPath :=
    Measurable.of_eval (fun t => (HeightDualityDiscretePath.measurableTruncate N).comp (measurable_pi_apply t))
  have hlump := DiscreteArrayProcess.trajectoryMeasure_lumping
    (LevelDiscreteArray.mass b step) (kernel b step (D:=D) hN) (LevelDiscreteArray.countingProbability b step hs)
    (kernel_countingProbability b step hs (D:=D) hN) (observe (D:=D) hN) (oneStep_projection b step hs hN) (x.truncate N)
  calc
    _ = ((HeightDualityDiscretePath.pathMeasure b step hs x).map truncPath).map finiteObs :=
      (Measure.map_map hfiniteObs htrunc).symm
    _ = (HeightDualityDiscretePath.finiteMeasure b step hs x N).map finiteObs := by
      rw [pathMeasure_truncatePath b step hs x N]
    _ = _ := hlump

/-- Exact observed cylinders, including repeated observations and arbitrary
initial arrays, for every allowed common same-depth truncation. -/
theorem pathMeasure_observed_cylinder (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : InfiniteArray)
    {K L D N : ℕ} (hN : K+L ≤ N) (m : ℕ) (times : Fin (m+1) → ℕ)
    (states : Fin (m+1) → WindowState K L D) (htimes : Monotone times) :
    ((HeightDualityDiscretePath.pathMeasure b step hs x)
      {ω | ∀ i, observe (D:=D) hN ((ω (times i)).truncate N) = states i}).toReal =
      finiteHistoryWeight (transition b step hN) (observe (D:=D) hN (x.truncate N)) times states := by
  have hm : MeasurableSet {ω : ℕ → WindowState K L D | ∀ i, ω (times i) = states i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  have h := DetStructures.Path.trajectoryMeasure_fdd_real (kernel b step (D:=D) hN)
    (kernel_countingProbability b step hs (D:=D) hN) (observe (D:=D) hN (x.truncate N)) times htimes states
  simp only [measureReal_def,DetStructures.Path.FDDEvent] at h
  rw [←pathMeasure_observedPathLaw b step hs x hN,
    Measure.map_apply (measurable_observedPath hN) hm] at h
  simpa only [Set.preimage,Set.mem_ofPred_eq,observedPath,finiteHistoryWeight,transition,Nat.sub_zero] using h

/-- Every containing finite depth reads the same literal window of an
infinite legal array; stable support is not needed for this equality. -/
theorem observe_truncate_depth_eq {K L D N M : ℕ} (hN : K+L ≤ N) (hM : K+L ≤ M)
    (x : InfiniteArray) : observe (D:=D) hN (x.truncate N) = observe (D:=D) hM (x.truncate M) := by
  apply observe_eq_of_values
  intro i r hr
  rw [finiteValue_truncate _ _ _ _ (by have := i.isLt; omega),
    finiteValue_truncate _ _ _ _ (by have := i.isLt; omega)]

theorem observedPath_depth_eq {K L D N M : ℕ} (hN : K+L ≤ N) (hM : K+L ≤ M) :
    observedPath (D:=D) hN = observedPath (D:=D) hM := by
  funext ω t
  exact observe_truncate_depth_eq hN hM (ω t)

/-- Any common larger finite depth gives exactly the same stochastic window
kernel, so source comparisons can freely choose a containing common depth. -/
theorem kernel_depth_eq (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {K L D N M : ℕ}
    (hN : K+L ≤ N) (hM : K+L ≤ M) (u v : WindowState K L D) :
    kernel b step hN u v = kernel b step hM u v := by
  cases u with
  | none => rfl
  | some u =>
    have h₁ := pathMeasure_observed_cylinder b step hs u.extend.val hN 0
      (fun _ => 1) (fun _ => v) monotone_const
    have h₂ := pathMeasure_observed_cylinder b step hs u.extend.val hM 0
      (fun _ => 1) (fun _ => v) monotone_const
    have he : {ω : ℕ → InfiniteArray | ∀ i : Fin 1, observe (D:=D) hN ((ω 1).truncate N) = v} =
        {ω : ℕ → InfiniteArray | ∀ i : Fin 1, observe (D:=D) hM ((ω 1).truncate M) = v} := by
      ext ω
      simp_rw [observe_truncate_depth_eq hN hM]
    simp only [finiteHistoryWeight,transition,Nat.sub_zero,Fin.prod_univ_zero,mul_one,
      DetStructures.matrixPower_one,observe_extend] at h₁ h₂
    rw [he] at h₁
    exact h₁.symm.trans h₂

end InhomogeneousModels.HeightDualityDiscreteWindowPath
