module

public import DetStructures.Path.NonCollision

/-! Actual skeleton support and unit-right-jump geometry of the birth paths. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace DetStructures.Path

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A transition drawn from the actual kernel almost surely has nonzero matrix mass. -/
theorem transitionKernel_ae_nonzero (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (a : α) :
    ∀ᵐ b ∂transitionKernel p hp a, p a b ≠ 0 := by
  rw [ae_iff]
  change (rowPMF p hp a).toMeasure {b | ¬ p a b ≠ 0} = 0
  rw [(rowPMF p hp a).toMeasure_apply (Set.to_countable _ |>.measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  change (if ¬ p a b ≠ 0 then ENNReal.ofReal (p a b) else 0) = 0
  by_cases hb : p a b = 0 <;> simp [hb]

/-- Almost every actual infinite trajectory uses supported transitions at every update. -/
theorem trajectoryMeasure_ae_transitions (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) :
    ∀ᵐ Z ∂trajectoryMeasure p hp x, ∀ n, p (Z n) (Z (n+1)) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  have hc : ∀ᵐ z ∂(trajectoryMeasure p hp x).map (Preorder.frestrictLe n),
      ∀ᵐ y ∂historyKernel p hp n z,
        p (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) y ≠ 0 :=
    Filter.Eventually.of_forall (fun z => transitionKernel_ae_nonzero p hp _)
  have hj := Measure.ae_compProd_of_ae_ae
    (p := fun z : (Finset.Iic n → α) × α =>
      p (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) z.2 ≠ 0)
    (Set.to_countable _ |>.measurableSet) hc
  rw [trajectoryMeasure_prefix_next] at hj
  exact ae_of_ae_map
    (f := fun Z : ℕ → α => (Preorder.frestrictLe n Z, Z (n+1))) (by fun_prop) hj

end DetStructures.Path
namespace DetStructures.KM

/-- The scan transition only holds or increments exactly one coordinate by one. -/
theorem scanStep_nonzero_unit_update (E : Environment) {N : ℕ} (x y : Row N)
    (h : scanStep E x y ≠ 0) : y = x ∨ ∃ i : Fin N, rowJump x i = y := by
  by_cases hxy : y = x
  · exact Or.inl hxy
  right
  by_contra hi
  have hx : x ≠ y := Ne.symm hxy
  have hj : ∀ i : Fin N, rowJump x i ≠ y := by simpa only [not_exists] using hi
  apply h
  simp [scanStep, delta, hx, hj]

theorem le_rowJump {N : ℕ} (x : Row N) (i j : Fin N) : x j ≤ rowJump x i j := by
  by_cases hji : j = i
  · subst j
    simp [rowJump]
  · simp [rowJump, hji]

end DetStructures.KM
namespace DetStructures

/-- Under the actual clock-and-skeleton law, every embedded update holds or
moves exactly one particle one lattice site to the right. -/
theorem birthPathMeasure_ae_unit_updates (E : Environment) {N : ℕ} (x : Row N) :
    ∀ᵐ ω ∂birthPathMeasure E x, ∀ n,
      ω.2 (n+1) = ω.2 n ∨ ∃ i : Fin N, KM.rowJump (ω.2 n) i = ω.2 (n+1) := by
  have hz := Path.trajectoryMeasure_ae_transitions (KM.scanStep E)
    (KM.scanStep_countingProbability E) x
  have hmap : (birthPathMeasure E x).map Prod.snd =
      Path.trajectoryMeasure (KM.scanStep E) (KM.scanStep_countingProbability E) x := by
    have := Path.Clock.clockMeasure_probability (KM.jointClock_pos E N)
    change ((Path.Clock.clockMeasure (KM.jointClock E N)).prod
      (Path.trajectoryMeasure (KM.scanStep E) (KM.scanStep_countingProbability E) x)).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hz' : ∀ᵐ Z ∂(birthPathMeasure E x).map Prod.snd,
      ∀ n, KM.scanStep E (Z n) (Z (n+1)) ≠ 0 := by
    rw [hmap]
    exact hz
  have hprod := ae_of_ae_map measurable_snd.aemeasurable hz'
  filter_upwards [hprod] with ω hω n
  exact KM.scanStep_nonzero_unit_update E _ _ (hω n)

/-- Every coordinate of a skeleton with unit right updates is nondecreasing. -/
theorem skeleton_coordinate_monotone {N : ℕ} (Z : ℕ → Row N)
    (hZ : ∀ n, Z (n+1) = Z n ∨ ∃ i : Fin N, KM.rowJump (Z n) i = Z (n+1))
    (j : Fin N) : Monotone (fun n => Z n j) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases hZ n with h | ⟨i, hi⟩
  · rw [h]
  · rw [← hi]
    exact KM.le_rowJump _ _ _

/-- The interpolation of a coordinatewise nondecreasing skeleton is nondecreasing
at all real times. Its total bad-clock definition is constant. -/
theorem birthPath_monotone_of_skeleton {N : ℕ} (ω : BirthPathSample N)
    (hZ : ∀ j : Fin N, Monotone (fun n => ω.2 n j)) (j : Fin N) :
    Monotone (fun t : ℝ => birthPath t ω j) := by
  intro s t hst
  by_cases hG : Path.Clock.GoodClock ω.1
  · change Path.timeState s ω j ≤ Path.timeState t ω j
    simp only [Path.timeState, ite_eq_left hG]
    apply hZ j
    by_cases hs : 0 ≤ s
    · exact Path.Clock.count_mono hG hs hst
    · rw [Path.Clock.count_nonpositive hG (le_of_not_ge hs)]
      exact Nat.zero_le _
  · simp [birthPath, Path.timeState, hG]

/-- Almost every genuine birth path has nondecreasing coordinates at all real times. -/
theorem birthPathMeasure_ae_monotone (E : Environment) {N : ℕ} (x : Row N) :
    ∀ᵐ ω ∂birthPathMeasure E x, ∀ j : Fin N,
      Monotone (fun t : ℝ => birthPath t ω j) := by
  filter_upwards [birthPathMeasure_ae_unit_updates E x] with ω hω j
  exact birthPath_monotone_of_skeleton ω (skeleton_coordinate_monotone ω.2 hω) j

/-- The clock used by almost every actual birth-path sample has positive holding
times and divergent epochs. -/
theorem birthPathMeasure_ae_goodClock (E : Environment) {N : ℕ} (x : Row N) :
    ∀ᵐ ω ∂birthPathMeasure E x, Path.Clock.GoodClock ω.1 := by
  have hmap : (birthPathMeasure E x).map Prod.fst =
      Path.Clock.clockMeasure (KM.jointClock E N) := by
    change ((Path.Clock.clockMeasure (KM.jointClock E N)).prod
      (Path.trajectoryMeasure (KM.scanStep E) (KM.scanStep_countingProbability E) x)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hc : ∀ᵐ a ∂(birthPathMeasure E x).map Prod.fst, Path.Clock.GoodClock a := by
    rw [hmap]
    exact Path.Clock.ae_goodClock (KM.jointClock_pos E N)
  exact ae_of_ae_map measurable_fst.aemeasurable hc

/-- At each actual clock epoch, the real-time path holds or makes one unit right
update; this identifies the skeleton support with the path's actual geometry. -/
theorem birthPathMeasure_ae_epoch_updates (E : Environment) {N : ℕ} (x : Row N) :
    ∀ᵐ ω ∂birthPathMeasure E x, ∀ n,
      birthPath (Path.Clock.epoch ω.1 (n+1)) ω = birthPath (Path.Clock.epoch ω.1 n) ω ∨
        ∃ i : Fin N, KM.rowJump (birthPath (Path.Clock.epoch ω.1 n) ω) i =
          birthPath (Path.Clock.epoch ω.1 (n+1)) ω := by
  filter_upwards [birthPathMeasure_ae_goodClock E x, birthPathMeasure_ae_unit_updates E x]
    with ω hG hZ n
  simpa only [birthPath, Path.timeState, ite_eq_left hG, Path.Clock.count_epoch hG] using hZ n

end DetStructures
