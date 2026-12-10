module

public import KM.CanonicalGibbsLaw

/-!
# Exhaustion of actual finite square-state laws

Every finite square of natural coordinates lies in a finite coordinate box.
Conditioning any probability measure on these boxes tends back to that
measure. This is the countable-window probability step; no determinantal
kernel identity is an input or a conclusion of this module.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace KM.FiniteWindowLimits

def box (d B : ℕ) : Finset (State d) :=
  Fintype.piFinset fun _ : Fin d => Fintype.piFinset fun _ : Fin d => Finset.range B

@[simp] theorem mem_box {d B : ℕ} (a : State d) :
    a ∈ box d B ↔ ∀ l i, a l i < B := by simp [box]

theorem box_mono (d : ℕ) : Monotone (fun B => (box d B : Set (State d))) := by
  intro B C h a ha
  simp only [Finset.mem_coe, mem_box] at ha ⊢
  exact fun l i => lt_of_lt_of_le (ha l i) h

theorem exists_mem_box {d : ℕ} (a : State d) : ∃ B, a ∈ box d B := by
  let M := Finset.univ.sup fun l : Fin d => Finset.univ.sup fun i : Fin d => a l i
  refine ⟨M + 1, (mem_box a).2 fun l i => ?_⟩
  have hi := Finset.le_sup (f := fun i : Fin d => a l i) (Finset.mem_univ i)
  have hl := Finset.le_sup (f := fun l : Fin d => Finset.univ.sup fun i : Fin d => a l i)
    (Finset.mem_univ l)
  exact Nat.lt_succ_of_le (hi.trans hl)

theorem iUnion_box (d : ℕ) : (⋃ B, (box d B : Set (State d))) = Set.univ := by
  ext a
  simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
  exact exists_mem_box a

theorem box_mass_tendsto_one {d : ℕ} (μ : Measure (State d)) [IsProbabilityMeasure μ] :
    Tendsto (fun B => μ.real (box d B)) atTop (𝓝 1) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ) (box_mono d)
  rw [iUnion_box, measure_univ] at h
  simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp h

theorem inter_box_mass_tendsto {d : ℕ} (μ : Measure (State d)) [IsFiniteMeasure μ]
    (A : Set (State d)) :
    Tendsto (fun B => μ.real (A ∩ (box d B : Set (State d)))) atTop (𝓝 (μ.real A)) := by
  have hm : Monotone (fun B => A ∩ (box d B : Set (State d))) := by
    intro B C h a ha
    exact ⟨ha.1, box_mono d h ha.2⟩
  have he : (⋃ B, A ∩ (box d B : Set (State d))) = A := by
    rw [← Set.inter_iUnion, iUnion_box, Set.inter_univ]
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [he] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ A)).comp h

/-- Literal normalized event mass in the finite coordinate window. -/
def conditionedMass {d : ℕ} (μ : Measure (State d)) (A : Set (State d)) (B : ℕ) : ℝ :=
  μ.real (A ∩ (box d B : Set (State d))) / μ.real (box d B)

theorem conditionedMass_tendsto {d : ℕ} (μ : Measure (State d)) [IsProbabilityMeasure μ]
    (A : Set (State d)) :
    Tendsto (conditionedMass μ A) atTop (𝓝 (μ.real A)) := by
  have h := (inter_box_mass_tendsto μ A).div (box_mass_tendsto_one μ) one_ne_zero
  have he : ((fun B => μ.real (A ∩ (box d B : Set (State d)))) /
      (fun B => μ.real (box d B))) = conditionedMass μ A := by
    funext B
    rfl
  rw [he, div_one] at h
  exact h

theorem eventually_box_mass_ne_zero {d : ℕ} (μ : Measure (State d)) [IsProbabilityMeasure μ] :
    ∀ᶠ B in atTop, μ.real (box d B) ≠ 0 :=
  (box_mass_tendsto_one μ).eventually_ne one_ne_zero

end KM.FiniteWindowLimits
