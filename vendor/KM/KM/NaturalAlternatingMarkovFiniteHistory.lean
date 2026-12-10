module

public import KM.NaturalInfiniteAlternating

/-! Endpoint and finite-observation identities for the actual natural
alternating paths, including observations outside the admissible array
space. These identities are used to extend across the complete past. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalAlternatingMarkov
open NaturalAlternatingHorizon

theorem globalLaw_endpoint (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (x : LiveState d) (t : ℝ≥0) (b : State d) :
    globalLaw R hR hL hN x {f | PathSpace.eval t f = b} =
      pushBlockMass R t x.val b := by
  let A : Set (PathSpace.Space (State d)) := {f | PathSpace.eval t f = b}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const
  have hc : clampPath t ⁻¹' A = A := by
    ext f
    simp only [A, mem_preimage, mem_ofPred_eq, eval_clampPath, clamp_end]
  have h := congrArg (fun μ : Measure (PathSpace.Space (State d)) => μ A)
    (globalLaw_map_clampPath R hR hL hN t x)
  rw [Measure.map_apply (clampPath_measurable t) hA, hc] at h
  exact h.trans (law_endpoint R hR hL t x.val b)

theorem pushBlockMass_zero_of_not_admissible (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (x : LiveState d) (t : ℝ≥0) (b : State d) (hb : ¬ Admissible b) :
    pushBlockMass R t x.val b = 0 := by
  rw [← globalLaw_endpoint R hR hL hN x t b]
  have h : ∀ᵐ f ∂globalLaw R hR hL hN x, ¬ PathSpace.eval t f = b := by
    filter_upwards [globalLaw_ae_admissible R hR hL hN x] with f hf
    intro he
    exact hb (he ▸ hf t t.2)
  simpa only [ae_iff, not_not] using h

theorem globalLaw_cylinder_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d m : ℕ} (x : LiveState d) (times : Fin m → ℝ≥0) (states : Fin m → State d)
    (i : Fin m) (hi : ¬ Admissible (states i)) :
    globalLaw R hR hL hN x (cylinder times states) = 0 := by
  apply measure_mono_null (t := {f | PathSpace.eval (times i) f = states i})
  · intro f hf
    change (fun j => PathSpace.eval (times j) f) = states at hf
    exact congrFun hf i
  · rw [globalLaw_endpoint R hR hL hN, pushBlockMass_zero_of_not_admissible R hR hL hN _ _ _ hi]

/-- Exact transition product at every ordered finite list of times, for
all values of the finite square representation. A first inadmissible
value forces a zero transition from the preceding admissible value. -/
theorem globalLaw_cylinder_all (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d m : ℕ} (x : LiveState d) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (states : Fin (m+1) → State d) :
    globalLaw R hR hL hN x (cylinder times states) =
      pushBlockMass R (times 0) x.val (states 0) *
        ∏ j : Fin m, pushBlockMass R ((times j.succ : ℝ) - times j.castSucc)
          (states j.castSucc) (states j.succ) := by
  classical
  by_cases hA : ∀ j, Admissible (states j)
  · exact globalLaw_cylinder R hR hL hN x times hmono states hA
  push Not at hA
  let bad := Finset.univ.filter (fun j : Fin (m+1) => ¬ Admissible (states j))
  have hbad : bad.Nonempty := by
    obtain ⟨j,hj⟩ := hA
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let j := bad.min' hbad
  have hj : ¬ Admissible (states j) := (Finset.mem_filter.mp (bad.min'_mem hbad)).2
  have hprev (i : Fin (m+1)) (hi : i < j) : Admissible (states i) := by
    by_contra hn
    exact (not_le.mpr hi) (bad.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  rw [globalLaw_cylinder_zero R hR hL hN x times states j hj]
  refine Fin.cases ?_ (fun k => ?_) j hj hprev
  · intro hj _
    rw [pushBlockMass_zero_of_not_admissible R hR hL hN x (times 0) (states 0) hj, zero_mul]
  · intro hj hprev
    let t : ℝ≥0 := ⟨(times k.succ : ℝ) - times k.castSucc,
      sub_nonneg.mpr (hmono (Fin.castSucc_le_succ k))⟩
    let a : LiveState d := ⟨states k.castSucc, hprev _ Fin.castSucc_lt_succ⟩
    have hz : pushBlockMass R ((times k.succ : ℝ) - times k.castSucc)
        (states k.castSucc) (states k.succ) = 0 :=
      pushBlockMass_zero_of_not_admissible R hR hL hN a t (states k.succ) hj
    have hp : ∏ i : Fin m, pushBlockMass R ((times i.succ : ℝ) - times i.castSucc)
        (states i.castSucc) (states i.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hz
    rw [hp, mul_zero]

theorem monotone_snoc {α : Type*} [Preorder α] {m : ℕ} (v : Fin m → α) (u : α)
    (hv : Monotone v) (hu : ∀ i, v i ≤ u) : Monotone (Fin.snoc v u) := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro j hj
    have he : j = Fin.last m := le_antisymm (Fin.le_last j) hj
    subst j
    rfl
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hu i
    · intro h
      simpa only [Fin.snoc_castSucc] using hv (Fin.castSucc_le_castSucc_iff.mp h)

theorem cylinder_snoc {d m : ℕ} (times : Fin m → ℝ≥0) (states : Fin m → State d)
    (t : ℝ≥0) (b : State d) :
    cylinder (Fin.snoc times t) (Fin.snoc states b) =
      {f | f ∈ cylinder times states ∧ PathSpace.eval t f = b} := by
  ext f
  change (fun i => PathSpace.eval (Fin.snoc (α := fun _ => ℝ≥0) times t i : ℝ≥0) f) = Fin.snoc states b ↔
    (fun i => PathSpace.eval (times i) f) = states ∧ PathSpace.eval t f = b
  constructor
  · intro hf
    refine ⟨funext (fun i => ?_), ?_⟩
    · simpa only [Fin.snoc_castSucc] using congrFun hf i.castSucc
    · simpa only [Fin.snoc_last] using congrFun hf (Fin.last m)
  · rintro ⟨h₁,h₂⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using h₂
    · simpa only [Fin.snoc_castSucc] using congrFun h₁ j

theorem globalLaw_snoc (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d m : ℕ} (x : LiveState d) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (states : Fin (m+1) → State d) (t : ℝ≥0) (b : State d)
    (ht : times (Fin.last m) ≤ t) :
    globalLaw R hR hL hN x (cylinder (Fin.snoc times t) (Fin.snoc states b)) =
      globalLaw R hR hL hN x (cylinder times states) *
        pushBlockMass R ((t : ℝ) - times (Fin.last m)) (states (Fin.last m)) b := by
  rw [globalLaw_cylinder_all R hR hL hN x (Fin.snoc times t)
      (monotone_snoc times t hmono (fun i => (hmono (Fin.le_last i)).trans ht)),
    globalLaw_cylinder_all R hR hL hN x times hmono, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_apply_zero, ← Fin.castSucc_succ, Fin.succ_last,
    Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]

#print axioms globalLaw_endpoint
#print axioms globalLaw_cylinder_all
#print axioms globalLaw_snoc

end KM.NaturalAlternatingMarkov
