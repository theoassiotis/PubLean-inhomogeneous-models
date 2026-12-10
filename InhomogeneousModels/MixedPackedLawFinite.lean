module

public import InhomogeneousModels.DiscreteArrayNormalization
public import InhomogeneousModels.ContinuousArrayClock
public import DetStructures.Multilevel.Evolution.Prefix
public import DetStructures.MarkovFunctions.Lumping

/-! Normalization and depth consistency for the literal chronological
Bernoulli-list, geometric-list, continuous-birth terminal mass of Theorem 2.9,
arXiv:2310.18055v2. No Gibbs or correlation identity is used. -/
@[expose] public section
open MeasureTheory Set
open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace MixedPackedLaw

private theorem square_not_in_range_not_admissible {N : ℕ} (z : DetStructures.State N)
    (hz : z ∉ Set.range (fun y : Array N => toDetState y.val)) : ¬DetStructures.Admissible z := by
  intro had
  exact hz ⟨⟨fromDetState z,fromDetState_legal had⟩, toDetState_fromDetState had⟩

/-- The birth law on legal triangular arrays is the checked square law
restricted to its invariant legal support. -/
theorem arrayBirth_countingProbability (a : Rates) (t : ℝ≥0) {N : ℕ} (x : Array N) :
    DetStructures.CountingProbability (arrayBirth a t x) := by
  have hp := DetStructures.pushBlock_countingProbability a.toDetEnvironment N t t.property (toDetState x.val)
  have hinj : Function.Injective (fun y : Array N => toDetState y.val) := by
    intro y z hyz
    exact Subtype.ext (toDetState_injective hyz)
  have hs := (Function.Injective.hasSum_iff (g := fun y : Array N => toDetState y.val) hinj
    (fun z hz => DetStructures.pushBlock_eq_zero_of_not_admissible a.toDetEnvironment N
      (toDetState x.val) z (toDetState_admissible x.property)
      (square_not_in_range_not_admissible z hz) t)).mpr (hp.2.1.hasSum_iff.mpr hp.2.2)
  have he : HasSum (arrayBirth a t x) 1 := by
    convert hs using 1
    funext y
    exact arrayBirth_eq_pushBlock a N t x y
  exact ⟨fun y => by rw [arrayBirth_eq_pushBlock a]; exact hp.1 _, he.summable, he.tsum_eq⟩

theorem toDetState_arrayPrefix {N : ℕ} (x : Array (N+1)) :
    toDetState (arrayPrefix x).val = DetStructures.project N (toDetState x.val) := by
  funext n i
  simp [toDetState, arrayPrefix, rawArrayPrefix, DetStructures.project, DetStructures.entry]
  split_ifs <;> rfl

                                                                            
theorem arrayBirth_prefix_hasSum (a : Rates) (t : ℝ≥0) (N : ℕ)
    (x : Array (N+1)) (y : Array N) :
    HasSum (fun z : Array (N+1) => if arrayPrefix z = y then arrayBirth a t x z else 0)
      (arrayBirth a t (arrayPrefix x) y) := by
  let f : DetStructures.State (N+1) → ℝ := fun z =>
    if DetStructures.project N z = toDetState y.val then
      DetStructures.pushBlock a.toDetEnvironment (N+1) t (toDetState x.val) z else 0
  have hzero (z : DetStructures.State (N+1))
      (hz : z ∉ Set.range (fun z : Array (N+1) => toDetState z.val)) : f z = 0 := by
    have h := DetStructures.pushBlock_eq_zero_of_not_admissible a.toDetEnvironment (N+1)
      (toDetState x.val) z (toDetState_admissible x.property)
      (square_not_in_range_not_admissible z hz) t
    simp [f,h]
  have hinj : Function.Injective (fun z : Array (N+1) => toDetState z.val) := by
    intro u v huv
    exact Subtype.ext (toDetState_injective huv)
  have hp := DetStructures.Multilevel.Evolution.pushBlock_projection_hasSum a.toDetEnvironment
    (show N ≤ N+1 by omega) (t : ℝ) t.property (toDetState x.val) (toDetState y.val)
  have hs := (Function.Injective.hasSum_iff (g := fun z : Array (N+1) => toDetState z.val)
    hinj hzero).mpr hp
  have hiff (z : Array (N+1)) :
      DetStructures.project N (toDetState z.val) = toDetState y.val ↔ arrayPrefix z = y := by
    rw [← toDetState_arrayPrefix]
    exact ⟨fun h => Subtype.ext (toDetState_injective h), fun h => congrArg (fun w : Array N => toDetState w.val) h⟩
  convert hs using 1
  · funext z
    by_cases hz : arrayPrefix z = y <;>
      simp [f, hiff, hz, arrayBirth_eq_pushBlock a]
  · rw [← toDetState_arrayPrefix, ← arrayBirth_eq_pushBlock a]

/-- A normalized composition preserves exact one-step projection. -/
theorem compose_lumping {A B : Type*} (π : A → B)
    (p q : A → A → ℝ) (p' q' : B → B → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (hq : ∀ x, DetStructures.CountingProbability (q x))
    (hq' : ∀ x, DetStructures.CountingProbability (q' x))
    (hlp : ∀ x y, DetStructures.countingPushforward π (p x) y = p' (π x) y)
    (hlq : ∀ x y, DetStructures.countingPushforward π (q x) y = q' (π x) y)
    (x : A) (y : B) :
    DetStructures.countingPushforward π (compose p q x) y = compose p' q' (π x) y := by
  rw [DetStructures.countingPushforward_eq_delta]
  unfold compose
  rw [DetStructures.counting_matrix_assoc hp hq (fun z => DetStructures.delta_countingProbability (π z)) x y]
  simp_rw [← DetStructures.countingPushforward_eq_delta, hlq]
  have h := DetStructures.counting_matrix_assoc hp
    (fun z => DetStructures.delta_countingProbability (π z)) hq' x y
  simp only [← DetStructures.countingPushforward_eq_delta, hlp] at h
  have he (z : A) : (∑' b, DetStructures.delta (π z) b * q' b y) = q' (π z) y := by
    simp [DetStructures.delta]
  simpa only [he] using h.symm

theorem receiving_delta_eq {A : Type*} [DecidableEq A] (x : A) :
    (delta x : A → ℝ) = DetStructures.delta x := by
  funext y
  by_cases h : x = y <;> simp [delta, DetStructures.delta, h]

/-- Literal chronological list products are normalized probability rows. -/
theorem arraySteps_countingProbability (a : Rates) (steps : List DiscreteStep)
    (hsteps : ∀ step ∈ steps, step.admissible a) {N : ℕ} (x : Array N) :
    DetStructures.CountingProbability (arraySteps a steps x) := by
  induction steps generalizing x with
  | nil =>
    rw [arraySteps, receiving_delta_eq]
    exact DetStructures.delta_countingProbability x
  | cons step rest ih =>
    exact DetStructures.countingProbability_mixture
      ⟨step.arrayMass_nonneg a (hsteps step (by simp)) x,
        (step.arrayMass_hasSum a (hsteps step (by simp)) x).summable,
        (step.arrayMass_hasSum a (hsteps step (by simp)) x).tsum_eq⟩
      (fun z => ih (fun s hs => hsteps s (by simp [hs])) z)

theorem arraySteps_prefix_tsum (a : Rates) (steps : List DiscreteStep)
    (hsteps : ∀ step ∈ steps, step.admissible a) (N : ℕ) (x : Array (N+1)) (y : Array N) :
    DetStructures.countingPushforward arrayPrefix (arraySteps a steps x) y =
      arraySteps a steps (arrayPrefix x) y := by
  induction steps generalizing x y with
  | nil =>
    simp only [arraySteps]
    simp_rw [receiving_delta_eq]
    exact DetStructures.countingPushforward_delta arrayPrefix x y
  | cons step rest ih =>
    apply compose_lumping arrayPrefix (step.arrayMass a) (arraySteps a rest)
      (step.arrayMass a) (arraySteps a rest)
    · intro z
      exact ⟨step.arrayMass_nonneg a (hsteps step (by simp)) z,
        (step.arrayMass_hasSum a (hsteps step (by simp)) z).summable,
        (step.arrayMass_hasSum a (hsteps step (by simp)) z).tsum_eq⟩
    · exact arraySteps_countingProbability a rest (fun s hs => hsteps s (by simp [hs]))
    · exact arraySteps_countingProbability a rest (fun s hs => hsteps s (by simp [hs]))
    · intro z w
      unfold DetStructures.countingPushforward
      convert step.arrayMass_prefix_tsum a (hsteps step (by simp)) z w using 1
      apply tsum_congr
      intro v
      by_cases hv : arrayPrefix v = w <;> simp [hv]
    · exact ih (fun s hs => hsteps s (by simp [hs]))

theorem packedSteps_admissible (a : Rates) (α β : List ℝ)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) :
    ∀ step ∈ α.map DiscreteStep.bernoulli ++ β.map DiscreteStep.geometric, step.admissible a := by
  intro step hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact hα r hr
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact hβ r hr

/-- Normalization of the exact Theorem 2.9 terminal mass in the source order. -/
theorem packedTerminalMass_countingProbability (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r) (N : ℕ) :
    DetStructures.CountingProbability (packedTerminalMass a α β t (N := N)) := by
  exact DetStructures.countingProbability_mixture
    (arraySteps_countingProbability a _ (packedSteps_admissible a α β hα hβ) (packed N))
    (arrayBirth_countingProbability a t)

theorem packedTerminalMass_prefix_tsum (a : Rates) (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ r ∈ α, BernoulliBound a r) (hβ : ∀ r ∈ β, GeometricBound a r)
    (N : ℕ) (y : Array N) :
    DetStructures.countingPushforward arrayPrefix (packedTerminalMass a α β t (N := N+1)) y =
      packedTerminalMass a α β t y := by
  exact compose_lumping arrayPrefix
    (arraySteps a (α.map DiscreteStep.bernoulli ++ β.map DiscreteStep.geometric))
    (arrayBirth a t) _ _
    (arraySteps_countingProbability a _ (packedSteps_admissible a α β hα hβ))
    (arrayBirth_countingProbability a t) (arrayBirth_countingProbability a t)
    (arraySteps_prefix_tsum a _ (packedSteps_admissible a α β hα hβ) N)
    (fun x z => by
      unfold DetStructures.countingPushforward
      convert (arrayBirth_prefix_hasSum a t N x z).tsum_eq using 1
      apply tsum_congr
      intro v
      by_cases hv : arrayPrefix v = z <;> simp [hv]) (packed (N+1)) y

end MixedPackedLaw
end InhomogeneousModels
