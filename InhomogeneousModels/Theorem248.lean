module

public import InhomogeneousModels.AztecParticleCoupling
public import InhomogeneousModels.DiscreteRowLaw

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace InhomogeneousModels

namespace AztecParticle
open AztecGeometry

/-- The symbol in Theorem 2.48 for the row observed at sizes `t+n+1`. -/
def rowSymbol (s t : ℕ) (z : ℂ) : ℂ := (1 - z) ^ (t - s)

private def steps : ℕ → DiscreteStep := fun _ => .bernoulli 1

@[simp] private theorem discreteSymbol_steps : discreteSymbol steps = rowSymbol := by
  funext s t z
  simp [discreteSymbol, steps, DiscreteStep.symbol, bernoulliSymbol, rowSymbol, Nat.card_Ico]

/-- The finite-time prescription from Figure 4 for the unit Bernoulli schedule. -/
def rowContours (a : Rates) (h : ℕ) (C I : Contour) : Prop :=
  CorrelationContours a C I (if h = 0 then ∅ else {1}) ∅

private theorem rowContours_iff (a : Rates) (h : ℕ) (C I : Contour) :
    rowContours a h C I ↔
      CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h) := by
  have hβ : geometricParameters steps 0 h = ∅ := by
    ext β
    simp [geometricParameters, steps]
  have hα : bernoulliParameters steps 0 h = (if h = 0 then ∅ else {1}) := by
    by_cases hh : h = 0
    · subst h
      ext α
      simp [bernoulliParameters]
    · ext α
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, hit, he⟩
        simpa [hh] using (DiscreteStep.bernoulli.inj he).symm
      · intro hα
        have he : α = 1 := by simpa [hh] using hα
        exact ⟨0, le_rfl, Nat.pos_of_ne_zero hh, by simp [steps, he]⟩
  rw [rowContours, hα, hβ]

/-- The row assertion on the same coupling as the cover marginals. It uses
    the paper's ordered finite-time Markov law and arbitrary distinct sites. -/
def CoverRowConclusions (a : Rates) (μ : Measure CoverTrajectory)
    (h : ℕ) (C I : Contour) (n : ℕ) : Prop :=
  (∀ s t, s ≤ t → t ≤ h → Stochastic (fun x y : W (n+1) =>
    rowTransition a C (rowSymbol s t) x y)) ∧
  (∀ (m : ℕ) (times : Fin (m+1) → ℕ) (states : Fin (m+1) → W (n+1)),
    StrictMono times → (∀ i, times i ≤ h) →
    ((μ {d | ∀ i, coverRowPath n d (times i) = states i}).toReal : ℂ) =
      finiteHistoryWeight (fun s t => rowTransition a C (rowSymbol s t))
        (packedRow (n+1)) times states) ∧
  (∀ (m : ℕ) (sites : Fin (m+1) → ℕ × ℕ), Function.Injective sites →
    (∀ i, (sites i).1 ≤ h) →
    ((μ {d | ∀ i, ∃ j : Fin (n+1), (coverRowPath n d (sites i).1).val j =
      (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j => rowKernel a C I rowSymbol (n+1) (sites i) (sites j)))

@[simp] theorem coverRowPath_zero (n : ℕ) (d : CoverTrajectory) :
    coverRowPath n d 0 = packedRow (n+1) := by
  have htop {N : ℕ} (c : DimerCover N) (j : Fin N) (hj : j.val + 1 = N) :
      particleRow c j = packedRow (j.val+1) := by
    cases N with
    | zero => exact Fin.elim0 j
    | succ k =>
      have he : j = Fin.last k := Fin.ext (Nat.succ.inj hj)
      subst j
      exact particleRow_top_eq_packed c
  unfold coverRowPath
  exact htop _ _ (by simp)

private theorem measure_row_test {a : Rates} {hB : BernoulliBound a 1}
    {μ : Measure CoverTrajectory} {n : ℕ}
    (hμ : μ.map (coverRowPath n) =
      (DiscreteArrayProcess.finitePathMeasure a steps (unitBernoulli_admissible a hB) (n+1)).map
        (fun z t => topRow (z t)))
    {E : Set (ℕ → W (n+1))} (hE : MeasurableSet E) :
    μ (coverRowPath n ⁻¹' E) =
      (DiscreteArrayProcess.packedDiscretePathMeasure a steps (unitBernoulli_admissible a hB))
        ((fun z t => topRow ((z t).truncate (n+1))) ⁻¹' E) := by
  rw [← Measure.map_apply (measurable_coverRowPath n) hE, hμ]
  change (Measure.map _ (DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1) _ _)) E = _
  have htop : Measurable (fun (z : ℕ → Array (n+1)) t => topRow (z t)) :=
    Measurable.of_eval (fun t => (measurable_of_countable topRow).comp (measurable_pi_apply t))
  rw [← receivingInfinitePath_truncate a hB (n+1),
    Measure.map_map htop (measurable_truncatePath (n+1)),
    Measure.map_apply (htop.comp (measurable_truncatePath (n+1))) hE]
  rfl

end AztecParticle

open AztecGeometry AztecParticle

/-- Theorem 2.48, including the same coupling for all sizes and all sheared
    particle laws. The source row number is `n+1`. -/
def Theorem248 : Prop :=
  ∀ (a : Rates), a.upper < 1 → ∀ (z₁ z₂ : ℕ → ℝ),
    (∀ x, 0 < z₁ x) → (∀ x, 0 < z₂ x) →
    (∀ x, z₁ x / (z₁ x + z₂ x) = a.atSite x) →
    ∃ μ : Measure CoverTrajectory, IsProbabilityMeasure μ ∧
      (∀ (k : ℕ) (d : DimerCover k),
        μ.real {trajectory | trajectory k = d} = normalizedMass (separableWeight z₁ z₂ k) d) ∧
      (∀ n : ℕ, ∀ᵐ d ∂μ, coverRowPath n d 0 = packedRow (n+1)) ∧
      ∀ h : ℕ, (∃ C I, rowContours a h C I) ∧
        ∀ C I, rowContours a h C I → ∀ n, CoverRowConclusions a μ h C I n

theorem theorem248 : Theorem248 := by
  intro a hu z₁ z₂ h₁ h₂ hratio
  obtain ⟨μ, hprob, hmarg, hpath⟩ := separable_coupling a hu z₁ z₂ h₁ h₂ hratio
  have hB := unitBernoulliBound_of_upper_lt_one a hu
  have hadm := unitBernoulli_admissible a hB
  refine ⟨μ,hprob,hmarg,fun n => Filter.Eventually.of_forall (coverRowPath_zero n),?_⟩
  intro h
  refine ⟨?_,?_⟩
  · obtain ⟨R,C,I,r,hR,hC,hgeom,hCI,_,_,_⟩ := exists_discrete_spectral_contours a steps hadm h
    exact ⟨C,I,(rowContours_iff a h C I).mpr hCI⟩
  · intro C I hCI n
    have hCCI := (rowContours_iff a h C I).mp hCI
    have hfdd := packedDiscrete_row_fdd a steps hadm h C I hCCI n
    refine ⟨?_,?_,?_⟩
    · intro s t hst hth
      simpa only [discreteSymbol_steps] using
        discrete_rowTransition_stochastic a steps hadm h C I hCCI hst hth (n+1)
    · intro m times states htimes hbound
      let E : Set (ℕ → W (n+1)) := {x | ∀ i, x (times i) = states i}
      have hE : MeasurableSet E := by
        show MeasurableSet {x : ℕ → W (n+1) | ∀ i, x (times i) = states i}
        measurability
      rw [show {d | ∀ i, coverRowPath n d (times i) = states i} = coverRowPath n ⁻¹' E from rfl,
        measure_row_test (hB := hB) (hpath n) hE]
      simpa only [E, preimage, mem_ofPred_eq, discreteSymbol_steps] using hfdd m times states htimes hbound
    · intro m sites hinj hbound
      let E : Set (ℕ → W (n+1)) := {x | ∀ i, ∃ j : Fin (n+1), (x (sites i).1).val j = (sites i).2}
      have hE : MeasurableSet E := by
        let H : (ℕ → W (n+1)) → (Fin (m+1) → W (n+1)) := fun x i => x (sites i).1
        have hH : Measurable H := Measurable.of_eval (fun i => measurable_pi_apply (sites i).1)
        exact hH (Set.to_countable {y | ∀ i, ∃ j : Fin (n+1), (y i).val j = (sites i).2}).measurableSet
      rw [show {d | ∀ i, ∃ j : Fin (n+1), (coverRowPath n d (sites i).1).val j =
          (sites i).2} = coverRowPath n ⁻¹' E from rfl, measure_row_test (hB := hB) (hpath n) hE]
      simpa only [E, preimage, mem_ofPred_eq, discreteSymbol_steps,
        InfiniteArray.truncate, topRow, truncateRaw, Fin.val_last] using
        packedDiscrete_rowCorrelations_of_rowFDD a steps hadm h C I hCCI n hfdd m sites hinj hbound

end InhomogeneousModels
