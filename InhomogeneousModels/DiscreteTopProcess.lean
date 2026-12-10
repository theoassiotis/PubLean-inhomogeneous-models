module

public import InhomogeneousModels.DiscreteGibbsEvolution
public import InhomogeneousModels.DiscreteRowCorrelationsHistory
public import InhomogeneousModels.PackedBirthLaw
public import DetStructures.MarkovFunctions.Projection

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

private theorem packed_discrete_history_projection {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) (hlink : ∀ i, DiscreteTwoLevelLink a (steps i))
    {C I : Contour} {h n m : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (times : Fin (m + 1) → ℕ) (htimes : Monotone times) (hbound : ∀ i, times i ≤ h)
    (x : Fin (m + 1) → W (n + 1)) :
    (∑' b : Fin (m + 1) → Array (n + 1), if (fun i => topRow (b i)) = x then
      finiteHistoryWeight (arrayDiscrete a steps) (packed (n + 1)) times b else 0) =
    finiteHistoryWeight (fun s t => discreteRowTransitionReal a C steps s t) (packedRow (n + 1)) times x := by
  let timed : Fin (m + 2) → ℕ := Fin.cons 0 times
  let obs : Fin (m + 2) → W (n + 1) := Fin.cons (packedRow (n + 1)) x
  let P (i : Fin (m + 1)) := arrayDiscrete a steps (timed i.castSucc) (timed i.succ) (N := n + 1)
  let Q (i : Fin (m + 1)) :=
    discreteRowTransitionReal a C steps (timed i.castSucc) (timed i.succ) (n := n + 1)
  let L := arrayGibbsFibre a (n := n)
  have htimed (i : Fin (m + 1)) : timed i.castSucc ≤ timed i.succ := by
    induction i using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ i =>
      simp only [timed, Fin.castSucc_succ, Fin.cons_succ]
      exact htimes (Fin.castSucc_le_succ i)
  have htimed_bound (i : Fin (m + 1)) : timed i.succ ≤ h := hbound i
  have hP (i : Fin (m + 1)) (b : Array (n + 1)) :
      DetStructures.CountingProbability (P i b) :=
    DiscreteArrayProcess.arrayAdvance_countingProbability a steps hsteps (n + 1)
      (timed i.castSucc) (timed i.succ - timed i.castSucc) b
  have hinter (i : Fin (m + 1)) (v : W (n + 1)) (b : Array (n + 1)) :
      HasSum (fun q => L v q * P i q b) (Q i v (topRow b) * L (topRow b) b) :=
    discrete_gibbs_fibre_interval_hasSum hsteps hlink hCI (htimed i) (htimed_bound i) v b
  have hproj := DetStructures.MarkovFunctions.path_projection_link topRow L
    (arrayGibbsFibre_countingProbability a) (arrayGibbsFibre_support a)
    P Q hP hinter obs
  let F (b : Fin (m + 1 + 1) → Array (n + 1)) :=
    @ite ℝ ((fun i => topRow (b i)) = obs) (Classical.propDecidable _)
      (DetStructures.MarkovFunctions.pathWeight (L (obs 0)) P b) 0
  let push (b : Fin (m + 1) → Array (n + 1)) : Fin (m + 2) → Array (n + 1) :=
    Fin.cons (packed (n + 1)) b
  have hinj : Function.Injective push := by
    intro b c h
    funext i
    exact congrFun h i.succ
  have hsup : Function.support F ⊆ Set.range push := by
    intro b hb
    have he : b 0 = packed (n + 1) := by
      by_contra hn
      exact hb (by simp [F, L, obs, DetStructures.MarkovFunctions.pathWeight,
        arrayGibbsFibre_packed, delta, Ne.symm hn])
    refine ⟨(fun i => b i.succ), ?_⟩
    funext i
    induction i using Fin.cases with
    | zero => exact he.symm
    | succ _ => rfl
  have hmark (b : Fin (m + 1) → Array (n + 1)) :
      (fun i => topRow (push b i)) = obs ↔ (fun i => topRow (b i)) = x := by
    constructor
    · intro he
      funext i
      exact congrFun he i.succ
    · intro he
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun he i
  have hweight (b : Fin (m + 1) → Array (n + 1)) :
      DetStructures.MarkovFunctions.pathWeight (L (obs 0)) P (push b) =
        finiteHistoryWeight (arrayDiscrete a steps) (packed (n + 1)) times b := by
    unfold DetStructures.MarkovFunctions.pathWeight finiteHistoryWeight
    rw [Fin.prod_univ_succ]
    simp only [obs, L, P, timed, push, Fin.cons_zero, Fin.cons_succ,
      Fin.castSucc_zero, Fin.castSucc_succ, arrayGibbsFibre_packed, delta, ite_true, one_mul]
  have hprojF : (∑' b, F b) = ∏ j : Fin (m + 1), Q j (obs j.castSucc) (obs j.succ) := by
    convert hproj using 1
    congr 1
    funext b
    by_cases hb : (fun j => topRow (b j)) = obs <;> simp [F, hb]
  rw [← hinj.tsum_eq hsup] at hprojF
  have he (b : Fin (m + 1) → Array (n + 1)) : F (push b) =
      if (fun i => topRow (b i)) = x then
        finiteHistoryWeight (arrayDiscrete a steps) (packed (n + 1)) times b else 0 := by
    by_cases hb : (fun i => topRow (b i)) = x
    · simp [F, (hmark b).2 hb, hweight, hb]
    · simp [F, mt (hmark b).1 hb, hb]
  simp only [he] at hprojF
  rw [hprojF, Fin.prod_univ_succ]
  simp only [finiteHistoryWeight, Q, obs, timed, Fin.cons_zero,
    Fin.castSucc_zero, Fin.cons_succ, Fin.castSucc_succ]

/-- Proposition 6.1's top-row Markov law on the actual packed discrete path,
conditional exactly on the two-level couplings for the scheduled steps. -/
theorem packedDiscrete_row_fdd_of_twoLevel (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) (hlink : ∀ i, DiscreteTwoLevelLink a (steps i))
    (h : ℕ) (C I : Contour)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (n : ℕ) :
    DiscreteRowFDD a steps (DiscreteArrayProcess.packedDiscretePathMeasure a steps hsteps) h C n := by
  intro m times states htimes hbound
  let μ := DiscreteArrayProcess.packedDiscretePathMeasure a steps hsteps
  let b (ω : ℕ → InfiniteArray) (i : Fin (m + 1)) := (ω (times i)).truncate (n + 1)
  let S : Set (Fin (m + 1) → Array (n + 1)) := {x | (fun i => topRow (x i)) = states}
  have hb : Measurable b := Measurable.of_eval (fun i =>
    (measurable_truncate (n + 1)).comp (measurable_pi_apply (times i)))
  have hev : {ω : ℕ → InfiniteArray | ∀ i, topRow ((ω (times i)).truncate (n + 1)) = states i} =
      b ⁻¹' S := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, S, b, funext_iff]
  have hcone (x : Fin (m + 1) → Array (n + 1)) :
      (μ (b ⁻¹' {x})).toReal =
        finiteHistoryWeight (arrayDiscrete a steps) (packed (n + 1)) times x := by
    have hset : b ⁻¹' {x} = {ω : ℕ → InfiniteArray |
        ∀ i, (ω (times i)).truncate (n + 1) = x i} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, funext_iff, b]
    rw [hset]
    exact (DiscreteArrayProcess.packedDiscretePathMeasure_law a steps hsteps).2
      (n + 1) m times x htimes (Nat.zero_le _)
  change ((μ {ω | ∀ i, topRow ((ω (times i)).truncate (n + 1)) = states i}).toReal : ℂ) = _
  rw [hev, real_measure_preimage_eq_tsum μ hb S]
  simp only [hcone, S, mem_ofPred_eq]
  rw [packed_discrete_history_projection hsteps hlink hCI times htimes.monotone hbound states]
  simp only [finiteHistoryWeight, Complex.ofReal_mul, Complex.ofReal_prod]
  simp_rw [← rowTransition_eq_ofReal_discreteRowTransitionReal hsteps hCI
      (Nat.zero_le _) (hbound 0),
    ← rowTransition_eq_ofReal_discreteRowTransitionReal hsteps hCI
      (htimes.monotone (Fin.castSucc_le_succ _)) (hbound _)]

end InhomogeneousModels
