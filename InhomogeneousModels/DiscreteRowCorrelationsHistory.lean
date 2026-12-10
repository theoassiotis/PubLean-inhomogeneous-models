module

public import InhomogeneousModels.DiscreteRowCorrelationsFinite
public import InhomogeneousModels.ContinuousHistoryFiniteWeight
public import InhomogeneousModels.DiscreteArrayProcess

/-! Countable history atoms and the finite spatial cutoff for the discrete
Theorem 2.14 calculation. The sole dynamical premise is the literal row FDD. -/
@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

/-- A generic measure identity: sum the atoms of a countable measurable
observation, retaining any desired test on its value. -/
theorem observation_test_hasSum {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (read : Ω → S) (hread : Measurable read) (test : S → Prop) :
    HasSum (fun x => if test x then (μ {ω | read ω = x}).toReal else 0)
      (μ {ω | test (read ω)}).toReal := by
  let ν := μ.map read
  let A : Set S := {x | test x}
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  have hm : μ {ω | test (read ω)} = ∑' x, if test x then μ {ω | read ω = x} else 0 := by
    calc
      _ = ν A := (Measure.map_apply hread hA).symm
      _ = ∑' x, A.indicator (fun x => ν {x}) x :=
        (Measure.tsum_indicator_apply_singleton ν A hA).symm
      _ = _ := by
        apply tsum_congr
        intro x
        by_cases hx : test x
        · simp only [Set.indicator_of_mem (show x ∈ A from hx), ite_eq_left hx, ν,
            Measure.map_apply hread (measurableSet_singleton x)]
          congr 1
        · simp [A, hx]
  have hs := ENNReal.hasSum_toReal (f := fun x => if test x then μ {ω | read ω = x} else 0) (by
    rw [← hm]; exact measure_ne_top μ _)
  rw [← ENNReal.tsum_toReal_eq (fun x => by split_ifs <;> simp [measure_ne_top μ _]), ← hm] at hs
  simpa only [apply_ite ENNReal.toReal, ENNReal.toReal_zero] using hs

def discreteReadRowHistory (n m : ℕ) (times : Fin (m+1) → ℕ)
    (ω : ℕ → InfiniteArray) : RowHistory n m :=
  fun r => topRow ((ω (times r)).truncate (n+1))

theorem measurable_discreteReadRowHistory (n m : ℕ) (times : Fin (m+1) → ℕ) :
    Measurable (discreteReadRowHistory n m times) := by
  apply Measurable.of_eval
  intro r
  exact (measurable_of_countable topRow).comp
    ((measurable_truncate (n+1)).comp (measurable_pi_apply (times r)))

/-- The exact dynamical input expected from the row Markov calculation.
No determinant history law or spectral conclusion is assumed here. -/
def DiscreteRowFDD (a : Rates) (steps : ℕ → DiscreteStep)
    (μ : Measure (ℕ → InfiniteArray)) (horizon : ℕ) (C : Contour) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (times : Fin (m+1) → ℕ) (states : RowHistory n m), StrictMono times →
    (∀ r, times r ≤ horizon) →
    ((μ {ω | ∀ r, topRow ((ω (times r)).truncate (n+1)) = states r}).toReal : ℂ) =
      finiteHistoryWeight (fun s t => rowTransition a C (discreteSymbol steps s t))
        (packedRow (n+1)) times states

def discreteHistoryDetWeight (a : Rates) (C I : Contour) (steps : ℕ → DiscreteStep)
    {n m : ℕ} (times : Fin (m+1) → ℕ) (x : RowHistory n m) : ℂ :=
  (Matrix.of (fun i j : Fin (n+1) => discreteRowPhi a C steps (times 0) i.val ((x 0).val j))).det *
    (∏ r : Fin m, rowMinor a C (discreteSymbol steps (times r.castSucc) (times r.succ))
      (x r.castSucc) (x r.succ)) *
    (Matrix.of (fun i j : Fin (n+1) => discreteRowPsi a I steps (times (Fin.last m)) i.val
      ((x (Fin.last m)).val j))).det

/-- Proposition 7.11 turns the actual row atoms into their endpoint-chain
weights. The probability law remains the original, unconditioned measure. -/
theorem discreteHistory_atom_eq_detWeight {a : Rates} {steps : ℕ → DiscreteStep}
    {μ : Measure (ℕ → InfiniteArray)} {h : ℕ} {C I : Contour} {n : ℕ}
    (hFDD : DiscreteRowFDD a steps μ h C n)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    {m : ℕ} (times : Fin (m+1) → ℕ) (htimes : StrictMono times) (hbound : ∀ r, times r ≤ h)
    (x : RowHistory n m) :
    ((μ {ω | discreteReadRowHistory n m times ω = x}).toReal : ℂ) =
      discreteHistoryDetWeight a C I steps times x := by
  rw [show {ω | discreteReadRowHistory n m times ω = x} =
      {ω | ∀ r, topRow ((ω (times r)).truncate (n+1)) = x r} from by
    ext ω; simp only [mem_ofPred_eq, discreteReadRowHistory, funext_iff]]
  exact (hFDD m times x htimes hbound).trans (proposition711_discrete_history hCI times hbound x)

/-- The spatially truncated determinant sums converge to the full tested
probability. This is a countable-atom cutoff, not a finite-box conditioning. -/
theorem discreteHistory_det_cutoff_tendsto {a : Rates} {steps : ℕ → DiscreteStep}
    {μ : Measure (ℕ → InfiniteArray)} [IsFiniteMeasure μ] {h : ℕ} {C I : Contour} {n : ℕ}
    (hFDD : DiscreteRowFDD a steps μ h C n)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    {m : ℕ} (times : Fin (m+1) → ℕ) (htimes : StrictMono times) (hbound : ∀ r, times r ≤ h)
    (test : RowHistory n m → Prop) :
    Tendsto (fun B => ∑ x : FiniteRowHistory n m B, if test (liftFiniteHistory x) then
      discreteHistoryDetWeight a C I steps times (liftFiniteHistory x) else 0) atTop
      (𝓝 ((μ {ω | test (discreteReadRowHistory n m times ω)}).toReal : ℂ)) := by
  have hs := Complex.ofRealCLM.hasSum (observation_test_hasSum μ _
    (measurable_discreteReadRowHistory n m times) test)
  simp only [Complex.ofRealCLM_apply] at hs
  have he : HasSum (fun x : RowHistory n m => if test x then
      discreteHistoryDetWeight a C I steps times x else 0)
      ((μ {ω | test (discreteReadRowHistory n m times ω)}).toReal : ℂ) := by
    convert hs using 1
    funext x
    by_cases hx : test x
    · simp only [ite_eq_left hx,
        discreteHistory_atom_eq_detWeight hFDD hCI times htimes hbound]
    · simp only [ite_eq_right hx, Complex.ofReal_zero]
  simpa only [Function.comp_def, sum_historyBox] using he.comp (historyBox_tendsto n m)

namespace FiniteRowEynardMehta

/-- The terminal endpoint determinant is transposed when matching the finite
Eynard–Mehta data with Proposition 7.11. -/
theorem discreteWeight_eq_historyDetWeight (a : Rates) (C I : Contour) (steps : ℕ → DiscreteStep)
    {n m B : ℕ} (times : Fin (m+1) → ℕ) (x : FiniteRowHistory n m B) :
    weight (discreteInitial a C steps (discreteObservationTime times) (n+1) B)
      (discreteTransfer a C steps (discreteObservationTime times) B)
      (discreteFinal a I steps (discreteObservationTime times) (n+1) m B) x =
      discreteHistoryDetWeight a C I steps times (liftFiniteHistory x) := by
  rw [weight, prefixWeight_eq_product]
  unfold discreteHistoryDetWeight
  have hi : ((discreteInitial a C steps (discreteObservationTime times) (n+1) B).submatrix
      id (x 0).val).det = (Matrix.of (fun i j : Fin (n+1) =>
        discreteRowPhi a C steps (times 0) i.val ((liftFiniteHistory x 0).val j))).det := rfl
  have hf : ((discreteFinal a I steps (discreteObservationTime times) (n+1) m B).submatrix
      (x (Fin.last m)).val id).det = (Matrix.of (fun i j : Fin (n+1) =>
        discreteRowPsi a I steps (times (Fin.last m)) i.val
          ((liftFiniteHistory x (Fin.last m)).val j))).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    change discreteRowPsi a I steps (discreteObservationTime times m) i.val (((x (Fin.last m)).val j).val) = _
    rw [show discreteObservationTime times m = times (Fin.last m) from
      discreteObservationTime_fin times (Fin.last m)]
    rfl
  rw [hi,hf]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  unfold rowMinor
  congr 1
  ext i j
  change toeplitz a C (discreteSymbol steps
    (discreteObservationTime times (r.val+1-1)) (discreteObservationTime times (r.val+1)))
      (((x r.castSucc).val i).val) (((x r.succ).val j).val) = _
  rw [show r.val+1-1 = r.val by omega,
    show discreteObservationTime times r.val = times r.castSucc from discreteObservationTime_fin times r.castSucc,
    show discreteObservationTime times (r.val+1) = times r.succ from discreteObservationTime_fin times r.succ]
  rfl


/-- The finite Eynard–Mehta normalized test converges to the actual event
probability, using its actual finite Gram determinant as partition. -/
theorem discreteFinite_tested_normalized_tendsto {a : Rates} {steps : ℕ → DiscreteStep}
    {μ : Measure (ℕ → InfiniteArray)} [IsFiniteMeasure μ] {h : ℕ} {C I : Contour}
    {R : ℝ} {n m : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hFDD : DiscreteRowFDD a steps μ h C n)
    (times : Fin (m+1) → ℕ) (htimes : StrictMono times) (hbound : ∀ r, times r ≤ h)
    (test : RowHistory n m → Prop) :
    Tendsto (fun B => ∑ x : FiniteRowHistory n m B, if test (liftFiniteHistory x) then
      weight (discreteInitial a C steps (discreteObservationTime times) (n+1) B)
        (discreteTransfer a C steps (discreteObservationTime times) B)
        (discreteFinal a I steps (discreteObservationTime times) (n+1) m B) x /
      (forward (discreteInitial a C steps (discreteObservationTime times) (n+1) B)
        (discreteTransfer a C steps (discreteObservationTime times) B) m *
        discreteFinal a I steps (discreteObservationTime times) (n+1) m B).det else 0)
      atTop (𝓝 ((μ {ω | test (discreteReadRowHistory n m times ω)}).toReal : ℂ)) := by
  have hnum := discreteHistory_det_cutoff_tendsto hFDD hCI times htimes hbound test
  have hden := discreteFinite_gram_det_tendsto_one hR hC hsteps hgeom hCI
    (discreteObservationTime times) (discreteObservationTime_monotone times htimes.monotone)
    (fun k => hbound _) (n+1) m
  have hlim := hnum.div hden (by norm_num : (1 : ℂ) ≠ 0)
  simp only [div_one] at hlim
  convert hlim using 1
  funext B
  simp only [Pi.div_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : test (liftFiniteHistory x)
  · rw [ite_eq_left hx, ite_eq_left hx, discreteWeight_eq_historyDetWeight]
  · rw [ite_eq_right hx, ite_eq_right hx, zero_div]

end FiniteRowEynardMehta
end InhomogeneousModels
