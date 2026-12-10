module

public import InhomogeneousModels.ContinuousArrayProcess
public import InhomogeneousModels.ContinuousArrayClock
public import InhomogeneousModels.ContinuousRows
public import InhomogeneousModels.RowDerivative
public import InhomogeneousModels.MeromorphicContour
public import InhomogeneousModels.ScalarCorrelationGeometry
public import DetStructures.Multilevel.Proposition222

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

theorem real_measure_preimage_eq_tsum {Ω B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → B} (hf : Measurable f) (s : Set B) :
    (μ (f ⁻¹' s)).toReal = ∑' b, if b ∈ s then (μ (f ⁻¹' {b})).toReal else 0 := by
  let A : B → Set Ω := fun b => if b ∈ s then f ⁻¹' {b} else ∅
  have hA : ∀ b, MeasurableSet (A b) := by
    intro b
    by_cases hb : b ∈ s <;> simp [A, hb, hf (measurableSet_singleton b)]
  have hd : Pairwise (fun x y => Disjoint (A x) (A y)) := by
    intro x y hxy
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp only [A, hx, hy, ite_true]
      exact (Set.disjoint_singleton.mpr hxy).preimage _
    · simp [A, hx, hy]
    · simp [A, hx, hy]
    · simp [A, hx, hy]
  have hU : f ⁻¹' s = ⋃ b, A b := by
    ext ω
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hs
      exact ⟨f ω, by simp [A, hs]⟩
    · rintro ⟨b, hb⟩
      by_cases hbs : b ∈ s
      · have he : f ω = b := by simpa [A, hbs] using hb
        exact he ▸ hbs
      · simp [A, hbs] at hb
  rw [hU, measure_iUnion hd hA, ENNReal.tsum_toReal_eq (fun b => measure_ne_top μ (A b))]
  apply tsum_congr
  intro b
  by_cases hb : b ∈ s <;> simp [A, hb]

private theorem fdd_delta_eq {B : Type*} (P : ℝ → B → B → ℝ) (x : B)
    {m : ℕ} (times : Fin (m + 1) → ℝ) (ys : Fin (m + 1) → B) :
    DetStructures.fdd P (DetStructures.delta x) times ys =
      P (times 0) x (ys 0) *
        ∏ j : Fin m, P (times j.succ - times j.castSucc) (ys j.castSucc) (ys j.succ) := by
  unfold DetStructures.fdd
  congr 1
  rw [tsum_eq_single x]
  · simp [DetStructures.delta]
  · intro y hy
    simp [DetStructures.delta, Ne.symm hy]

private theorem packedFamily_toReal (N : ℕ) :
    (fun b => (DetStructures.ArrayPath.packedFamily N b).toReal) =
      DetStructures.delta (DetStructures.packed N) := by
  funext b
  by_cases h : b = DetStructures.packed N <;>
    simp [DetStructures.ArrayPath.packedFamily, PMF.pure_apply, DetStructures.delta, h, eq_comm]

private theorem packedChamberPMF_toReal (n : ℕ) :
    (fun b => (PMF.pure (DetStructures.packedChamber n) b).toReal) =
      DetStructures.delta (DetStructures.packedChamber n) := by
  funext b
  by_cases h : b = DetStructures.packedChamber n <;>
    simp [PMF.pure_apply, DetStructures.delta, h, eq_comm]

private theorem top_continuousPathToArray (ω : DetStructures.ArrayPath.Space)
    (t : ℝ≥0) (N : ℕ) :
    (topRow ((continuousPathToArray ω t).truncate (N + 1))).val =
      DetStructures.top (DetStructures.restrict (N + 1) (DetStructures.ArrayPath.eval t ω)) := by
  funext i
  have hi : i.val < N + 1 := i.isLt
  simp only [topRow, InfiniteArray.truncate, truncateRaw, continuousPathToArray,
    DetStructures.top, DetStructures.row, DetStructures.entry, DetStructures.restrict,
    Fin.val_last, Nat.lt_succ_self, hi, ↓reduceDIte]

private theorem top_cylinder_measurable (N m : ℕ) (times : Fin (m + 1) → ℝ≥0)
    (states : Fin (m + 1) → W (N + 1)) :
    MeasurableSet {z : ℝ≥0 → InfiniteArray |
      ∀ j, topRow ((z (times j)).truncate (N + 1)) = states j} := by
  rw [show {z : ℝ≥0 → InfiniteArray | ∀ j, topRow ((z (times j)).truncate (N + 1)) = states j} =
    ⋂ j : Fin (m + 1), {z : ℝ≥0 → InfiniteArray |
      topRow ((z (times j)).truncate (N + 1)) = states j} from by ext z; simp]
  apply MeasurableSet.iInter
  intro j
  have htrunc : Measurable (fun z : InfiniteArray => z.truncate (N + 1)) :=
    (comap_measurable _).mono (le_iSup
      (fun M : ℕ => MeasurableSpace.comap (fun z : InfiniteArray => z.truncate M) ⊤) (N + 1)) le_rfl
  let s : Set (Array (N + 1)) := {x | topRow x = states j}
  exact (htrunc.comp (measurable_pi_apply (times j))) (show MeasurableSet s from trivial)

                                                                           
                                                                          
theorem packedContinuous_top_fdd (a : Rates) (N m : ℕ) (times : Fin (m + 1) → ℝ≥0)
    (htimes : Monotone times) (x : Fin (m + 1) → W (N + 1)) :
    ((packedContinuousPathMeasure a) {z |
      ∀ j, topRow ((z (times j)).truncate (N + 1)) = x j}).toReal =
        finiteHistoryWeight
          (fun s t : ℝ≥0 => DetStructures.chamberKM a.toDetEnvironment (N + 1) ((t : ℝ) - s))
          (packedRow (N + 1)) times x := by
  let E := a.toDetEnvironment
  let μ := DetStructures.ArrayPath.packedProcessMeasure E
  let obs : DetStructures.ArrayPath.Space → Fin (m + 1) → DetStructures.State (N + 1) :=
    fun ω j => DetStructures.restrict (N + 1) (DetStructures.ArrayPath.eval (times j) ω)
  let S : Set (Fin (m + 1) → DetStructures.State (N + 1)) :=
    {b | (fun j => DetStructures.top (b j)) = fun j => (x j).val}
  have hobs : Measurable obs := Measurable.of_eval
    (fun j => DetStructures.ArrayPath.measurable_finite_eval (N + 1) (times j))
  have hpre : continuousPathToArray ⁻¹'
      {z | ∀ j, topRow ((z (times j)).truncate (N + 1)) = x j} = obs ⁻¹' S := by
    ext ω
    change (∀ j, topRow ((continuousPathToArray ω (times j)).truncate (N + 1)) = x j) ↔
      (fun j => DetStructures.top (obs ω j)) = fun j => (x j).val
    rw [funext_iff]
    apply forall_congr'
    intro j
    rw [← top_continuousPathToArray ω (times j) N]
    exact Subtype.ext_iff
  have hfdd_nonneg (b : Fin (m + 1) → DetStructures.State (N + 1)) :
      0 ≤ DetStructures.fdd (DetStructures.pushBlock E (N + 1))
        (DetStructures.delta (DetStructures.packed (N + 1))) (fun j => (times j : ℝ)) b := by
    rw [fdd_delta_eq]
    apply mul_nonneg
    · exact (DetStructures.pushBlock_countingProbability E (N + 1) _ (times 0).property _).1 _
    · refine Finset.prod_nonneg fun j _ => ?_
      exact (DetStructures.pushBlock_countingProbability E (N + 1) _
        (sub_nonneg.mpr (htimes (Fin.castSucc_lt_succ (i := j)).le)) _).1 _
  have hatom (b : Fin (m + 1) → DetStructures.State (N + 1)) :
      (μ (obs ⁻¹' {b})).toReal =
        DetStructures.fdd (DetStructures.pushBlock E (N + 1))
          (DetStructures.delta (DetStructures.packed (N + 1))) (fun j => (times j : ℝ)) b := by
    have h := (DetStructures.ArrayPath.packedProcess_processLaw E).2 (N + 1) m times htimes b
    change μ (obs ⁻¹' {b}) = _ at h
    rw [h, packedFamily_toReal, ENNReal.toReal_ofReal (hfdd_nonneg b)]
  have htop := DetStructures.Multilevel.Evolution.top_fdd
    DetStructures.Multilevel.arrayFibre_pushBlock_hasSum E N
    (PMF.pure (DetStructures.packedChamber (N + 1))) m (fun j => (times j : ℝ))
    (fun j => (times j).property)
    (fun _ _ hij => htimes hij) x
  rw [DetStructures.rowDensity_pure, packedChamberPMF_toReal] at htop
  simp only [DetStructures.packedChamber] at htop
  rw [DetStructures.gibbs_packed] at htop
  unfold packedContinuousPathMeasure
  rw [Measure.map_apply continuousPathToArray_measurable (top_cylinder_measurable N m times x), hpre,
    real_measure_preimage_eq_tsum μ hobs]
  simp_rw [hatom]
  change _ = _
  rw [show (∑' b, if b ∈ S then
      DetStructures.fdd (DetStructures.pushBlock E (N + 1))
        (DetStructures.delta (DetStructures.packed (N + 1))) (fun j => (times j : ℝ)) b else 0) =
    DetStructures.fdd (DetStructures.chamberKM E (N + 1))
      (DetStructures.delta (DetStructures.packedChamber (N + 1))) (fun j => (times j : ℝ)) x from htop,
    fdd_delta_eq]
  simp only [finiteHistoryWeight, NNReal.coe_zero, sub_zero, E, DetStructures.packedChamber, packedRow]

/-- Entire scalar symbols may be evaluated on any pair of contours enclosing
the rates. This form needs no half-plane condition on either contour's interior. -/
theorem toeplitz_contour_eq_of_entire_rates (a : Rates) (C D : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside)
    (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (x y : ℕ) : toeplitz a C f x y = toeplitz a D f x y := by
  unfold toeplitz
  congr 1
  let c : ℂ := ∏ k ∈ Finset.range (y + 1), -(a.atSite k : ℂ)
  have heq (z : ℂ) : p a x z / p a (y + 1) z * f z =
      c * ((p a x z * f z) * inverseProduct (ratePoles a (y + 1)) z) := by
    unfold c
    rw [div_eq_mul_inv, p_inv_eq_inverseProduct]
    ring
  simp_rw [heq, Contour.integral_const_mul]
  congr 1
  apply C.integral_mul_inverseProduct_eq_of_entire D (ratePoles a (y + 1))
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
    exact ⟨(hC k).1, (hD k).1⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
    exact (hC k).2.trans (hD k).2.symm
  · exact (differentiable_p a x).mul hf

/-- The continuous row kernel (12) agrees with the checked stochastic chamber
semigroup on every contour enclosing the spatial rates, in particular Figure 4. -/
theorem detChamberKM_eq_rowTransition_of_rates_inside (a : Rates) (C : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (t : ℝ≥0) {n : ℕ} (x y : W n) :
    (DetStructures.chamberKM a.toDetEnvironment n t x y : ℂ) =
      rowTransition a C (birthSymbol t) x y := by
  obtain ⟨D, r, hD, hzero, hr, hr', hdist⟩ := exists_newtonContour_at_zero a 1 (by norm_num)
  rw [rowTransition_eq_rowHKernel, detChamberKM_eq_rowHKernel (by norm_num) hD]
  unfold rowHKernel rowMinor
  congr 1
  congr 1
  funext i j
  exact (toeplitz_contour_eq_of_entire_rates a C D hC hD.2
    (differentiable_birthSymbol t) _ _).symm

theorem rowTransition_continuous_eq_detChamber (a : Rates) (C : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (s t : ℝ≥0) (hst : s ≤ t)
    {n : ℕ} (x y : W n) :
    rowTransition a C (continuousSymbol s t) x y =
      (DetStructures.chamberKM a.toDetEnvironment n ((t : ℝ) - s) x y : ℂ) := by
  let dt : ℝ≥0 := ⟨(t : ℝ) - s, sub_nonneg.mpr (by exact_mod_cast hst)⟩
  exact (detChamberKM_eq_rowTransition_of_rates_inside a C hC dt x y).symm

/-- The stochastic-kernel assertion of Theorem 2.14 for continuous times and
every permitted outer contour. -/
theorem continuous_rowTransition_stochastic (a : Rates) (C : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (s t : ℝ≥0) (hst : s ≤ t) (n : ℕ) :
    Stochastic (fun x y : W n => rowTransition a C (continuousSymbol s t) x y) := by
  have htime : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
  have hs := DetStructures.chamberKM_stochasticSemigroup a.toDetEnvironment n
  intro x
  constructor
  · intro y
    dsimp only
    rw [rowTransition_continuous_eq_detChamber a C hC s t hst]
    exact ⟨by simp, by simpa using hs.1 _ htime x y⟩
  · have hsum := (hs.2.1 _ htime x).1.hasSum
    rw [(hs.2.1 _ htime x).2] at hsum
    simpa only [rowTransition_continuous_eq_detChamber a C hC s t hst, Complex.ofReal_re] using hsum

                                                                       
                                                    
theorem packedContinuous_row_fdd (a : Rates) (C : Contour)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (N m : ℕ)
    (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (x : Fin (m + 1) → W (N + 1)) :
    (((packedContinuousPathMeasure a) {z |
      ∀ j, topRow ((z (times j)).truncate (N + 1)) = x j}).toReal : ℂ) =
        finiteHistoryWeight (fun s t => rowTransition a C (continuousSymbol s t))
          (packedRow (N + 1)) times x := by
  have h := congrArg (fun z : ℝ => (z : ℂ)) (packedContinuous_top_fdd a N m times htimes x)
  rw [h]
  simp only [finiteHistoryWeight, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [rowTransition_continuous_eq_detChamber a C hC 0 (times 0) (by exact zero_le)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [rowTransition_continuous_eq_detChamber a C hC _ _
    (htimes (Fin.castSucc_lt_succ (i := j)).le)]

/-- The path-law, stochasticity and finite-dimensional Markov portions of
Theorem 2.14, for every Figure 4 contour pair on every finite horizon. -/
theorem theorem214Continuous_markov (a : Rates) :
    PackedArrayPathLaw (fun N => arrayContinuous N a) (packedContinuousPathMeasure a) ∧
      (∃ outer inner, CorrelationContours a outer inner ∅ ∅) ∧
      ∀ (horizon : ℝ≥0) (outer inner : Contour), CorrelationContours a outer inner ∅ ∅ →
        ∀ N : ℕ, (∀ x : W (N + 1), derivativeDet a x ≠ 0) ∧
          (∀ s t, 0 ≤ s → s ≤ t → t ≤ horizon →
            Stochastic (fun x y : W (N + 1) => rowTransition a outer (continuousSymbol s t) x y)) ∧
          (∀ (m : ℕ) (times : Fin (m + 1) → ℝ≥0) (states : Fin (m + 1) → W (N + 1)),
            StrictMono times → 0 ≤ times 0 → (∀ i, times i ≤ horizon) →
              (((packedContinuousPathMeasure a) {z |
                ∀ i, topRow ((z (times i)).truncate (N + 1)) = states i}).toReal : ℂ) =
                finiteHistoryWeight (fun s t => rowTransition a outer (continuousSymbol s t))
                  (packedRow (N + 1)) times states) := by
  refine ⟨packedArrayBirthPathLaw_of_clock a (arrayBirth_eq_pushBlock a), ?_, ?_⟩
  · exact exists_correlationContours a ∅ ∅ finite_empty finite_empty (by simp) (by simp)
  · intro horizon outer inner hcontours N
    refine ⟨fun x => derivativeDet_ne_zero a x, ?_, ?_⟩
    · intro s t hs hst ht
      exact continuous_rowTransition_stochastic a outer hcontours.1 s t hst (N + 1)
    · intro m times states htimes hzero hbound
      exact packedContinuous_row_fdd a outer hcontours.1 N m times htimes.monotone states

end InhomogeneousModels
