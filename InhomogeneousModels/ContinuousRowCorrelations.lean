module

public import InhomogeneousModels.ContinuousHistoryFiniteWeight
public import InhomogeneousModels.ContinuousTestReduction
public import InhomogeneousModels.ContinuousFiniteSpectralLimit
public import InhomogeneousModels.RowSpectralKernel
public import InhomogeneousModels.ScalarGeometry

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

open FiniteRowEynardMehta

/-- The continuous form of (13) can be evaluated on any Figure 4 contour pair. -/
theorem rowKernel_continuous_contour_eq {a : Rates} {C I D J : Contour}
    (hCI : CorrelationContours a C I ∅ ∅) (hDJ : CorrelationContours a D J ∅ ∅)
    (n : ℕ) (s t : ℝ≥0) (x y : ℕ) :
    rowKernel a C I continuousSymbol n (s, x) (t, y) =
      rowKernel a D J continuousSymbol n (s, x) (t, y) := by
  rw [rowKernel_continuous_eq_spectral hCI, rowKernel_continuous_eq_spectral hDJ]
  have htoe := toeplitz_contour_eq_of_entire_rates a C D hCI.1 hDJ.1
    (differentiable_birthSymbol ((t : ℝ) - s)) x y
  have hphi (j : ℕ) : rowPhi a C t j y = rowPhi a D t j y :=
    toeplitz_contour_eq_of_entire_rates a C D hCI.1 hDJ.1
      ((differentiable_id.pow j).mul (differentiable_birthSymbol t)) 0 y
  have hpsi (j : ℕ) : rowPsi a I s j x = rowPsi a J s j x :=
    rowPsi_contour_eq a I J hCI.2.2.1 hDJ.2.2.1 s j x
  simp only [htoe, hphi, hpsi]

private theorem chronological_term {a : Rates} {R : ℝ} {C : Contour} {m k : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (sites : Fin k → Fin (m + 1) × ℕ)
    (hsites : Function.Injective (fun i => (times (sites i).1, (sites i).2)))
    (i j : Fin k) :
    (if (sites i).1 < (sites j).1 then
      -toeplitz a C (birthSymbol ((times (sites j).1 : ℝ) - times (sites i).1))
        (sites i).2 (sites j).2 else 0) =
    -(if times (sites i).1 < times (sites j).1 then
      toeplitz a C (birthSymbol ((times (sites j).1 : ℝ) - times (sites i).1))
        (sites i).2 (sites j).2 else 0) := by
  by_cases hij : (sites i).1 < (sites j).1
  · have hle := htimes hij.le
    rcases hle.lt_or_eq with ht | ht
    · simp only [hij, ht, ite_true]
    · have hne : (sites i).2 ≠ (sites j).2 := by
        intro he
        have h := hsites (Prod.ext ht he)
        exact hij.ne (congrArg (fun l => (sites l).1) h)
      have hz : toeplitz a C (birthSymbol 0) (sites i).2 (sites j).2 = 0 := by
        have h := lemma314 a R C (a.spread_nonneg.trans_lt hR) hC 0 (sites i).2 (sites j).2
        simpa only [NNReal.coe_zero, birthMass_zero, delta, ite_eq_right hne, Complex.ofReal_zero] using h
      simp only [hij, ite_true, ht, lt_self_iff_false, ite_false, sub_self, hz, neg_zero]
  · have ht := not_lt_of_ge (htimes (le_of_not_gt hij))
    simp only [ite_eq_right hij, ite_eq_right ht, neg_zero]

private theorem continuous_orderedTest_on_rateContour {a : Rates} {R : ℝ} {C I : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hCI : CorrelationContours a C I ∅ ∅)
    (n m k : ℕ) (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (sites : Fin k → Fin (m + 1) × ℕ)
    (hsites : Function.Injective (fun i => (times (sites i).1, (sites i).2))) :
    (((packedContinuousPathMeasure a) {ω | ∀ i, ∃ j : Fin (n + 1),
      (ω (times (sites i).1)).data n j = (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j : Fin k => rowKernel a C I continuousSymbol (n + 1)
        (times (sites i).1, (sites i).2) (times (sites j).1, (sites j).2)) := by
  let b := Finset.univ.sup (fun i : Fin k => (sites i).2) + 1
  have hb (i : Fin k) : (sites i).2 < b :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin k => (sites i).2) (Finset.mem_univ i))
  let boxes (B : ℕ) (i : Fin k) := siteInBox b B (sites i) (hb i)
  have hboxes (B : ℕ) : Function.Injective (boxes B) := by
    intro i j h
    apply hsites
    exact Prod.ext (congrArg (fun z => times z.1) h) (congrArg (fun z => z.2.val) h)
  let test (h : RowHistory n m) := ∀ i : Fin k, ∃ j : Fin (n + 1),
    (h (sites i).1).val j = (sites i).2
  have htest (B : ℕ) (h : FiniteRowHistory n m (B + b)) :
      test (liftFiniteHistory h) ↔ ∀ i, ∃ j, (h (boxes B i).1).val j = (boxes B i).2 := by
    change (∀ i : Fin k, ∃ j : Fin (n + 1), ((h (sites i).1).val j).val = (sites i).2) ↔
      ∀ i : Fin k, ∃ j : Fin (n + 1), (h (sites i).1).val j = (boxes B i).2
    constructor
    · intro hv i
      obtain ⟨j, hj⟩ := hv i
      exact ⟨j, Fin.ext hj⟩
    · intro hv i
      obtain ⟨j, hj⟩ := hv i
      exact ⟨j, congrArg Fin.val hj⟩
  let τ := observationTime times
  let A (B : ℕ) := rowInitial a C τ (n + 1) B
  let T (B : ℕ) := rowTransfer a C τ B
  let F (B : ℕ) := rowFinal a I τ (n + 1) m B
  let K (B : ℕ) : Matrix (Fin k) (Fin k) ℂ := fun i j =>
    kernel m (A (B+b)) (T (B+b)) (F (B+b)) (boxes B i) (boxes B j)
  let limitKernel : Matrix (Fin k) (Fin k) ℂ := fun i j => rowKernel a C I continuousSymbol (n + 1)
    (times (sites i).1, (sites i).2) (times (sites j).1, (sites j).2)
  have hKt : Tendsto K atTop (𝓝 limitKernel) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := rowFinite_kernel_tendsto hR hC hCI.2.2.1 τ (n+1) m b
      (sites i) (sites j) (hb i) (hb j)
    change Tendsto (fun B => K B i j) atTop (𝓝 _)
    have he : limitKernel i j = _ := rowKernel_continuous_eq_spectral hCI (n+1)
      (times (sites i).1) (times (sites j).1) (sites i).2 (sites j).2
    rw [he]
    simpa only [τ, observationTime_fin, chronological_term hR hC times htimes sites hsites] using h
  have hdet := continuous_id.matrix_det.continuousAt.tendsto.comp hKt
  have hweights := (rowFinite_tested_normalized_tendsto hC.2 hCI.2.2.1 times htimes test).comp
    (tendsto_add_atTop_nat b)
  have hZ := (tendsto_add_atTop_nat b).eventually
    (rowFinite_gram_eventually_ne_zero hC.2 hCI.2.2.1 (n := n) times htimes)
  apply tendsto_nhds_unique _ hdet
  refine hweights.congr' ?_
  filter_upwards [hZ] with B hB
  simp only [Function.comp_apply, id_eq]
  simp only [htest]
  exact FiniteRowEynardMehta.correlations m (A (B+b)) (T (B+b)) (F (B+b)) hB (boxes B) (hboxes B)

/-- The continuous correlations at any finite list of chronologically ordered
observations, with every Figure 4 contour pair and every injective site test. -/
theorem continuous_orderedTest (a : Rates) (n : ℕ) (C I : Contour)
    (hCI : CorrelationContours a C I ∅ ∅)
    (m k : ℕ) (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (sites : Fin k → Fin (m + 1) × ℕ)
    (hsites : Function.Injective (fun i => (times (sites i).1, (sites i).2))) :
    (((packedContinuousPathMeasure a) {ω | ∀ i, ∃ j : Fin (n + 1),
      (ω (times (sites i).1)).data n j = (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j : Fin k => rowKernel a C I continuousSymbol (n + 1)
        (times (sites i).1, (sites i).2) (times (sites j).1, (sites j).2)) := by
  have hA : 0 < a.upper := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have hRad : 0 < a.upper + 1 := by linarith
  let D := circleContour 0 (a.upper + 1) hRad
  let J := circleContour 0 1 (by norm_num)
  have hDJ : CorrelationContours a D J ∅ ∅ :=
    correlationContours_zero_circles a (by linarith) (by norm_num) (by linarith)
  have hR : a.spread < a.upper + 2 := by
    unfold Rates.spread
    linarith [show 0 < a.lower from a.lowerPositive]
  have hD : RateContour a (a.upper + 2) D := by
    apply circleContour_rateContour a _ 0 _ hRad (by linarith)
    intro x
    rw [sub_zero, abs_of_pos (a.atSite_pos x)]
    linarith [a.le_upper x]
  rw [continuous_orderedTest_on_rateContour hR hD hDJ n m k times htimes sites hsites]
  congr 1
  funext i j
  exact (rowKernel_continuous_contour_eq hCI hDJ (n+1) _ _ _ _).symm

/-- The continuous-time part of Theorem 2.14, including the extended
correlation kernel at arbitrary observation times. -/
theorem theorem214Continuous : Theorem214Continuous :=
  theorem214Continuous_of_orderedTest continuous_orderedTest

end InhomogeneousModels
