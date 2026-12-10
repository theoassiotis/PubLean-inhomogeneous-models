module

public import InhomogeneousModels.RowHistory
public import InhomogeneousModels.PackedBirthLaw
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

abbrev RowHistory (n m : ℕ) := Fin (m + 1) → W (n + 1)
abbrev FiniteRowHistory (n m B : ℕ) :=
  Fin (m + 1) → DetStructures.KM.FiniteCauchyBinet.Increasing (n + 1) B

def liftFiniteHistory {n m B : ℕ} (x : FiniteRowHistory n m B) : RowHistory n m :=
  fun r => liftFiniteRow (x r)

theorem liftFiniteHistory_injective {n m B : ℕ} :
    Function.Injective (@liftFiniteHistory n m B) := by
  intro x y h
  funext r
  exact liftFiniteRow_injective (congrFun h r)

/-- All observed rows, in their original order, lie in the finite spatial box. -/
def historyBox (n m B : ℕ) : Finset (RowHistory n m) :=
  Finset.univ.image (@liftFiniteHistory n m B)

@[simp] theorem mem_historyBox {n m B : ℕ} (x : RowHistory n m) :
    x ∈ historyBox n m B ↔ ∀ r i, (x r).val i < B := by
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact fun r i => ((y r).val i).isLt
  · intro h
    let y : FiniteRowHistory n m B := fun r =>
      ⟨fun i => ⟨(x r).val i,h r i⟩,fun _ _ hij => (x r).property hij⟩
    exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,funext (fun _ => Subtype.ext rfl)⟩

theorem historyBox_tendsto (n m : ℕ) : Tendsto (historyBox n m) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro A B hAB x hx
    exact (mem_historyBox x).mpr (fun r i => ((mem_historyBox x).mp hx r i).trans_le hAB)
  · intro x
    refine ⟨(∑ r, ∑ i, (x r).val i) + 1,(mem_historyBox x).mpr (fun r i => ?_)⟩
    have hi : (x r).val i ≤ ∑ j, (x r).val j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hr : (∑ i, (x r).val i) ≤ ∑ s, ∑ i, (x s).val i :=
      Finset.single_le_sum (f := fun s : Fin (m + 1) => ∑ i, (x s).val i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    exact Nat.lt_succ_of_le (hi.trans hr)

theorem sum_historyBox {n m B : ℕ} {V : Type*} [AddCommMonoid V]
    (f : RowHistory n m → V) :
    (∑ x ∈ historyBox n m B, f x) = ∑ x : FiniteRowHistory n m B, f (liftFiniteHistory x) :=
  Finset.sum_image (fun _ _ _ _ h => liftFiniteHistory_injective h)

def readRowHistory (n m : ℕ) (times : Fin (m + 1) → ℝ≥0)
    (ω : ℝ≥0 → InfiniteArray) : RowHistory n m :=
  fun r => topRow ((ω (times r)).truncate (n + 1))

theorem rowHistoryAtom_measurable (n m : ℕ) (times : Fin (m + 1) → ℝ≥0)
    (x : RowHistory n m) : MeasurableSet {ω | readRowHistory n m times ω = x} := by
  rw [show {ω | readRowHistory n m times ω = x} =
      ⋂ r : Fin (m + 1), {ω | topRow ((ω (times r)).truncate (n + 1)) = x r} from by
        ext ω; simp [readRowHistory,funext_iff]]
  apply MeasurableSet.iInter
  intro r
  let s : Set (Array (n + 1)) := {z | topRow z = x r}
  exact ((measurable_truncate (n + 1)).comp (measurable_pi_apply (times r)))
    (show MeasurableSet s from trivial)

/-- Every test on finitely many observed rows is a countable union of its
row-history atoms. The test may encode any finite inclusion event. -/
theorem rowHistory_test_hasSum (a : Rates) (n m : ℕ) (times : Fin (m + 1) → ℝ≥0)
    (test : RowHistory n m → Prop) :
    HasSum (fun x : RowHistory n m => if test x then
      ((packedContinuousPathMeasure a) {ω | readRowHistory n m times ω = x}).toReal else 0)
      (((packedContinuousPathMeasure a) {ω | test (readRowHistory n m times ω)}).toReal) := by
  let μ := packedContinuousPathMeasure a
  let A : RowHistory n m → Set (ℝ≥0 → InfiniteArray) :=
    fun x => if test x then {ω | readRowHistory n m times ω = x} else ∅
  have hA (x) : MeasurableSet (A x) := by
    by_cases h : test x
    · simpa only [A,ite_eq_left h] using rowHistoryAtom_measurable n m times x
    · simp only [A,ite_eq_right h,MeasurableSet.empty]
  have hd : Pairwise (fun x y => Disjoint (A x) (A y)) := by
    intro x y hxy
    by_cases hx : test x <;> by_cases hy : test y
    · simp only [A,hx,hy,ite_true]
      exact (Set.disjoint_singleton.mpr hxy).preimage (readRowHistory n m times)
    · simp [A,hx,hy]
    · simp [A,hx,hy]
    · simp [A,hx,hy]
  have hU : {ω | test (readRowHistory n m times ω)} = ⋃ x, A x := by
    ext ω
    constructor
    · intro h
      change test (readRowHistory n m times ω) at h
      exact Set.mem_iUnion.mpr ⟨readRowHistory n m times ω,by simp [A,h]⟩
    · intro h
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
      by_cases htest : test x
      · have heq : readRowHistory n m times ω = x := by simpa [A,htest] using hx
        change test (readRowHistory n m times ω)
        rw [heq]
        exact htest
      · simp [A,htest] at hx
  have hmeasure : μ {ω | test (readRowHistory n m times ω)} = ∑' x, μ (A x) := by
    rw [hU,measure_iUnion hd hA]
  have hs := ENNReal.hasSum_toReal (f := fun x => μ (A x)) (by
    rw [← hmeasure]
    exact measure_ne_top μ _)
  rw [← ENNReal.tsum_toReal_eq (fun x => measure_ne_top μ (A x))] at hs
  rw [← hmeasure] at hs
  convert hs using 1
  funext x
  by_cases hx : test x <;> simp [A,hx,μ]

/-- Unconditioned finite spatial cutoffs converge to the full tested
cylinder probability. -/
theorem continuous_history_cutoff_tendsto (a : Rates) (n m : ℕ)
    (times : Fin (m + 1) → ℝ≥0) (test : RowHistory n m → Prop) :
    Tendsto (fun B => ∑ x : FiniteRowHistory n m B, if test (liftFiniteHistory x) then
      ((packedContinuousPathMeasure a) {ω | readRowHistory n m times ω = liftFiniteHistory x}).toReal else 0)
      atTop (𝓝 (((packedContinuousPathMeasure a) {ω | test (readRowHistory n m times ω)}).toReal)) := by
  have h := (rowHistory_test_hasSum a n m times test).comp (historyBox_tendsto n m)
  simpa only [Function.comp_def,sum_historyBox] using h

/-- The exact product of endpoint and propagation determinants in
Proposition 7.11. -/
def rowHistoryDetWeight (a : Rates) (C I : Contour) {n m : ℕ}
    (times : Fin (m + 1) → ℝ≥0) (x : RowHistory n m) : ℂ :=
  (Matrix.of (fun i j : Fin (n + 1) => rowPhi a C (times 0) i.val ((x 0).val j))).det *
    (∏ r : Fin m, rowMinor a C (continuousSymbol (times r.castSucc) (times r.succ))
      (x r.castSucc) (x r.succ)) *
  (Matrix.of (fun i j : Fin (n + 1) => rowPsi a I (times (Fin.last m)) i.val
    ((x (Fin.last m)).val j))).det

theorem rowHistoryAtom_eq_detWeight {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times) (x : RowHistory n m) :
    (((packedContinuousPathMeasure a) {ω | readRowHistory n m times ω = x}).toReal : ℂ) =
      rowHistoryDetWeight a C I times x := by
  simpa only [readRowHistory,funext_iff,rowHistoryDetWeight] using
    proposition711_continuous hC I hI n m times htimes x

/-- Every tested cylinder probability is the absolutely convergent sum of
its literal determinant history weights. -/
theorem continuous_history_det_hasSum {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (test : RowHistory n m → Prop) :
    HasSum (fun x : RowHistory n m => if test x then rowHistoryDetWeight a C I times x else 0)
      ((((packedContinuousPathMeasure a) {ω | test (readRowHistory n m times ω)}).toReal : ℂ)) := by
  have h := Complex.ofRealCLM.hasSum (rowHistory_test_hasSum a n m times test)
  simp only [Complex.ofRealCLM_apply] at h
  convert h using 1
  funext x
  by_cases hx : test x
  · simp only [ite_eq_left hx,rowHistoryAtom_eq_detWeight hC hI times htimes]
  · simp only [ite_eq_right hx,Complex.ofReal_zero]

theorem continuous_history_det_summable_norm {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (test : RowHistory n m → Prop) :
    Summable (fun x : RowHistory n m => ‖if test x then rowHistoryDetWeight a C I times x else 0‖) := by
  apply (rowHistory_test_hasSum a n m times test).summable.congr
  intro x
  by_cases hx : test x
  · rw [ite_eq_left hx,ite_eq_left hx,← rowHistoryAtom_eq_detWeight hC hI times htimes,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  · simp only [ite_eq_right hx,norm_zero]

/-- Reindex the finite-box determinant sum by strict finite rows. The
cutoff is an unnormalised subevent of the actual history law. -/
theorem continuous_history_cutoff_eq_det_sum {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m B : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (test : RowHistory n m → Prop) :
    ((∑ x : FiniteRowHistory n m B, if test (liftFiniteHistory x) then
      ((packedContinuousPathMeasure a) {ω | readRowHistory n m times ω = liftFiniteHistory x}).toReal
      else 0 : ℝ) : ℂ) =
      ∑ x : FiniteRowHistory n m B, if test (liftFiniteHistory x) then
        rowHistoryDetWeight a C I times (liftFiniteHistory x) else 0 := by
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : test (liftFiniteHistory x)
  · simp only [ite_eq_left hx,rowHistoryAtom_eq_detWeight hC hI times htimes]
  · simp only [ite_eq_right hx,Complex.ofReal_zero]

/-- The finite determinant sums converge to the full tested probability,
without imposing a conditional finite-box law. -/
theorem continuous_history_det_cutoff_tendsto {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times)
    (test : RowHistory n m → Prop) :
    Tendsto (fun B => ∑ x : FiniteRowHistory n m B, if test (liftFiniteHistory x) then
      rowHistoryDetWeight a C I times (liftFiniteHistory x) else 0) atTop
      (𝓝 ((((packedContinuousPathMeasure a) {ω | test (readRowHistory n m times ω)}).toReal : ℂ))) := by
  have h := (continuous_history_det_hasSum hC hI times htimes test).comp (historyBox_tendsto n m)
  simpa only [Function.comp_def,sum_historyBox] using h

theorem continuous_history_mass_tendsto_one {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times) :
    Tendsto (fun B => ∑ x : FiniteRowHistory n m B,
      rowHistoryDetWeight a C I times (liftFiniteHistory x)) atTop (𝓝 1) := by
  simpa only [ite_true,Set.ofPred_true,measure_univ,ENNReal.toReal_one,Complex.ofReal_one] using
    continuous_history_det_cutoff_tendsto hC hI times htimes (fun _ => True)

theorem continuous_history_mass_eventually_ne_zero {a : Rates} {C I : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hI : (0 : ℂ) ∈ I.inside)
    {n m : ℕ} (times : Fin (m + 1) → ℝ≥0) (htimes : Monotone times) :
    ∀ᶠ B in atTop, (∑ x : FiniteRowHistory n m B,
      rowHistoryDetWeight a C I times (liftFiniteHistory x)) ≠ 0 :=
  (continuous_history_mass_tendsto_one hC hI times htimes).eventually (eventually_ne_nhds one_ne_zero)

end InhomogeneousModels
