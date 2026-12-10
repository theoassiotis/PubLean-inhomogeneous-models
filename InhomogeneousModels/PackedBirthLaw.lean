module

public import InhomogeneousModels.ContinuousArrayProcess
public import InhomogeneousModels.ContinuousArrayClock
public import InhomogeneousModels.PackedKernelBirth

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

theorem measurable_truncate (N : ℕ) : Measurable (fun z : InfiniteArray => z.truncate N) :=
  (comap_measurable _).mono
    (le_iSup (fun M : ℕ => MeasurableSpace.comap (fun z : InfiniteArray => z.truncate M) ⊤) N)
    le_rfl

theorem measurable_arrayData (n : ℕ) (i : Fin (n + 1)) :
    Measurable (fun z : InfiniteArray => z.data n i) := by
  let read : Array (n + 1) → ℕ := fun z => z.val (Fin.last n) i
  exact (measurable_of_countable read).comp (measurable_truncate (n + 1))

theorem measurableSet_arrayOccupies (q : ArraySite) :
    MeasurableSet {z : InfiniteArray | arrayOccupies z q} := by
  change MeasurableSet {z : InfiniteArray | ∃ i : Fin (q.1.val - 1 + 1),
    z.data (q.1.val - 1) i = q.2}
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion (fun i => (measurable_arrayData _ i) (measurableSet_singleton _))

theorem measurableSet_arrayInclusion {m : ℕ} (sites : Fin m → ArraySite) :
    MeasurableSet {z : InfiniteArray | ∀ i, arrayOccupies z (sites i)} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_arrayOccupies (sites i))

                                                                     
                         
def packedBirthMeasure (a : Rates) (t : ℝ≥0) : Measure InfiniteArray :=
  (packedContinuousPathMeasure a).map (fun z => z t)

instance packedBirthMeasure_isProbability (a : Rates) (t : ℝ≥0) :
    IsProbabilityMeasure (packedBirthMeasure a t) := by
  constructor
  rw [packedBirthMeasure, Measure.map_apply (measurable_pi_apply t) MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem packedBirthMeasure_cylinder (a : Rates) (t : ℝ≥0) (N : ℕ) (z : Array N) :
    ((packedBirthMeasure a t) {x | x.truncate N = z}).toReal =
      arrayBirth a t (packed N) z := by
  rw [packedBirthMeasure, Measure.map_apply (measurable_pi_apply t)
    ((measurable_truncate N) (measurableSet_singleton z))]
  have h := (packedArrayBirthPathLaw_of_clock a (arrayBirth_eq_pushBlock a)).2
    N 0 (fun _ => t) (fun _ => z) (by intro i j hij; have := i.isLt; have := j.isLt; omega) (by positivity)
  have he : {x : ℝ≥0 → InfiniteArray | ∀ i : Fin 1, (x t).truncate N = z} =
      {x : ℝ≥0 → InfiniteArray | (x t).truncate N = z} := by
    ext x
    simp
  rw [he] at h
  simpa [finiteHistoryWeight, arrayContinuous] using h

theorem packedBirthMeasure_terminal (a : Rates) (t : ℝ≥0) (N : ℕ) (z : Array N) :
    ((packedBirthMeasure a t) {x | x.truncate N = z}).toReal =
      packedTerminalMass a [] [] t z := by
  rw [packedBirthMeasure_cylinder]
  unfold packedTerminalMass arraySteps
  simp only [List.map_nil, List.nil_append]
  rw [compose, tsum_eq_single (packed N)]
  · simp [delta]
  · intro y hy
    simp [delta, Ne.symm hy]

private theorem measurableSet_detInclusion {m : ℕ} (sites : Fin m → ArraySite) :
    MeasurableSet {z : DetStructures.InfiniteState | ∀ i, DetStructures.Occupied z (sites i)} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  simp only [DetStructures.Occupied, ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  exact ((measurable_pi_apply j.val).comp (measurable_pi_apply ((sites i).1.val - 1)))
    (measurableSet_singleton _)

private theorem continuousPath_occupied (ω : DetStructures.ArrayPath.Space)
    (t : ℝ≥0) (q : ArraySite) :
    arrayOccupies (continuousPathToArray ω t) q ↔
      DetStructures.Occupied (DetStructures.ArrayPath.eval t ω) q := by
  rcases q with ⟨⟨n, hn⟩, x⟩
  cases n with
  | zero => omega
  | succ n => rfl

                                                                     
                                                                             
theorem packedBirthMeasure_detCorrelations (a : Rates) (t : ℝ≥0) (R r : ℝ)
    (hcontours : DetStructures.GoodContours a.toDetEnvironment R r)
    (m : ℕ) (sites : Fin (m + 1) → ArraySite) (hinj : Function.Injective sites) :
    (((packedBirthMeasure a t) {z | ∀ i, arrayOccupies z (sites i)}).toReal : ℂ) =
      Matrix.det (fun i j => DetStructures.kernel a.toDetEnvironment t R r (sites i) (sites j)) := by
  rw [packedBirthMeasure, Measure.map_apply (measurable_pi_apply t)
    (measurableSet_arrayInclusion sites), packedContinuousPathMeasure,
    Measure.map_apply continuousPathToArray_measurable
      ((measurable_pi_apply t) (measurableSet_arrayInclusion sites))]
  have h := DetStructures.ArrayPath.packedProcess_correlations a.toDetEnvironment t t.property
    R r hcontours (m + 1) (Nat.succ_pos _) sites hinj
  rw [Measure.map_apply (DetStructures.ArrayPath.measurable_eval t)
    (measurableSet_detInclusion sites)] at h
  have he : continuousPathToArray ⁻¹' ((fun z : ℝ≥0 → InfiniteArray => z t) ⁻¹'
      {z | ∀ i, arrayOccupies z (sites i)}) =
      DetStructures.ArrayPath.eval t ⁻¹' {z | ∀ i, DetStructures.Occupied z (sites i)} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    exact forall_congr' (fun i => continuousPath_occupied ω t (sites i))
  rw [he]
  exact h

                                                                        
                                                                 
                                                                          
theorem theorem29_pureBirth (a : Rates) (t : ℝ≥0) :
    ∃ μ : Measure InfiniteArray,
      IsProbabilityMeasure μ ∧
      (∀ (N : ℕ) (z : Array N),
        (μ {y | y.truncate N = z}).toReal = packedTerminalMass a [] [] t z) ∧
      (∃ outer inner, CorrelationContours a outer inner ∅ ∅) ∧
      ∀ (outer inner : Contour), CorrelationContours a outer inner ∅ ∅ →
        ∀ (m : ℕ) (sites : Fin (m + 1) → ArraySite), Function.Injective sites →
          ((μ {z | ∀ i, arrayOccupies z (sites i)}).toReal : ℂ) =
            Matrix.det (fun i j => packedKernel a outer inner (packedSymbol [] [] t)
              (sites i) (sites j)) := by
  let R := a.upper + 1
  let r := a.lower / 2
  have hR : a.upper < R := by dsimp [R]; linarith
  have hr : 0 < r := half_pos a.lowerPositive
  have hrlower : r < a.lower := half_lt_self a.lowerPositive
  have hrR : r < R := hrlower.trans_le ((a.lower_le 0).trans (a.le_upper 0)) |>.trans hR
  have hR0 : 0 < R := a.upper_pos.trans hR
  let C := circleContour 0 R hR0
  let I := circleContour 0 r hr
  have hCI : CorrelationContours a C I ∅ ∅ := correlationContours_zero_circles a hR hr hrR
  refine ⟨packedBirthMeasure a t, inferInstance, packedBirthMeasure_terminal a t,
    ⟨C, I, hCI⟩, ?_⟩
  intro outer inner hgood m sites hinj
  have hdet := packedBirthMeasure_detCorrelations a t R r
    ⟨hR, hr, hrlower⟩ m sites hinj
  rw [hdet]
  congr 1
  ext i j
  calc
    DetStructures.kernel a.toDetEnvironment t R r (sites i) (sites j) =
        packedKernel a C I (birthSymbol t) (sites i) (sites j) :=
      (packedKernel_birth_eq_detKernel_circles a t R r hR hr hrR (sites i) (sites j)).symm
    _ = packedKernel a outer inner (birthSymbol t) (sites i) (sites j) :=
      packedKernel_birth_contour_eq hCI hgood t (sites i) (sites j)
    _ = _ := by
      rw [show packedSymbol ([] : List ℝ) [] (t : ℝ) = birthSymbol t from
        funext (fun z => by simp [packedSymbol])]

/-- At a common observation time the row kernel is the transpose of the
packed array kernel on that level. -/
theorem rowKernel_equalTime_eq_packedKernel (a : Rates) (outer inner : Contour)
    (t : ℝ≥0) (N x y : ℕ) :
    rowKernel a outer inner continuousSymbol (N + 1) (t, x) (t, y) =
      packedKernel a outer inner (birthSymbol t)
        (⟨N + 1, Nat.succ_pos _⟩, y) (⟨N + 1, Nat.succ_pos _⟩, x) := by
  simp [rowKernel, packedKernel, continuousSymbol, NNReal.coe_zero, sub_zero]

/-- The equal-time row inclusion formula in Theorem 2.14 follows from the
pure-birth case of Theorem 2.9 by restricting to one level and transposing
the correlation determinant. -/
theorem packedContinuous_equalTime_rowCorrelations (a : Rates) (t : ℝ≥0)
    (outer inner : Contour) (hcontours : CorrelationContours a outer inner ∅ ∅)
    (N m : ℕ) (sites : Fin (m + 1) → ℕ) (hinj : Function.Injective sites) :
    (((packedContinuousPathMeasure a) {z | ∀ i, ∃ j : Fin (N + 1),
      (z t).data N j = sites i}).toReal : ℂ) =
      Matrix.det (fun i j => rowKernel a outer inner continuousSymbol (N + 1)
        (t, sites i) (t, sites j)) := by
  let qs : Fin (m + 1) → ArraySite := fun i => (⟨N + 1, Nat.succ_pos _⟩, sites i)
  have hqs : Function.Injective qs := fun i j h => hinj (congrArg Prod.snd h)
  have hs : MeasurableSet {z : InfiniteArray | ∀ i, arrayOccupies z (qs i)} :=
    measurableSet_arrayInclusion qs
  have hR : a.upper < a.upper + 1 := by linarith
  have hr : 0 < a.lower / 2 := half_pos a.lowerPositive
  have hrl : a.lower / 2 < a.lower := half_lt_self a.lowerPositive
  have hrR : a.lower / 2 < a.upper + 1 :=
    (hrl.trans_le ((a.lower_le 0).trans (a.le_upper 0))).trans hR
  let C := circleContour 0 (a.upper + 1) (a.upper_pos.trans hR)
  let I := circleContour 0 (a.lower / 2) hr
  have hCI : CorrelationContours a C I ∅ ∅ := correlationContours_zero_circles a hR hr hrR
  have h := packedBirthMeasure_detCorrelations a t (a.upper + 1) (a.lower / 2)
    ⟨hR, hr, hrl⟩ m qs hqs
  have hk (i j : Fin (m + 1)) :
      DetStructures.kernel a.toDetEnvironment t (a.upper + 1) (a.lower / 2) (qs i) (qs j) =
        packedKernel a outer inner (birthSymbol t) (qs i) (qs j) :=
    (packedKernel_birth_eq_detKernel_circles a t _ _ hR hr hrR (qs i) (qs j)).symm.trans
      (packedKernel_birth_contour_eq hCI hcontours t (qs i) (qs j))
  simp_rw [hk] at h
  rw [packedBirthMeasure, Measure.map_apply (measurable_pi_apply t) hs] at h
  have he : (fun z : ℝ≥0 → InfiniteArray => z t) ⁻¹'
      {z | ∀ i, arrayOccupies z (qs i)} =
      {z : ℝ≥0 → InfiniteArray | ∀ i, ∃ j : Fin (N + 1), (z t).data N j = sites i} := by
    ext z
    simp [arrayOccupies, qs]
  rw [he] at h
  rw [h]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun i j => packedKernel a outer inner (birthSymbol t) (qs i) (qs j)
  change M.det = _
  calc
    M.det = M.transpose.det := (Matrix.det_transpose M).symm
    _ = _ := by
      congr 1
      ext i j
      exact (rowKernel_equalTime_eq_packedKernel a outer inner t N (sites i) (sites j)).symm

end InhomogeneousModels
