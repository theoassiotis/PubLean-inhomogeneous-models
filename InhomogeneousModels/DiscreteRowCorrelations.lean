module

public import InhomogeneousModels.DiscreteRowCorrelationsHistory

                                                                           
                                                                             
                                                                          
                                                                          
@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
open FiniteRowEynardMehta

/-- Transfer the exact row FDD to another Figure 4 contour. Only the
finite-horizon scalar contour deformation is needed. -/
theorem DiscreteRowFDD.contour_transfer {a : Rates} {steps : ℕ → DiscreteStep}
    {μ : Measure (ℕ → InfiniteArray)} {h : ℕ} {C I D J : Contour} {n : ℕ}
    (hFDD : DiscreteRowFDD a steps μ h C n)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hDJ : CorrelationContours a D J (bernoulliParameters steps 0 h) (geometricParameters steps 0 h)) :
    DiscreteRowFDD a steps μ h D n := by
  intro m times states htimes hbound
  rw [hFDD m times states htimes hbound]
  have he (s t : ℕ) (ht : t ≤ h) (x y : W (n+1)) :
      rowTransition a C (discreteSymbol steps s t) x y =
        rowTransition a D (discreteSymbol steps s t) x y := by
    unfold rowTransition rowMinor
    congr 2
    ext i j
    simpa only [one_mul] using toeplitz_entire_mul_discreteSymbol_contour_eq hCI hDJ
      (s := s) ht (f := fun _ => 1) (differentiable_const 1) (x.val i) (y.val j)
  simp only [finiteHistoryWeight, he _ _ (hbound 0), he _ _ (hbound _)]

private theorem discrete_orderedTest_on_rateContour {a : Rates} {steps : ℕ → DiscreteStep}
    {μ : Measure (ℕ → InfiniteArray)} [IsFiniteMeasure μ] {h : ℕ} {C I : Contour} {R : ℝ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (n : ℕ) (hFDD : DiscreteRowFDD a steps μ h C n)
    (m k : ℕ) (times : Fin (m+1) → ℕ) (htimes : StrictMono times) (hbound : ∀ r, times r ≤ h)
    (sites : Fin k → Fin (m+1) × ℕ)
    (hsites : Function.Injective (fun i => (times (sites i).1, (sites i).2))) :
    ((μ {ω | ∀ i, ∃ j : Fin (n+1), (ω (times (sites i).1)).data n j = (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j : Fin k => rowKernel a C I (discreteSymbol steps) (n+1)
        (times (sites i).1, (sites i).2) (times (sites j).1, (sites j).2)) := by
  let b := Finset.univ.sup (fun i : Fin k => (sites i).2) + 1
  have hb (i : Fin k) : (sites i).2 < b :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin k => (sites i).2) (Finset.mem_univ i))
  let boxes (B : ℕ) (i : Fin k) := siteInBox b B (sites i) (hb i)
  have hboxes (B : ℕ) : Function.Injective (boxes B) := by
    intro i j hij
    apply hsites
    exact Prod.ext (congrArg (fun z => times z.1) hij) (congrArg (fun z => z.2.val) hij)
  let test (x : RowHistory n m) := ∀ i : Fin k, ∃ j : Fin (n+1),
    (x (sites i).1).val j = (sites i).2
  have htest (B : ℕ) (x : FiniteRowHistory n m (B+b)) :
      test (liftFiniteHistory x) ↔ ∀ i, ∃ j, (x (boxes B i).1).val j = (boxes B i).2 := by
    change (∀ i : Fin k, ∃ j : Fin (n+1), ((x (sites i).1).val j).val = (sites i).2) ↔
      ∀ i : Fin k, ∃ j : Fin (n+1), (x (sites i).1).val j = (boxes B i).2
    constructor
    · intro hv i
      obtain ⟨j,hj⟩ := hv i
      exact ⟨j,Fin.ext hj⟩
    · intro hv i
      obtain ⟨j,hj⟩ := hv i
      exact ⟨j,congrArg Fin.val hj⟩
  let τ := discreteObservationTime times
  have hτ : Monotone τ := discreteObservationTime_monotone times htimes.monotone
  have hτbound : ∀ r, τ r ≤ h := fun r => hbound _
  let A (B : ℕ) := discreteInitial a C steps τ (n+1) B
  let T (B : ℕ) := discreteTransfer a C steps τ B
  let F (B : ℕ) := discreteFinal a I steps τ (n+1) m B
  let K (B : ℕ) : Matrix (Fin k) (Fin k) ℂ := fun i j =>
    kernel m (A (B+b)) (T (B+b)) (F (B+b)) (boxes B i) (boxes B j)
  let L : Matrix (Fin k) (Fin k) ℂ := fun i j => rowKernel a C I (discreteSymbol steps) (n+1)
    (times (sites i).1, (sites i).2) (times (sites j).1, (sites j).2)
  have hKt : Tendsto K atTop (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hlim := discreteFinite_kernel_tendsto hR hC hsteps hgeom hCI τ hτ hτbound
      (n+1) m b (sites i) (sites j) (hb i) (hb j)
    change Tendsto (fun B => K B i j) atTop (𝓝 _)
    rw [show L i j = _ from rowKernel_discrete_eq_spectral hCI (n+1)
      (hbound (sites i).1) (hbound (sites j).1) (sites i).2 (sites j).2]
    simpa only [τ, discreteObservationTime_fin, htimes.lt_iff_lt, neg_ite, neg_zero] using hlim
  have hdet := continuous_id.matrix_det.continuousAt.tendsto.comp hKt
  have hweights := (discreteFinite_tested_normalized_tendsto hR hC hsteps hgeom hCI hFDD
    times htimes hbound test).comp (tendsto_add_atTop_nat b)
  have hZ := (tendsto_add_atTop_nat b).eventually
    ((discreteFinite_gram_det_tendsto_one hR hC hsteps hgeom hCI τ hτ hτbound (n+1) m).eventually
      (eventually_ne_nhds one_ne_zero))
  apply tendsto_nhds_unique _ hdet
  refine hweights.congr' ?_
  filter_upwards [hZ] with B hB
  simp only [Function.comp_apply, id_eq]
  simp only [htest]
  exact FiniteRowEynardMehta.correlations m (A (B+b)) (T (B+b)) (F (B+b)) hB (boxes B) (hboxes B)

/-- The mixed-discrete ordered-layer correlation calculation on any prescribed
Figure 4 contours, conditional only on the exact actual row FDD. -/
theorem discrete_orderedTest_of_rowFDD {a : Rates} {steps : ℕ → DiscreteStep}
    {μ : Measure (ℕ → InfiniteArray)} [IsFiniteMeasure μ] {h : ℕ} {C I : Contour}
    (hsteps : ∀ i, (steps i).admissible a)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (n : ℕ) (hFDD : DiscreteRowFDD a steps μ h C n)
    (m k : ℕ) (times : Fin (m+1) → ℕ) (htimes : StrictMono times) (hbound : ∀ r, times r ≤ h)
    (sites : Fin k → Fin (m+1) × ℕ)
    (hsites : Function.Injective (fun i => (times (sites i).1, (sites i).2))) :
    ((μ {ω | ∀ i, ∃ j : Fin (n+1), (ω (times (sites i).1)).data n j = (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j : Fin k => rowKernel a C I (discreteSymbol steps) (n+1)
        (times (sites i).1, (sites i).2) (times (sites j).1, (sites j).2)) := by
  obtain ⟨R,D,J,r,hR,hD,hgeom,hDJ,_,_,_⟩ := exists_discrete_spectral_contours a steps hsteps h
  rw [discrete_orderedTest_on_rateContour hR hD hsteps hgeom hDJ n
    (hFDD.contour_transfer hCI hDJ) m k times htimes hbound sites hsites]
  congr 1
  funext i j
  exact (rowKernel_discrete_contour_eq hCI hDJ (hbound (sites i).1) (hbound (sites j).1)
    (n+1) (sites i).2 (sites j).2).symm


/-- Arbitrary distinct time-site tests are assigned to their distinct sorted
time layers. Spatial tests at a common time are retained without duplicating
that observation in the row FDD. -/
theorem discrete_test_of_rowFDD {a : Rates} {steps : ℕ → DiscreteStep}
    {μ : Measure (ℕ → InfiniteArray)} [IsFiniteMeasure μ] {h : ℕ} {C I : Contour}
    (hsteps : ∀ i, (steps i).admissible a)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (n : ℕ) (hFDD : DiscreteRowFDD a steps μ h C n)
    (k : ℕ) (sites : Fin (k+1) → ℕ × ℕ) (hsites : Function.Injective sites)
    (hbound : ∀ i, (sites i).1 ≤ h) :
    ((μ {ω | ∀ i, ∃ j : Fin (n+1), (ω (sites i).1).data n j = (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j : Fin (k+1) =>
        rowKernel a C I (discreteSymbol steps) (n+1) (sites i) (sites j)) := by
  let S := Finset.univ.image (fun i : Fin (k+1) => (sites i).1)
  have hS : S.Nonempty := ⟨(sites 0).1, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS)
  let e : Fin (m+1) ≃o S := S.orderIsoOfFin hm
  let times : Fin (m+1) → ℕ := fun r => (e r).val
  have htimes : StrictMono times := fun _ _ hlt => e.strictMono hlt
  let layer (i : Fin (k+1)) : Fin (m+1) := e.symm
    ⟨(sites i).1, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have htime (i : Fin (k+1)) : times (layer i) = (sites i).1 := by
    simp [times,layer]
  have htimebound (r : Fin (m+1)) : times r ≤ h := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (e r).property
    change (e r).val ≤ h
    rw [← hi]
    exact hbound i
  let tests : Fin (k+1) → Fin (m+1) × ℕ := fun i => (layer i,(sites i).2)
  have hinj : Function.Injective (fun i => (times (tests i).1,(tests i).2)) := by
    simpa only [tests, htime, Prod.eta] using hsites
  have ht := discrete_orderedTest_of_rowFDD hsteps hCI n hFDD m (k+1)
    times htimes htimebound tests hinj
  simpa only [tests, htime, Prod.eta] using ht

/-- The requested actual packed-path inclusion formula. Its only unresolved
input is the exact actual row FDD, explicitly stated in `DiscreteRowFDD`. -/
theorem packedDiscrete_rowCorrelations_of_rowFDD (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) (h : ℕ) (C I : Contour)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (n : ℕ) (hFDD : DiscreteRowFDD a steps
      (DiscreteArrayProcess.packedDiscretePathMeasure a steps hsteps) h C n)
    (k : ℕ) (sites : Fin (k+1) → ℕ × ℕ) (hsites : Function.Injective sites)
    (hbound : ∀ i, (sites i).1 ≤ h) :
    (((DiscreteArrayProcess.packedDiscretePathMeasure a steps hsteps)
      {ω | ∀ i, ∃ j : Fin (n+1), (ω (sites i).1).data n j = (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j : Fin (k+1) =>
        rowKernel a C I (discreteSymbol steps) (n+1) (sites i) (sites j)) :=
  discrete_test_of_rowFDD hsteps hCI n hFDD k sites hsites hbound

/-- All of the mixed-discrete Theorem 2.14 follows from the exact packed
array row FDD. Stochasticity, contour existence, the path measure and the
correlation determinant are already supplied by checked results. -/
theorem theorem214Discrete_of_rowFDD
    (hFDD : ∀ (a : Rates) (steps : ℕ → DiscreteStep)
      (hsteps : ∀ i, (steps i).admissible a) (h : ℕ) (C I : Contour),
      CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h) →
      ∀ n, DiscreteRowFDD a steps (DiscreteArrayProcess.packedDiscretePathMeasure a steps hsteps) h C n) :
    Theorem214Discrete := by
  intro a steps hsteps
  refine ⟨DiscreteArrayProcess.packedDiscretePathMeasure a steps hsteps,
    DiscreteArrayProcess.packedDiscretePathMeasure_law a steps hsteps, ?_⟩
  intro h
  refine ⟨?_,?_⟩
  · obtain ⟨R,C,I,r,hR,hC,hgeom,hCI,_,_,_⟩ := exists_discrete_spectral_contours a steps hsteps h
    exact ⟨C,I,hCI⟩
  · intro C I hCI n
    refine ⟨fun x => derivativeDet_ne_zero a x, ?_, ?_, ?_⟩
    · intro s t _ hst ht
      exact discrete_rowTransition_stochastic a steps hsteps h C I hCI hst ht (n+1)
    · intro m times states htimes _ hbound
      exact hFDD a steps hsteps h C I hCI n m times states htimes hbound
    · intro k sites hsites hbound
      exact packedDiscrete_rowCorrelations_of_rowFDD a steps hsteps h C I hCI n
        (hFDD a steps hsteps h C I hCI n) k sites hsites (fun i => (hbound i).2)

end InhomogeneousModels
