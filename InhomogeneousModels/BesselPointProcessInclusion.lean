module

public import InhomogeneousModels.BesselKernelLimitDeterminant

/-! Actual centered occupation probabilities in the packed continuous process.
The kernel determinant limit is connected to the checked finite-N correlation
law, with the shift-to-natural-site support condition proved eventually. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology NNReal
open Filter Set MeasureTheory
namespace InhomogeneousModels
namespace BesselPointProcess
open BesselKernelLimit BesselRateLimit

abbrev Config := ℤ → Bool
abbrev Path := ℝ≥0 → InfiniteArray

/-- Actual occupation indicators, centered by the number n+1 of particles. -/
def occupation (ζ : ℝ) (hζ : 0 ≤ ζ) (n : ℕ) (ω : Path) : Config := fun x =>
  decide (∃ j : Fin (n + 1), ((ω (shortTime ζ hζ (n + 1))).data n j : ℤ) - (n + 1) = x)

theorem occupation_measurable (ζ : ℝ) (hζ : 0 ≤ ζ) (n : ℕ) : Measurable (occupation ζ hζ n) := by
  apply Measurable.of_eval
  intro x
  have heval : Measurable (fun ω : Path => ω (shortTime ζ hζ (n + 1))) := measurable_pi_apply _
  have h := (measurable_of_countable (fun z : Array (n + 1) =>
    decide (∃ j : Fin (n + 1), ((topRow z).val j : ℤ) - (n + 1) = x))).comp
      ((measurable_truncate (n + 1)).comp heval)
  convert h using 1
  funext ω
  rfl

def inclusion (S : Finset ℤ) : Set Config := {η | ∀ x ∈ S, η x = true}

theorem inclusion_measurable (S : Finset ℤ) : MeasurableSet (inclusion S) := by
  have he : inclusion S = ⋂ x ∈ S, {η : Config | η x = true} := by ext η; simp [inclusion]
  rw [he]
  apply MeasurableSet.biInter S.countable_toSet
  intro x hx
  exact measurableSet_eq_fun (measurable_pi_apply x) measurable_const

/-- The finite-N centered configuration law, obtained from the actual packed
continuous path probability rather than defined by its correlations. -/
def prelimitLaw (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (n : ℕ) : Measure Config :=
  (packedContinuousPathMeasure a).map (occupation ζ hζ n)

instance prelimitLaw_probability (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (n : ℕ) :
    IsProbabilityMeasure (prelimitLaw a ζ hζ n) :=
by
  unfold prelimitLaw
  infer_instance

/-- Finite-N correlation formula for any injectively indexed centered tests,
once the shifted sites are nonnegative. -/
theorem inclusion_indexed_eq {a : Rates} {C I : Contour} (hCI : CorrelationContours a C I ∅ ∅)
    (ζ : ℝ) (hζ : 0 ≤ ζ) (n : ℕ) {m : ℕ} (sites : Fin m → ℤ)
    (hinj : Function.Injective sites) (hshift : ∀ i, 0 ≤ ((n + 1 : ℕ) : ℤ) + sites i) :
    (((packedContinuousPathMeasure a) {ω | ∀ i, occupation ζ hζ n ω (sites i) = true}).toReal : ℂ) =
      Matrix.det (fun i j : Fin m => rowKernel a C I continuousSymbol (n + 1)
        (shortTime ζ hζ (n + 1), shiftedSite (n + 1) (sites i))
        (shortTime ζ hζ (n + 1), shiftedSite (n + 1) (sites j))) := by
  let time := shortTime ζ hζ (n + 1)
  have hn : Function.Injective (fun i : Fin m => (time, shiftedSite (n + 1) (sites i))) := by
    intro i j hij
    apply hinj
    have he := congrArg (fun q : ℝ≥0 × ℕ => (q.2 : ℤ)) hij
    rw [shiftedSite_cast (hshift i), shiftedSite_cast (hshift j)] at he
    omega
  have h := continuous_orderedTest a n C I hCI 0 m (fun _ => time) monotone_const
    (fun i => (0, shiftedSite (n + 1) (sites i))) hn
  have hevent : {ω : Path | ∀ i, occupation ζ hζ n ω (sites i) = true} =
      {ω : Path | ∀ i, ∃ j : Fin (n + 1), (ω time).data n j = shiftedSite (n + 1) (sites i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, occupation, decide_eq_true_eq]
    apply forall_congr'
    intro i
    apply exists_congr
    intro j
    have hs := shiftedSite_cast (hshift i)
    dsimp only [time] at *
    constructor <;> intro he
    · exact_mod_cast (show ((ω (shortTime ζ hζ (n + 1))).data n j : ℤ) = (shiftedSite (n + 1) (sites i) : ℤ) by omega)
    · have he' : ((ω (shortTime ζ hζ (n + 1))).data n j : ℤ) = (shiftedSite (n + 1) (sites i) : ℤ) := by exact_mod_cast he
      omega
  rw [hevent]
  exact h

/-- All actual finite inclusion probabilities converge to the determinant
of the limiting Section 14 contour kernel. -/
theorem inclusion_indexed_tendsto {a : Rates} {C I : Contour} (hCI : CorrelationContours a C I ∅ ∅)
    (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ) (hmean : Tendsto (rateMean a) atTop (𝓝 ā))
    {m : ℕ} (sites : Fin m → ℤ) (hinj : Function.Injective sites) :
    Tendsto (fun n => (((packedContinuousPathMeasure a)
      {ω | ∀ i, occupation ζ hζ.le n ω (sites i) = true}).toReal : ℂ))
      atTop (𝓝 (Matrix.det (fun i j : Fin m => limitingIntegral ζ ā (sites i) (sites j)))) := by
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h := (rowKernel_det_tendsto hCI ζ hζ ā hmean sites).comp hs
  apply h.congr'
  have hi : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have he : ∀ᶠ n : ℕ in atTop, ∀ i, 0 ≤ ((n + 1 : ℕ) : ℤ) + sites i :=
    Filter.eventually_all.mpr (fun i => (hi.eventually_ge_atTop (-sites i)).mono (fun n hn => by omega))
  filter_upwards [he] with n hn
  exact (inclusion_indexed_eq hCI ζ hζ.le n sites hinj hn).symm

/-- The limiting inclusion coefficient, on an actual finite subset of ℤ. -/
def limitingInclusion (ζ ā : ℝ) (S : Finset ℤ) : ℂ :=
  Matrix.det (fun i j : S => limitingIntegral ζ ā i.val j.val)

/-- Finite-set version of the actual inclusion convergence, including the
empty set. This is the determinantal point-process input from Section 14. -/
theorem inclusion_tendsto {a : Rates} {C I : Contour} (hCI : CorrelationContours a C I ∅ ∅)
    (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ) (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (S : Finset ℤ) :
    Tendsto (fun n => ((prelimitLaw a ζ hζ.le n (inclusion S)).toReal : ℂ))
      atTop (𝓝 (limitingInclusion ζ ā S)) := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let sites : Fin (Fintype.card S) → ℤ := fun i => (e i).val
  have hinj : Function.Injective sites := fun i j h => e.injective (Subtype.ext h)
  have h := inclusion_indexed_tendsto hCI ζ hζ ā hmean sites hinj
  have hevent (n : ℕ) : {ω : Path | ∀ i, occupation ζ hζ.le n ω (sites i) = true} =
      (occupation ζ hζ.le n ⁻¹' inclusion S) := by
    ext ω
    constructor
    · intro hw x hx
      obtain ⟨i, hi⟩ := e.surjective (⟨x, hx⟩ : S)
      have hh := hw i
      simpa only [sites, hi] using hh
    · intro hw i
      exact hw (e i).val (e i).property
  have hm (n : ℕ) : prelimitLaw a ζ hζ.le n (inclusion S) =
      (packedContinuousPathMeasure a) {ω | ∀ i, occupation ζ hζ.le n ω (sites i) = true} := by
    rw [prelimitLaw, Measure.map_apply (occupation_measurable ζ hζ.le n) (inclusion_measurable S)]
    congr 1
    exact (hevent n).symm
  simp_rw [hm]
  unfold limitingInclusion
  rw [← Matrix.det_submatrix_equiv_self e (fun i j : S => limitingIntegral ζ ā i.val j.val)]
  exact h

end BesselPointProcess
end InhomogeneousModels
