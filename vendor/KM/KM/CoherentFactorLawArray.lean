module

public import KM.CoherentFactorLaw
public import KM.InfiniteArrayUniqueness

/-! The actual probability on infinite interlacing arrays determined by
the coherent factor masses. Constant finite rational traces reuse the
projective gluing theorem for the finite-depth laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal

namespace KM.CoherentFactorLaw
open CoherentSpectralMass (mass)
open ProjectiveTrace (Trace projectState measurable_projectState)
open InfiniteArrayUniqueness (measurable_restrictArray arrayMeasure_ext)

variable {R : Rates} (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
  {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (P : Parameters R)

/-- The Gibbs law on the literal finite square at each depth. -/
def finitePMF : (d : ℕ) → PMF (State d)
  | 0 => PMF.pure (packed 0)
  | d+1 => if d % 2 = 0 then
      (original hL hA hw P (d/2)).map (projectState (d+1))
    else
      (dual hL hA hw P (d/2)).map (projectState (d+1))

private theorem map_project_index (size : ℕ → ℕ)
    (f : (n : ℕ) → PMF (State (size n))) {j n : ℕ} (h : j = n) :
    (f j).map (projectState (size n)) = f n := by
  subst j
  have he : (projectState (size n) : State (size n) → State (size n)) = id :=
    funext ProjectiveTrace.projectState_self
  rw [he, PMF.map_id]

private theorem depth_cases (d : ℕ) : d = 0 ∨ (∃ n, d = 2*n+1) ∨ ∃ n, d = 2*n+2 := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · by_cases hz : d = 0
    · exact Or.inl hz
    · exact Or.inr (Or.inr ⟨d/2-1, by omega⟩)
  · exact Or.inr (Or.inl ⟨d/2, by omega⟩)

@[simp] theorem finitePMF_zero : finitePMF hL hA hw P 0 = PMF.pure (packed 0) := rfl

theorem finitePMF_original (n : ℕ) :
    finitePMF hL hA hw P (2*n+1) = original hL hA hw P n := by
  have hparity : (2*n) % 2 = 0 := by omega
  have hsize : (2*n) / 2 = n := by omega
  simp only [finitePMF, hparity, ite_true]
  exact map_project_index (fun n => 2*n+1) (original hL hA hw P) hsize

theorem finitePMF_dual (n : ℕ) :
    finitePMF hL hA hw P (2*n+2) = dual hL hA hw P n := by
  have hparity : ¬ (2*n+1) % 2 = 0 := by omega
  have hsize : (2*n+1) / 2 = n := by omega
  change finitePMF hL hA hw P ((2*n+1)+1) = _
  simp only [finitePMF, hparity, ite_false]
  exact map_project_index (fun n => 2*n+2) (dual hL hA hw P) hsize

private theorem projectState_eq_dropTop (d : ℕ) :
    (projectState d : State (d+1) → State d) = GibbsState.dropTop := by
  funext a i j
  simp [projectState, entry, GibbsState.dropTop]
  rfl

/-- Adjacent finite squares restrict to exactly the lower Gibbs law. -/
theorem finitePMF_map_project (d : ℕ) :
    (finitePMF hL hA hw P (d+1)).map (projectState d) = finitePMF hL hA hw P d := by
  rcases depth_cases d with rfl | ⟨n,rfl⟩ | ⟨n,rfl⟩
  · have he : (projectState 0 : State 1 → State 0) = fun _ => packed 0 := by
      funext a i
      exact Fin.elim0 i
    rw [he, finitePMF_zero]
    exact PMF.map_const _ _
  · change (finitePMF hL hA hw P (2*n+2)).map (projectState (2*n+1)) = _
    rw [finitePMF_dual, finitePMF_original, projectState_eq_dropTop,
      dual_map_dropTop]
  · change (finitePMF hL hA hw P (2*(n+1)+1)).map (projectState (2*n+2)) = _
    rw [finitePMF_original, finitePMF_dual, projectState_eq_dropTop,
      original_map_dropTop]

/-- Exact finite-depth law on a padded square. -/
def finiteLaw (d : ℕ) : Measure (State d) := (finitePMF hL hA hw P d).toMeasure

instance finiteLaw_probability (d : ℕ) : IsProbabilityMeasure (finiteLaw hL hA hw P d) := by
  unfold finiteLaw
  infer_instance

theorem finiteLaw_map_project (d : ℕ) :
    (finiteLaw hL hA hw P (d+1)).map (projectState d) = finiteLaw hL hA hw P d := by
  calc
    _ = (((finitePMF hL hA hw P (d+1)).map (projectState d))).toMeasure :=
      PMF.toMeasure_map _ (finitePMF hL hA hw P (d+1)) (measurable_projectState d (d+1))
    _ = _ := congrArg PMF.toMeasure (finitePMF_map_project hL hA hw P d)

theorem finiteLaw_admissible (d : ℕ) :
    finiteLaw hL hA hw P d {a | Admissible a} = 1 := by
  rcases depth_cases d with rfl | ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [finiteLaw, finitePMF_zero, PMF.toMeasure_pure]
    rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
    simp [BoundedAlternating.packed_admissible]
  · rw [finiteLaw, finitePMF_original]
    exact GibbsState.originalStateMeasure_admissible hA.1 hL n (top hL hA hw P false n)
  · rw [finiteLaw, finitePMF_dual]
    exact GibbsState.dualStateMeasure_admissible hA.1 hL n (top hL hA hw P true n)

def constTrace {d : ℕ} (a : State d) : Trace d := fun _ => a

private theorem measurable_constTrace (d : ℕ) : Measurable (@constTrace d) :=
  Measurable.of_eval fun _ => measurable_id

def finiteTrace (d : ℕ) : Measure (Trace d) :=
  (finiteLaw hL hA hw P d).map constTrace

instance finiteTrace_probability (d : ℕ) :
    IsProbabilityMeasure (finiteTrace hL hA hw P d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_constTrace d).aemeasurable).2 inferInstance

private theorem finiteTrace_consistent : ProjectiveTrace.Consistent (finiteTrace hL hA hw P) := by
  intro d
  rw [finiteTrace, Measure.map_map (ProjectiveTrace.measurable_traceProject d)
    (measurable_constTrace (d+1))]
  change (finiteLaw hL hA hw P (d+1)).map (constTrace ∘ projectState d) = _
  rw [← Measure.map_map (measurable_constTrace d) (measurable_projectState d (d+1)),
    finiteLaw_map_project]
  rfl

/-- The actual coherent probability law on infinite arrays. -/
def arrayMeasure : Measure InfiniteState :=
  (ProjectiveTrace.infiniteTraceMeasure (finiteTrace hL hA hw P)).map
    (fun v => v (0 : ℚ))

instance arrayMeasure_probability : IsProbabilityMeasure (arrayMeasure hL hA hw P) := by
  unfold arrayMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : ℚ)).aemeasurable).2
    inferInstance

/-- The infinite law has every finite Gibbs square law as its restriction. -/
theorem arrayMeasure_map_restrict (d : ℕ) :
    (arrayMeasure hL hA hw P).map (restrictArray d) = finiteLaw hL hA hw P d := by
  let μ := finiteTrace hL hA hw P
  let read : (ℚ → InfiniteState) → Trace d := fun v q => restrictArray d (v q)
  have hm : Measurable read :=
    Measurable.of_eval fun q => (measurable_restrictArray d).comp (measurable_pi_apply q)
  have he : (ProjectiveTrace.infiniteTraceMeasure μ).map read = μ d := by
    unfold ProjectiveTrace.infiniteTraceMeasure
    rw [Measure.map_map hm ProjectiveTrace.measurable_infiniteTrace]
    exact ProjectiveTrace.traceDepthMeasure_glued_marginal μ
      (finiteTrace_consistent hL hA hw P) d
  calc
    _ = (ProjectiveTrace.infiniteTraceMeasure μ).map
        (restrictArray d ∘ fun v => v (0 : ℚ)) := by
      unfold arrayMeasure
      exact Measure.map_map (measurable_restrictArray d) (measurable_pi_apply (0 : ℚ))
    _ = ((ProjectiveTrace.infiniteTraceMeasure μ).map read).map (fun v => v (0 : ℚ)) :=
      (Measure.map_map (measurable_pi_apply (0 : ℚ)) hm).symm
    _ = (μ d).map (fun v => v (0 : ℚ)) := by rw [he]
    _ = _ := by
      change ((finiteLaw hL hA hw P d).map constTrace).map (fun v => v (0 : ℚ)) = _
      rw [Measure.map_map (measurable_pi_apply (0 : ℚ)) (measurable_constTrace d)]
      exact Measure.map_id

theorem arrayMeasure_ae_admissible :
    ∀ᵐ a ∂arrayMeasure hL hA hw P, InfiniteAdmissible a := by
  change ∀ᵐ a ∂arrayMeasure hL hA hw P, ∀ d, Admissible (restrictArray d a)
  rw [ae_all_iff]
  intro d
  apply ae_of_ae_map (measurable_restrictArray d).aemeasurable
  rw [arrayMeasure_map_restrict]
  have hm : MeasurableSet {a : State d | Admissible a} := (Set.to_countable _).measurableSet
  rw [ae_iff, show {a : State d | ¬ Admissible a} = {a : State d | Admissible a}ᶜ from rfl,
    measure_compl hm (measure_ne_top _ _), measure_univ, finiteLaw_admissible, tsub_self]

theorem arrayMeasure_cylinder (d : ℕ) (x : State d) :
    arrayMeasure hL hA hw P {a | restrictArray d a = x} = finitePMF hL hA hw P d x := by
  have h := congrArg (fun μ : Measure (State d) => μ {x}) (arrayMeasure_map_restrict hL hA hw P d)
  simpa only [Measure.map_apply (measurable_restrictArray d) (measurableSet_singleton x),
    Set.preimage, Set.mem_singleton_iff, finiteLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] using h

/-- The cylinder through an original top, with the literal product of
normalized links below the spectral top mass. -/
theorem arrayMeasure_original_cylinder (n : ℕ) (x : GibbsTower.OriginalTower R n) :
    arrayMeasure hL hA hw P {a | restrictArray (2*n+1) a = GibbsState.originalState R hL n x} =
      ENNReal.ofReal (mass R hL false w (multiplier P) n (GibbsTower.originalTop R n x)) *
        GibbsTower.originalWeight R hL n x := by
  rw [arrayMeasure_cylinder, finitePMF_original, original_apply]

/-- The cylinder through a dual top, with the literal product of normalized
links below the spectral top mass. -/
theorem arrayMeasure_dual_cylinder (n : ℕ) (x : GibbsTower.DualTower R n) :
    arrayMeasure hL hA hw P {a | restrictArray (2*n+2) a = GibbsState.dualState R hL n x} =
      ENNReal.ofReal (mass R hL true w (multiplier P) n (GibbsTower.dualTop R n x)) *
        GibbsTower.dualWeight R hL n x := by
  rw [arrayMeasure_cylinder, finitePMF_dual, dual_apply]

/-- The finite square cylinders determine the coherent array probability. -/
theorem arrayMeasure_unique (ν : Measure InfiniteState) [IsProbabilityMeasure ν]
    (hν : ∀ d x, ν {a | restrictArray d a = x} = finitePMF hL hA hw P d x) :
    ν = arrayMeasure hL hA hw P := by
  apply arrayMeasure_ext
  intro d
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_restrictArray d) (measurableSet_singleton x),
    Measure.map_apply (measurable_restrictArray d) (measurableSet_singleton x)]
  exact (hν d x).trans (arrayMeasure_cylinder hL hA hw P d x).symm

                                                                      
                                                        
def LawSpec (ν : Measure InfiniteState) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ a ∂ν, InfiniteAdmissible a) ∧
  (∀ (n : ℕ) (x : GibbsTower.OriginalTower R n),
    ν {a | restrictArray (2*n+1) a = GibbsState.originalState R hL n x} =
      ENNReal.ofReal (mass R hL false w (multiplier P) n (GibbsTower.originalTop R n x)) *
        GibbsTower.originalWeight R hL n x) ∧
  (∀ (n : ℕ) (x : GibbsTower.DualTower R n),
    ν {a | restrictArray (2*n+2) a = GibbsState.dualState R hL n x} =
      ENNReal.ofReal (mass R hL true w (multiplier P) n (GibbsTower.dualTop R n x)) *
        GibbsTower.dualWeight R hL n x)

theorem arrayMeasure_spec :
    LawSpec hL (w := w) P (arrayMeasure hL hA hw P) :=
  ⟨inferInstance, arrayMeasure_ae_admissible hL hA hw P,
    arrayMeasure_original_cylinder hL hA hw P, arrayMeasure_dual_cylinder hL hA hw P⟩

private theorem cylinder_of_not_admissible (μ : Measure InfiniteState)
    (hμ : ∀ᵐ a ∂μ, InfiniteAdmissible a) {d : ℕ} {x : State d} (hx : ¬ Admissible x) :
    μ {a | restrictArray d a = x} = 0 :=
  measure_mono_null (fun _ ha => fun h => hx (ha ▸ h d)) (ae_iff.mp hμ)

theorem lawSpec_unique (ν : Measure InfiniteState) (hν : LawSpec hL (w := w) P ν) :
    ν = arrayMeasure hL hA hw P := by
  let : IsProbabilityMeasure ν := hν.1
  apply arrayMeasure_unique hL hA hw P
  intro d x
  rw [← arrayMeasure_cylinder hL hA hw P d x]
  by_cases hx : Admissible x
  · rcases depth_cases d with rfl | ⟨n,rfl⟩ | ⟨n,rfl⟩
    · have h : {a : InfiniteState | restrictArray 0 a = x} = univ := by
        ext a
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact Subsingleton.elim _ _
      rw [h, measure_univ, measure_univ]
    · let y := GibbsState.originalOfAdmissible R hL n x hx
      have hy : GibbsState.originalState R hL n y = x :=
        GibbsState.originalState_originalOfAdmissible R hL n x hx
      have ho := (hν.2.2.1 n y).trans (arrayMeasure_original_cylinder hL hA hw P n y).symm
      simpa only [hy] using ho
    · let y := GibbsState.dualOfAdmissible R hL n x hx
      have hy : GibbsState.dualState R hL n y = x :=
        GibbsState.dualState_dualOfAdmissible R hL n x hx
      have hd := (hν.2.2.2 n y).trans (arrayMeasure_dual_cylinder hL hA hw P n y).symm
      simpa only [hy] using hd
  · rw [cylinder_of_not_admissible ν hν.2.1 hx,
      cylinder_of_not_admissible _ (arrayMeasure_ae_admissible hL hA hw P) hx]

include hA hw in
theorem law_existsUnique : ∃! ν : Measure InfiniteState, LawSpec hL (w := w) P ν :=
  ⟨arrayMeasure hL hA hw P, arrayMeasure_spec hL hA hw P, lawSpec_unique hL hA hw P⟩

#print axioms finitePMF_map_project
#print axioms arrayMeasure_map_restrict
#print axioms arrayMeasure_ae_admissible
#print axioms arrayMeasure_original_cylinder
#print axioms arrayMeasure_dual_cylinder
#print axioms arrayMeasure_unique
#print axioms law_existsUnique

end KM.CoherentFactorLaw
