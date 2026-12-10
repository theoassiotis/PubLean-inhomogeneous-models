module
public import KM.Graphical.GraphicalFDD
public import KM.Graphical.RealSemigroup
public import KM.Graphical.PoissonSkeleton
public import KM.Graphical.BirthDeathIdentification
public import Mathlib.MeasureTheory.Constructions.Projective

                                                                     
                                                                          
                                                                               
                                                                              
                 

                                                        
                                                                            
                                                                         
                                                                           
                                                                            
                                                                             
                                                                                                
                                                                          
                     

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.BirthDeathPaths
open InfiniteFlow GraphicalFDD PoissonSkeleton

abbrev PositivePath := ℝ≥0 → ℤ

def restrictPath (f : ℝ → ℤ) (t : ℝ≥0) : ℤ := f t

theorem restrictPath_measurable : Measurable restrictPath :=
  Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)

def graphProcess (R : Rates) (x : ℤ) (ω : Graphical.Sample) (t : ℝ≥0) : ℤ := flow R 0 t x ω

theorem graphProcess_measurable (R : Rates) (x : ℤ) : Measurable (graphProcess R x) :=
  Measurable.of_eval fun t => flow_measurable R 0 t x

def embeddedProcess (ω : BoundedPaths.Sample) (t : ℝ≥0) : ℤ :=
  embed (BoundedPaths.process t ω)

theorem embeddedProcess_measurable : Measurable embeddedProcess :=
  Measurable.of_eval fun t => (measurable_of_countable embed).comp (BoundedPaths.process_measurable t)

def graphLaw (E : BoundedPaths.Environment) (x : BoundedPaths.State) : Measure PositivePath :=
  (law E.rates).map (graphProcess E.rates (embed x))

def embeddedLaw (E : BoundedPaths.Environment) (x : BoundedPaths.State) : Measure PositivePath :=
  (BoundedPaths.pathLaw E false x).map embeddedProcess

instance graphLaw_probability (E : BoundedPaths.Environment) (x : BoundedPaths.State) :
    IsProbabilityMeasure (graphLaw E x) := by unfold graphLaw; infer_instance
instance embeddedLaw_probability (E : BoundedPaths.Environment) (x : BoundedPaths.State) :
    IsProbabilityMeasure (embeddedLaw E x) := by unfold embeddedLaw; infer_instance

theorem graphLaw_eq_restrict_pathLaw (E : BoundedPaths.Environment) (x : BoundedPaths.State) :
    graphLaw E x = (InfiniteFlow.pathLaw E.rates 0 (embed x)).map restrictPath := by
  rw [InfiniteFlow.pathLaw, Measure.map_map restrictPath_measurable (pathMap_measurable E.rates 0 (embed x))]
  rfl

theorem flow_mem_range_embed (E : BoundedPaths.Environment) (x : BoundedPaths.State)
    (t : ℝ) (ω : Graphical.Sample) : flow E.rates 0 t (embed x) ω ∈ Set.range embed := by
  cases x with
  | none =>
    rw [embed_none,TransitionSemigroup.flow_fixes_negative E (by norm_num : (-1 : ℤ) < 0)]
    exact ⟨none,rfl⟩
  | some n =>
    have h := flow_halfLine_nonneg E (ω := ω) (s := 0) (t := t) (Int.natCast_nonneg n)
    exact ⟨some (flow E.rates 0 t n ω).toNat, by simpa only [embed_some] using Int.toNat_of_nonneg h⟩

def cylinder {n : ℕ} (times : Fin n → ℝ≥0) (a : Fin n → ℤ) : Set PositivePath :=
  {f | ∀ i, f (times i) = a i}

theorem measurableSet_cylinder {n : ℕ} (times : Fin n → ℝ≥0) (a : Fin n → ℤ) :
    MeasurableSet (cylinder times a) := by
  simp only [cylinder,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply (times i)) measurable_const

theorem graphLaw_cylinder (E : BoundedPaths.Environment) (x : BoundedPaths.State) {n : ℕ}
    (times : Fin (n + 1) → ℝ≥0) (ht : Monotone times) (a : Fin (n + 1) → ℤ) :
    graphLaw E x (cylinder times a) = fddMass E.rates times a (embed x) := by
  rw [graphLaw,Measure.map_apply (graphProcess_measurable E.rates (embed x)) (measurableSet_cylinder times a)]
  exact history_probability E times ht a (embed x)

theorem embeddedLaw_cylinder_embed (E : BoundedPaths.Environment) (x : BoundedPaths.State)
    {n : ℕ} (times : Fin (n + 1) → ℝ≥0) (ht : Monotone times)
    (a : Fin (n + 1) → BoundedPaths.State) :
    embeddedLaw E x (cylinder times (embed ∘ a)) =
      ENNReal.ofReal (DetStructures.fdd (BoundedPaths.kernel E false) (DetStructures.delta x)
        (fun i => (times i : ℝ)) a) := by
  rw [embeddedLaw,Measure.map_apply embeddedProcess_measurable (measurableSet_cylinder times (embed ∘ a))]
  have he : embeddedProcess ⁻¹' cylinder times (embed ∘ a) =
      {ω | (fun i => BoundedPaths.process (times i) ω) = a} := by
    ext ω
    simp only [Set.mem_preimage,cylinder,embeddedProcess,Function.comp_apply,Set.mem_ofPred_eq,
      funext_iff,embed_injective.eq_iff]
  rw [he]
  exact BoundedPaths.pathLaw_fdd E false x times ht a

/-- Exact actual transition mass under the explicit cemetery embedding. -/
theorem kernel_mass_embed (E : BoundedPaths.Environment) (t : ℝ≥0)
    (x y : BoundedPaths.State) :
    SiegmundFlow.transition E.rates 0 t (embed x) {embed y} =
      ENNReal.ofReal (BoundedPaths.kernel E false t x y) := by
  calc
    _ = ENNReal.ofReal (RealSemigroup.kernel E.rates t (embed x) (embed y)) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = _ := by
      rw [BirthDeathIdentification.kernel_eq_poisson E t t.2,PoissonSkeleton.kernel_embed]

/-- Exact finite-dimensional coefficient identity using the actual graphical
birth--death kernel theorem, including positive first and repeated times. -/
theorem fddMass_embed (E : BoundedPaths.Environment)
    (x : BoundedPaths.State) {n : ℕ} (times : Fin (n + 1) → ℝ≥0) (ht : Monotone times)
    (a : Fin (n + 1) → BoundedPaths.State) :
    fddMass E.rates times (embed ∘ a) (embed x) =
      ENNReal.ofReal (DetStructures.fdd (BoundedPaths.kernel E false) (DetStructures.delta x)
        (fun i => (times i : ℝ)) a) := by
  simp only [fddMass,Function.comp_apply,kernel_mass_embed E,DetStructures.Path.fdd_delta]
  rw [ENNReal.ofReal_mul, ENNReal.ofReal_prod_of_nonneg]
  · congr 2
    funext i
    rw [NNReal.coe_sub (ht i.castSucc_le_succ)]
  · intro i hi
    exact (BoundedPaths.kernel_stochasticSemigroup E false).1 _
      (sub_nonneg.mpr (show (times i.castSucc : ℝ) ≤ times i.succ from ht i.castSucc_le_succ)) _ _
  · exact (BoundedPaths.kernel_stochasticSemigroup E false).1 _ (times 0).2 _ _

/-- All integer labels, including cemetery and labels outside the embedded
state space, are covered by the actual FDD comparison. -/
theorem cylinder_eq (E : BoundedPaths.Environment)
    (x : BoundedPaths.State) {n : ℕ} (times : Fin (n + 1) → ℝ≥0) (ht : Monotone times)
    (a : Fin (n + 1) → ℤ) :
    graphLaw E x (cylinder times a) = embeddedLaw E x (cylinder times a) := by
  by_cases ha : ∀ i, a i ∈ Set.range embed
  · choose b hb using ha
    have he : a = embed ∘ b := funext fun i => (hb i).symm
    rw [he,graphLaw_cylinder E x times ht,embeddedLaw_cylinder_embed E x times ht]
    exact fddMass_embed E x times ht b
  · obtain ⟨i,hi⟩ := not_forall.mp ha
    rw [graphLaw,embeddedLaw,Measure.map_apply (graphProcess_measurable E.rates (embed x))
      (measurableSet_cylinder times a),Measure.map_apply embeddedProcess_measurable (measurableSet_cylinder times a)]
    have hg : graphProcess E.rates (embed x) ⁻¹' cylinder times a = ∅ := by
      ext ω
      simp only [Set.mem_preimage,cylinder,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_forall]
      exact ⟨i,fun h => hi (h ▸ flow_mem_range_embed E x (times i) ω)⟩
    have hb : embeddedProcess ⁻¹' cylinder times a = ∅ := by
      ext ω
      simp only [Set.mem_preimage,cylinder,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_forall]
      exact ⟨i,fun h => hi ⟨BoundedPaths.process (times i) ω,h⟩⟩
    rw [hg,hb,measure_empty,measure_empty]

/-- Finite ordered point cylinders determine a probability measure on the
nonnegative-time evaluation path space. -/
theorem measure_eq_of_ordered_cylinders (μ ν : Measure PositivePath)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : ∀ (n : ℕ) (times : Fin (n + 1) → ℝ≥0), Monotone times →
      ∀ a : Fin (n + 1) → ℤ, μ (cylinder times a) = ν (cylinder times a)) : μ = ν := by
  let P : (I : Finset ℝ≥0) → Measure (I → ℤ) := fun I => μ.map I.restrict
  let (I : Finset ℝ≥0) : IsFiniteMeasure (P I) := by dsimp [P]; infer_instance
  apply IsProjectiveLimit.unique (P := P) (fun I => rfl)
  intro I
  change ν.map I.restrict = μ.map I.restrict
  symm
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton a),
    Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton a)]
  by_cases hI : I.card = 0
  · have he : (I.restrict : PositivePath → (I → ℤ)) ⁻¹' ({a} : Set (I → ℤ)) = Set.univ := by
      ext f
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_univ,iff_true]
      funext i
      exact False.elim (by simpa [Finset.card_eq_zero.mp hI] using i.2)
    rw [he,measure_univ,measure_univ]
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hI
    let e : Fin (n + 1) ≃o I := I.orderIsoOfFin hn
    let times : Fin (n + 1) → ℝ≥0 := fun i => (e i).val
    have ht : Monotone times := fun i j hij => e.monotone hij
    have he : (I.restrict : PositivePath → (I → ℤ)) ⁻¹' ({a} : Set (I → ℤ)) = cylinder times (fun i => a (e i)) := by
      ext f
      simp only [Set.mem_preimage,Set.mem_singleton_iff,funext_iff,Finset.restrict_def,
        cylinder,Set.mem_ofPred_eq]
      constructor
      · intro h i
        exact h (e i)
      · intro h i
        obtain ⟨j,rfl⟩ := e.surjective i
        exact h j
    rw [he]
    exact hc n times ht _

/-- The actual graphical path law is the explicit cemetery-embedded actual
birth--death path law on the nonnegative-time evaluation path space. -/
theorem pathLaw_eq (E : BoundedPaths.Environment)
    (x : BoundedPaths.State) :
    (InfiniteFlow.pathLaw E.rates 0 (embed x)).map restrictPath = embeddedLaw E x := by
  rw [← graphLaw_eq_restrict_pathLaw]
  apply measure_eq_of_ordered_cylinders
  intro n times ht a
  exact cylinder_eq E x times ht a

/-- Equality of all finite observation laws follows on the common product
path space, without an ordering restriction on the observation times. -/
theorem finiteObservationLaw_eq (E : BoundedPaths.Environment)
    (x : BoundedPaths.State)
    {n : ℕ} (times : Fin n → ℝ≥0) :
    (InfiniteFlow.pathLaw E.rates 0 (embed x)).map (fun f i => f (times i : ℝ)) =
      (BoundedPaths.pathLaw E false x).map
        (fun ω i => embed (BoundedPaths.process (times i) ω)) := by
  have hm : Measurable (fun f : PositivePath => fun i : Fin n => f (times i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (times i)
  have h := congrArg (fun μ : Measure PositivePath => μ.map (fun f i => f (times i)))
    (pathLaw_eq E x)
  rw [Measure.map_map hm restrictPath_measurable,embeddedLaw,
    Measure.map_map hm embeddedProcess_measurable] at h
  exact h

/-- Source live-state specialization, with the actual Poisson-clock path
law displayed explicitly on the right. -/
theorem original_pathLaw_eq (E : BoundedPaths.Environment) (x : ℕ) :
    (InfiniteFlow.pathLaw E.rates 0 (x : ℤ)).map restrictPath =
      (BoundedPaths.pathLaw E false (some x)).map embeddedProcess :=
  pathLaw_eq E (some x)

#print axioms kernel_mass_embed
#print axioms cylinder_eq
#print axioms measure_eq_of_ordered_cylinders
#print axioms pathLaw_eq
#print axioms finiteObservationLaw_eq

end KM.Graphical.BirthDeathPaths
