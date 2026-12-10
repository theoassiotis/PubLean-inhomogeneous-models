module
public import KM.Graphical.NaturalIndependentPaths
public import KM.Graphical.FiniteClockLocality
public import KM.BoundedRateLocalization
public import KM.Graphical.BirthDeathPaths
public import KM.KilledProduct

                                                                        
                                                                           
                                                                      
                                                                  
                                                             
                                                                            
                                                        
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.Graphical.IndependentFiniteLocality

/-- Coordinate-first complete independent finite-driver trajectories. -/
def paths (R : Rates) (sites : Finset ℤ) {N : ℕ} (x : Fin N → ℤ)
    (ω : NaturalIndependentPaths.Sample N) : Fin N → ℝ≥0 → ℤ :=
  fun i => FiniteClockLocality.trajectory R sites (x i) (ω i)

theorem paths_measurable (R : Rates) (sites : Finset ℤ) {N : ℕ} (x : Fin N → ℤ) :
    Measurable (paths R sites x) :=
  Measurable.of_eval fun i => (FiniteClockLocality.trajectory_measurable R sites (x i)).comp
    (measurable_pi_apply i)

theorem paths_law_eq_product (R : Rates) (sites : Finset ℤ) {N : ℕ} (x : Fin N → ℤ) :
    (NaturalIndependentPaths.law R N).map (paths R sites x) =
      Measure.pi (fun i => (law R).map (FiniteClockLocality.trajectory R sites (x i))) := by
  exact Measure.pi_map_pi (fun i =>
    (FiniteClockLocality.trajectory_measurable R sites (x i)).aemeasurable)

/-- Whole independent path-law locality, with no positivity, natural-boundary
or global-boundedness assumption. -/
theorem paths_law_eq (R R' : Rates) (sites : Finset ℤ)
    (hr : ∀ z ∈ sites, ∀ d, channelRate R z d = channelRate R' z d)
    {N : ℕ} (x : Fin N → ℤ) :
    (NaturalIndependentPaths.law R N).map (paths R sites x) =
      (NaturalIndependentPaths.law R' N).map (paths R' sites x) := by
  rw [paths_law_eq_product, paths_law_eq_product]
  congr 1
  funext i
  exact FiniteClockLocality.trajectoryLaw_eq R R' sites hr (x i)

/-- Actual localizations retain every graphical channel in the selected
symmetric box, including erased negative-site channels. -/
theorem channelRate_localized_box {R : Rates} (hL : R.lattice = .halfLine)
    (B C : ℕ) (hBC : B ≤ C) (z : ℤ) (hz : z ∈ InfiniteFlow.box B) (d : Direction) :
    channelRate R z d = channelRate (BoundedRateLocalization.localizedRates R C) z d := by
  have hzC : z ≤ C := by
    have hzB := (Finset.mem_Icc.mp hz).2
    exact hzB.trans (by exact_mod_cast hBC)
  by_cases hz0 : 0 ≤ z
  · have hRz : InLattice R.lattice z := by simp [InLattice, hL, hz0]
    have hCz : InLattice (BoundedRateLocalization.localizedRates R C).lattice z := by
      simp [InLattice, hz0]
    cases d <;> simp only [channelRate, hRz, hCz, ite_true]
    · exact (BoundedRateLocalization.localizedRates_birth R C z hz0 hzC).symm
    · exact (BoundedRateLocalization.localizedRates_death R C z hz0 hzC).symm
  · have hRz : ¬ InLattice R.lattice z := by simp [InLattice, hL, hz0]
    have hCz : ¬ InLattice (BoundedRateLocalization.localizedRates R C).lattice z := by
      simp [InLattice, hz0]
    simp only [channelRate, hRz, hCz, ite_false]

/-- Whole independent finite-driver paths have exactly the law obtained
from the explicitly constructed bounded extension; no path identification
premise or boundedness premise on the original rates occurs. -/
theorem paths_law_eq_localized {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B C : ℕ) (hBC : B ≤ C)
    {N : ℕ} (x : Fin N → ℤ) :
    (NaturalIndependentPaths.law R N).map (paths R (InfiniteFlow.box B) x) =
      (NaturalIndependentPaths.law (BoundedRateLocalization.environment R hR hL C).rates N).map
        (paths (BoundedRateLocalization.environment R hR hL C).rates (InfiniteFlow.box B) x) := by
  exact paths_law_eq R _ (InfiniteFlow.box B) (fun z hz d =>
    channelRate_localized_box hL B C hBC z hz d) x

/-- Independent finite families inherit actual uniform-in-time stabilization
on every fixed compact horizon from the constructed natural graphical flow. -/
theorem ae_joint_horizon_stabilization (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {N : ℕ} (x : Fin N → ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R N, ∃ B : ℕ,
      ∀ C ≥ B, ∀ u, 0 ≤ u → u ≤ T → ∀ i : Fin N,
        InfiniteFlow.finite R (InfiniteFlow.box C) 0 u (x i) (ω i) =
          NaturalIndependentPaths.process R x u ω i := by
  have hi (i : Fin N) : ∀ᵐ ω ∂NaturalIndependentPaths.law R N,
      ∃ B : ℕ, ∀ C ≥ B, ∀ u, 0 ≤ u → u ≤ T →
        InfiniteFlow.finite R (InfiniteFlow.box C) 0 u (x i) (ω i) =
          NaturalIndependentPaths.process R x u ω i := by
    have h := (measurePreserving_eval (fun _ : Fin N => law R) i).quasiMeasurePreserving.ae
      (NaturalGraphicalStabilization.ae_horizon_stabilization R hR hL hN T hT (x i))
    filter_upwards [h] with ω hω
    obtain ⟨B, _, hB, hf⟩ := hω
    refine ⟨B, fun C hC u hu huT => ?_⟩
    exact (hB C hC u hu huT).trans (hf u hu huT).symm
  have ha : ∀ᵐ ω ∂NaturalIndependentPaths.law R N, ∀ i : Fin N,
      ∃ B : ℕ, ∀ C ≥ B, ∀ u, 0 ≤ u → u ≤ T →
        InfiniteFlow.finite R (InfiniteFlow.box C) 0 u (x i) (ω i) =
          NaturalIndependentPaths.process R x u ω i := (ae_all_iff.mpr hi)
  filter_upwards [ha] with ω hω
  choose B hB using hω
  refine ⟨Finset.univ.sup B, fun C hC u hu huT i => ?_⟩
  exact hB i C ((Finset.le_sup (Finset.mem_univ i)).trans hC) u hu huT

/-- The whole independent bounded graphical family has the actual product
Poisson-clock birth-death path law after the cemetery embedding. -/
theorem bounded_graphical_product_law (E : BoundedPaths.Environment)
    {N : ℕ} (x : Fin N → ℕ) :
    (NaturalIndependentPaths.law E.rates N).map
      (fun ω i => BirthDeathPaths.graphProcess E.rates (x i) (ω i)) =
    (Measure.pi (fun i => BoundedPaths.pathLaw E false (some (x i)))).map
      (fun ω i => BirthDeathPaths.embeddedProcess (ω i)) := by
  rw [show NaturalIndependentPaths.law E.rates N = Measure.pi (fun _ : Fin N => law E.rates) from rfl,
    Measure.pi_map_pi (fun i => (BirthDeathPaths.graphProcess_measurable E.rates (x i)).aemeasurable),
    Measure.pi_map_pi (fun _ => BirthDeathPaths.embeddedProcess_measurable.aemeasurable)]
  congr 1
  funext i
  exact (BirthDeathPaths.graphLaw_eq_restrict_pathLaw E (some (x i))).trans
    (BirthDeathPaths.pathLaw_eq E (some (x i)))

/-- A measurable full-path noncollision/endpoint observation. The terminal
endpoint is retained separately; rational observations include both ends. -/
def killedObservation {N : ℕ} (t : ℝ) (y : Fin N → ℤ) :
    Set (Fin N → ℝ≥0 → ℤ) :=
  {f | (fun i => f i t.toNNReal) = y ∧
    StrictMono (fun i => f i t.toNNReal) ∧
    ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t →
      StrictMono (fun i => f i (q : ℝ).toNNReal)}

theorem measurableSet_killedObservation {N : ℕ} (t : ℝ) (y : Fin N → ℤ) :
    MeasurableSet (killedObservation t y) := by
  have hm (s : ℝ≥0) : Measurable (fun f : Fin N → ℝ≥0 → ℤ => fun i => f i s) :=
    Measurable.of_eval fun i => (measurable_pi_apply s).comp (measurable_pi_apply i)
  have hs (s : ℝ≥0) : MeasurableSet {f : Fin N → ℝ≥0 → ℤ | StrictMono (fun i => f i s)} :=
    hm s ((Set.to_countable {v : Fin N → ℤ | StrictMono v}).measurableSet)
  have hq (q : ℚ) : MeasurableSet {f : Fin N → ℝ≥0 → ℤ |
      0 ≤ (q : ℝ) → (q : ℝ) ≤ t → StrictMono (fun i => f i (q : ℝ).toNNReal)} := by
    by_cases h0 : 0 ≤ (q : ℝ)
    · by_cases ht : (q : ℝ) ≤ t
      · simpa only [h0,ht,true_implies] using hs (q : ℝ).toNNReal
      · simp only [ht,IsEmpty.forall_iff,implies_true,Set.ofPred_true]
        exact MeasurableSet.univ
    · simp only [h0,IsEmpty.forall_iff,Set.ofPred_true]
      exact MeasurableSet.univ
  have heq : {f : Fin N → ℝ≥0 → ℤ | ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t →
      StrictMono (fun i => f i (q : ℝ).toNNReal)} =
      ⋂ q : ℚ, {f : Fin N → ℝ≥0 → ℤ | 0 ≤ (q : ℝ) → (q : ℝ) ≤ t →
      StrictMono (fun i => f i (q : ℝ).toNNReal)} := by
    ext f
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
  have hrat : MeasurableSet {f : Fin N → ℝ≥0 → ℤ | ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t →
      StrictMono (fun i => f i (q : ℝ).toNNReal)} := by
    rw [heq]
    exact MeasurableSet.iInter hq
  exact ((hm t.toNNReal) (measurableSet_singleton y)).inter ((hs t.toNNReal).inter hrat)

theorem killedObservation_congr {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {f g : Fin N → ℝ≥0 → ℤ}
    (h : ∀ s : ℝ≥0, (s : ℝ) ≤ t → ∀ i, f i s = g i s) (y : Fin N → ℤ) :
    f ∈ killedObservation t y ↔ g ∈ killedObservation t y := by
  have he : (fun i => f i t.toNNReal) = (fun i => g i t.toNNReal) :=
    funext (h t.toNNReal (by simp only [Real.coe_toNNReal t ht, le_refl]))
  have hq (q : ℚ) (h0 : 0 ≤ (q : ℝ)) (hqt : (q : ℝ) ≤ t) :
      (fun i => f i (q : ℝ).toNNReal) = (fun i => g i (q : ℝ).toNNReal) :=
    funext (h (q : ℝ).toNNReal (by simpa only [Real.coe_toNNReal _ h0]))
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [he]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> refine ⟨h1,h2,?_⟩
  · intro q h0 hqt
    rw [← hq q h0 hqt]
    exact h3 q h0 hqt
  · intro q h0 hqt
    rw [hq q h0 hqt]
    exact h3 q h0 hqt

/-- Finite-driver noncollision/endpoint probabilities converge to the
actual unbounded independent killed path law. This limit uses proved actual
uniform path stabilization, rather than an assumed killed-kernel equality. -/
theorem finite_killedObservation_tendsto (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {N : ℕ} (x : Fin N → ℕ) (t : ℝ) (ht : 0 ≤ t) (y : Fin N → ℤ) :
    Tendsto (fun B : ℕ => ((NaturalIndependentPaths.law R N).map
      (paths R (InfiniteFlow.box B) (fun i => (x i : ℤ)))) (killedObservation t y))
      atTop (𝓝 (NaturalIndependentPaths.killedPathLaw R x t
        {f | f t.toNNReal = y})) := by
  let F : NaturalIndependentPaths.Sample N → Fin N → ℝ≥0 → ℤ :=
    fun ω i u => NaturalIndependentPaths.process R x u ω i
  have hF : Measurable F := Measurable.of_eval fun i =>
    Measurable.of_eval fun u => (measurable_pi_apply i).comp
      (NaturalIndependentPaths.process_measurable R x u)
  let A := F ⁻¹' killedObservation t y
  let As : ℕ → Set (NaturalIndependentPaths.Sample N) := fun B =>
    paths R (InfiniteFlow.box B) (fun i => (x i : ℤ)) ⁻¹' killedObservation t y
  have hA : MeasurableSet A := hF (measurableSet_killedObservation t y)
  have hAs (B : ℕ) : MeasurableSet (As B) :=
    paths_measurable R _ _ (measurableSet_killedObservation t y)
  have hae : ∀ᵐ ω ∂NaturalIndependentPaths.law R N,
      ∀ᶠ B : ℕ in atTop, ω ∈ As B ↔ ω ∈ A := by
    filter_upwards [ae_joint_horizon_stabilization R hR hL hN x t ht] with ω hω
    obtain ⟨B,hB⟩ := hω
    filter_upwards [eventually_ge_atTop B] with C hC
    exact killedObservation_congr ht (fun u hu i => hB C hC u u.coe_nonneg hu i) y
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hAs hae
  have htarget : NaturalIndependentPaths.law R N A =
      NaturalIndependentPaths.killedPathLaw R x t {f | f t.toNNReal = y} := by
    have hm : MeasurableSet {f : ℝ≥0 → Fin N → ℤ | f t.toNNReal = y} := by
      exact measurableSet_eq_fun (measurable_pi_apply t.toNNReal) measurable_const
    rw [NaturalIndependentPaths.killedPathLaw_apply R x t _ hm]
    congr 1
    ext ω
    change (F ω ∈ killedObservation t y) ↔
      NaturalIndependentPaths.pathMap R x ω t.toNNReal = y ∧
      ω ∈ NaturalIndependentPaths.survival R x t
    dsimp only [F,killedObservation,NaturalIndependentPaths.survival,
      NaturalIndependentPaths.pathMap,Set.mem_ofPred_eq]
    simp only [Real.coe_toNNReal t ht]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply forall_congr'
    intro q
    apply imp_congr_right
    intro h0
    simp only [Real.coe_toNNReal _ h0]
  rw [htarget] at hlim
  convert hlim using 1
  funext B
  exact Measure.map_apply (paths_measurable R _ _) (measurableSet_killedObservation t y)

#print axioms bounded_graphical_product_law
#print axioms measurableSet_killedObservation
#print axioms killedObservation_congr
#print axioms finite_killedObservation_tendsto
#print axioms channelRate_localized_box
#print axioms paths_law_eq_localized
#print axioms paths_measurable
#print axioms paths_law_eq_product
#print axioms paths_law_eq
#print axioms ae_joint_horizon_stabilization
end KM.Graphical.IndependentFiniteLocality
