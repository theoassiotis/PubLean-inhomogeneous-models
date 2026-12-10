module
public import KM.Graphical.FlowShift
public import KM.Graphical.NaturalCoalescingFamily

                                                                           
                                                                      
                                                                            
                                                                              

                                                              
                                                                         
                                                                         
                                                                               
  
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalFlowStationarity
open InfiniteFlow FlowShift NaturalGraphicalStabilization

/-- Identical finite-driver sequences have the same total selected limit,
even on the exceptional samples where neither sequence stabilizes. -/
theorem flow_congr_finite {R R' : Rates} {ω ν : Sample} {s t a b : ℝ} {x y : ℤ}
    (h : ∀ N : ℕ, finite R (box N) s t x ω=finite R' (box N) a b y ν) :
    flow R s t x ω=flow R' a b y ν := by
  have hs (N : ℕ) : Stable R s t x ω N ↔ Stable R' a b y ν N := by
    simp only [Stable,h]
  have hf : Nat.find (exists_stable_or_no_stable R s t x ω)=
      Nat.find (exists_stable_or_no_stable R' a b y ν) := by
    apply Nat.find_congr'
    intro n
    simp only [hs]
  unfold flow
  rw [hf]
  exact h _

/-- The finite-clock translation determines the total flow without any
global bounded-rate or nonexplosion assumption. -/
theorem flow_translation {R : Rates} {ω : Sample} {s a b : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hg : ∀ k, DetStructures.Path.Clock.GoodClock (ω k)) (hn : NoSimultaneous R ω)
    (x : ℤ) : flow R a b x (futureSample s ω)=flow R (s+a) (s+b) x ω := by
  exact flow_congr_finite fun N => FlowShift.finite_translation hs ha hg hn (box N) x

/-- One clock-regularity event gives translation for all nonnegative shifts
and starting times, without claiming that every selected flow is proper. -/
theorem ae_flow_translation (R : Rates) :
    ∀ᵐ ω ∂law R, ∀ s a b : ℝ, 0 ≤ s → 0 ≤ a → ∀ x,
      flow R a b x (futureSample s ω)=flow R (s+a) (s+b) x ω := by
  filter_upwards [ae_all_good R,ae_noSimultaneous R] with ω hg hn
  exact fun s a b hs ha x => flow_translation hs ha hg hn x

/-- Stationarity of the actual complete nonnegative-time selected flow
field follows from the law-preserving clock transformation. -/
theorem positiveFlowMap_stationary (R : Rates) {s : ℝ} (hs : 0 ≤ s) :
    (law R).map (shiftedPositiveFlowMap R s)=(law R).map (positiveFlowMap R) := by
  have he : (positiveFlowMap R ∘ futureSample s) =ᵐ[law R] shiftedPositiveFlowMap R s := by
    filter_upwards [ae_flow_translation R] with ω hω
    funext a b x
    exact hω s a b hs a.2 x
  calc
    _ = (law R).map (positiveFlowMap R ∘ futureSample s) := Measure.map_congr he.symm
    _ = ((law R).map (futureSample s)).map (positiveFlowMap R) :=
      (Measure.map_map (positiveFlowMap_measurable R) (futureSample_measurable s)).symm
    _ = _ := by rw [map_futureSample R hs]

/-- Actual relative trajectory read from the shared source clock sample. -/
def relativePathMap (R : Rates) (s : ℝ≥0) (n : ℕ) : Sample → (ℝ≥0 → ℤ) :=
  fun ω t => flow R s ((s : ℝ)+t) n ω

theorem relativePathMap_measurable (R : Rates) (s : ℝ≥0) (n : ℕ) :
    Measurable (relativePathMap R s n) :=
  Measurable.of_eval fun t => flow_measurable R s ((s : ℝ)+t) n

def relativePathLaw (R : Rates) (s : ℝ≥0) (n : ℕ) : Measure (ℝ≥0 → ℤ) :=
  (law R).map (relativePathMap R s n)

instance relativePathLaw_probability (R : Rates) (s : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (relativePathLaw R s n) := by
  unfold relativePathLaw
  infer_instance

/-- Whole relative path-law equality, rather than only equality of its
single-time marginals. Natural-rate source FDDs can therefore be transported. -/
theorem relativePathLaw_eq (R : Rates) (s : ℝ≥0) (n : ℕ) :
    relativePathLaw R s n=NaturalGraphicalFDD.pathLaw R n := by
  have he : (NaturalGraphicalFDD.pathMap R n ∘ futureSample s) =ᵐ[law R]
      relativePathMap R s n := by
    filter_upwards [ae_flow_translation R] with ω hω
    funext t
    simpa only [Function.comp_def,NaturalGraphicalFDD.pathMap,relativePathMap,add_zero]
      using hω s 0 t s.2 le_rfl n
  unfold relativePathLaw
  calc
    _ = (law R).map (NaturalGraphicalFDD.pathMap R n ∘ futureSample s) :=
      Measure.map_congr he.symm
    _ = ((law R).map (futureSample s)).map (NaturalGraphicalFDD.pathMap R n) :=
      (Measure.map_map (NaturalGraphicalFDD.pathMap_measurable R n)
        (futureSample_measurable s)).symm
    _ = (law R).map (NaturalGraphicalFDD.pathMap R n) :=
      congrArg (fun μ : Measure Sample => μ.map (NaturalGraphicalFDD.pathMap R n))
        (map_futureSample R s.2)
    _ = _ := rfl

/-- The actual complete relative path has the literal source FDDs under
the original natural-boundary hypotheses, for each deterministic start. -/
theorem relativePathLaw_fdd (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (s : ℝ≥0) {k : ℕ} (times : Fin (k+1) → ℝ≥0) (ht : Monotone times)
    (a : Fin (k+1) → ℕ) (n : ℕ) :
    relativePathLaw R s n {f | ∀ i, f (times i)=(a i : ℤ)}=
      ENNReal.ofReal (NaturalGraphicalFDD.fddWeight R times a n) := by
  rw [relativePathLaw_eq]
  exact NaturalGraphicalFDD.pathLaw_fdd R hR hL hN times ht a n

/-- For each deterministic nonnegative starting time, one event supplies
actual initial values, nonnegativity and càdlàg relative real-time paths for
all natural labels. The exceptional event may depend on the starting time. -/
theorem ae_relative_path_properties (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (s : ℝ≥0) :
    ∀ᵐ ω ∂law R, ∀ n : ℕ,
      relativePathMap R s n ω 0=(n : ℤ) ∧
      (∀ t : ℝ, 0 ≤ flow R s ((s : ℝ)+t) n ω) ∧
      IsCadlag (fun t : ℝ => flow R s ((s : ℝ)+t) n ω) := by
  have ha : ∀ᵐ ω ∂law R, ForwardGood R (futureSample s ω) := by
    apply ae_of_ae_map (futureSample_measurable s).aemeasurable
    rw [map_futureSample R (s := (s : ℝ)) s.2]
    exact ae_forwardGood R hR hL hN
  filter_upwards [ha,ae_flow_translation R] with ω hg he
  intro n
  have hpath : (fun t : ℝ => flow R s ((s : ℝ)+t) n ω)=
      (fun t : ℝ => flow R 0 t n (futureSample s ω)) := by
    funext t
    symm
    simpa only [add_zero] using he s 0 t s.2 le_rfl n
  refine ⟨?_,?_,?_⟩
  · simp only [relativePathMap,NNReal.coe_zero,add_zero,flow_same_time]
  · intro t
    rw [congrFun hpath t]
    exact NaturalGraphicalFDD.forward_flow_nonneg hR hL hg n t
  · rw [hpath]
    exact forward_flow_isCadlag hg n

/-- The natural coalescing family observed relative to one deterministic
start, using the same full shared clock sample for every label. -/
def relativeFamilyMap (R : Rates) (s : ℝ≥0) : Sample → (ℝ≥0 → ℕ → ℤ) :=
  fun ω t n => flow R s ((s : ℝ)+t) n ω

theorem relativeFamilyMap_measurable (R : Rates) (s : ℝ≥0) :
    Measurable (relativeFamilyMap R s) :=
  Measurable.of_eval fun t => Measurable.of_eval fun n =>
    flow_measurable R s ((s : ℝ)+t) n

def relativeFamilyLaw (R : Rates) (s : ℝ≥0) : Measure (ℝ≥0 → ℕ → ℤ) :=
  (law R).map (relativeFamilyMap R s)

instance relativeFamilyLaw_probability (R : Rates) (s : ℝ≥0) :
    IsProbabilityMeasure (relativeFamilyLaw R s) := by
  unfold relativeFamilyLaw
  infer_instance

/-- Joint stationarity retains the full coalescing coupling across labels,
not just its individual coordinate path laws. -/
theorem relativeFamilyLaw_eq (R : Rates) (s : ℝ≥0) :
    relativeFamilyLaw R s=NaturalCoalescingFamily.familyLaw R := by
  have he : (NaturalCoalescingFamily.familyMap R ∘ futureSample s) =ᵐ[law R]
      relativeFamilyMap R s := by
    filter_upwards [ae_flow_translation R] with ω hω
    funext t n
    simpa only [Function.comp_def,NaturalCoalescingFamily.familyMap,relativeFamilyMap,add_zero]
      using hω s 0 t s.2 le_rfl n
  unfold relativeFamilyLaw
  calc
    _ = (law R).map (NaturalCoalescingFamily.familyMap R ∘ futureSample s) :=
      Measure.map_congr he.symm
    _ = ((law R).map (futureSample s)).map (NaturalCoalescingFamily.familyMap R) :=
      (Measure.map_map (NaturalCoalescingFamily.familyMap_measurable R)
        (futureSample_measurable s)).symm
    _ = (law R).map (NaturalCoalescingFamily.familyMap R) :=
      congrArg (fun μ : Measure Sample => μ.map (NaturalCoalescingFamily.familyMap R))
        (map_futureSample R s.2)
    _ = _ := rfl

/-- Actual order preservation and permanent coalescence for all natural
labels, on one event for each fixed nonnegative deterministic start. -/
theorem ae_relative_coalescing (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) (s : ℝ≥0) :
    ∀ᵐ ω ∂law R,
      (∀ t : ℝ≥0, Monotone (relativeFamilyMap R s ω t)) ∧
      (∀ u t : ℝ≥0, u ≤ t → ∀ n m : ℕ,
        relativeFamilyMap R s ω u n=relativeFamilyMap R s ω u m →
        relativeFamilyMap R s ω t n=relativeFamilyMap R s ω t m) := by
  have ha : ∀ᵐ ω ∂law R, NaturalCoalescingFamily.FamilyGood R (futureSample s ω) := by
    apply ae_of_ae_map (futureSample_measurable s).aemeasurable
    rw [map_futureSample R (s := (s : ℝ)) s.2]
    exact NaturalCoalescingFamily.ae_familyGood R hR hL hN
  filter_upwards [ha,ae_flow_translation R] with ω hg he
  have hfamily : relativeFamilyMap R s ω=NaturalCoalescingFamily.familyMap R (futureSample s ω) := by
    funext t n
    symm
    simpa only [relativeFamilyMap,NaturalCoalescingFamily.familyMap,add_zero]
      using he s 0 t s.2 le_rfl n
  rw [hfamily]
  exact ⟨NaturalCoalescingFamily.family_monotone hg,
    fun u t hut n m hm => NaturalCoalescingFamily.family_permanent_coalescence hg u t hut n m hm⟩

end KM.Graphical.NaturalFlowStationarity
