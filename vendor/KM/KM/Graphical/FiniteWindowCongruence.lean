module
public import KM.Graphical.NaturalGraphicalStabilization
public import KM.Graphical.NaturalIndependentPaths

                                                                   
                                                                           
                                                                      
                                                                  
                                                                         
                                                                
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.Graphical.FiniteWindowCongruence
open FiniteArrows FiniteFlow InfiniteFlow NaturalGraphicalStabilization FiniteLyapunov

theorem run_filter_of_prefixes (A : List Arrow) (sites : Finset ℤ) (x : ℤ)
    (h : ∀ n, run (A.take n) x ∈ sites) :
    run A x = run (A.filter (fun a => decide (a.site ∈ sites))) x := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih =>
    have hx : x ∈ sites := by simpa using h 0
    by_cases ha : a.site ∈ sites
    · simp only [List.filter_cons,ha,decide_true,↓reduceIte,run_cons]
      apply ih
      intro n
      simpa only [List.take_succ_cons,run_cons] using h (n+1)
    · have hfix : update a x = x := by
        have hne : x ≠ a.site := fun he => ha (he ▸ hx)
        simp [update,hne]
      simp only [List.filter_cons,ha,decide_false,Bool.false_eq_true,↓reduceIte,run_cons,hfix]
      apply ih
      intro n
      simpa only [List.take_succ_cons,run_cons,hfix] using h (n+1)

/-- If the larger actual driver stays in the small window, all discarded
arrows are inactive along its complete trajectory. -/
theorem finite_congr_of_large_stays {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    {small large : Finset ℤ} (hsub : small ⊆ large) (s t : ℝ) (hst : s ≤ t) (x : ℤ)
    (hstay : ∀ u, s ≤ u → u ≤ t → finite R large s u x ω ∈ small) :
    finite R large s t x ω = finite R small s t x ω := by
  let A := siteEvents R large s t ω
  have hf : A.filter (fun a => decide (a.2.site ∈ small)) = siteEvents R small s t ω := by
    rw [← siteEvents_restrict hn hsub le_rfl le_rfl]
    apply List.filter_congr
    intro a ha
    have hw := (mem_siteEvents_iff R large s t ω a).mp ha
    simp only [hw.2.1,hw.2.2.1,and_true]
  rw [finite_eq_run hn,finite_eq_run hn,← hf]
  have hmap : (A.map Prod.snd).filter (fun a : Arrow => decide (a.site ∈ small)) =
      (A.filter (fun a => decide (a.2.site ∈ small))).map Prod.snd := List.filter_map
  change run (A.map Prod.snd) x = run ((A.filter (fun a => decide (a.2.site ∈ small))).map Prod.snd) x
  rw [← hmap]
  apply run_filter_of_prefixes
  intro n
  obtain ⟨u,hsu,hut,he⟩ := prefix_realized A (siteEvents_strict hn large s t) s t hst
    (fun a ha => ((mem_siteEvents_iff R large s t ω a).mp ha).2.1)
    (fun a ha => ((mem_siteEvents_iff R large s t ω a).mp ha).2.2.1) n
  have hlarge : A.take n = siteEvents R large s u ω := by
    rw [he,← siteEvents_restrict hn (show large ⊆ large from fun z hz => hz) le_rfl hut]
    apply List.filter_congr
    intro a ha
    have hw := (mem_siteEvents_iff R large s t ω a).mp ha
    simp [hw.1,hw.2.1]
  rw [← List.map_take,hlarge,← finite_eq_run hn]
  exact hstay u hsu hut

/-- Exact two-sided safe-window comparison for actual finite drivers. -/
theorem finite_window_iff {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    {small large : Finset ℤ} (hsub : small ⊆ large) (t : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    (∀ u, 0 ≤ u → u ≤ t → finite R large 0 u x ω ∈ small) ↔
      finite R small 0 t x ω ∈ small ∧
      (∀ u, 0 ≤ u → u ≤ t → finite R large 0 u x ω = finite R small 0 u x ω) := by
  constructor
  · intro h
    have he (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
        finite R large 0 u x ω = finite R small 0 u x ω :=
      finite_congr_of_large_stays hn hsub 0 u hu x (fun v hv hvu => h v hv (hvu.trans hut))
    exact ⟨(he t ht le_rfl) ▸ h t ht le_rfl,he⟩
  · rintro ⟨hend,he⟩ u hu hut
    rw [he u hu hut]
    exact (finite_survival_iff_stays hn small x t ht).mp hend u hu hut

/-- A surviving small finite driver identifies the total infinite flow
throughout the horizon, for arbitrary rates with a regular actual sample. -/
theorem flow_eq_of_finite_survival {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n : ℤ)
    (hsurv : finite R (box B) 0 t n ω ∈ box B) :
    ∀ u, 0 ≤ u → u ≤ t → flow R 0 u n ω = finite R (box B) 0 u n ω := by
  intro u hu hut
  apply flow_eq_of_eventually
  refine ⟨B,fun C hC => ?_⟩
  have hsub : box B ⊆ box C := by
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    constructor <;> omega
  exact finite_congr_of_survival hn hsub t ht n hsurv u hu hut

/-- The actual infinite graphical flow remains in a fixed box iff the
finite driver survives there; on that event the complete horizon paths
are equal. This includes both directions, not just small-driver survival. -/
theorem ae_flow_window_iff (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∀ᵐ ω ∂law R,
      (∀ u, 0 ≤ u → u ≤ t → flow R 0 u n ω ∈ box B) ↔
        finite R (box B) 0 t n ω ∈ box B ∧
        (∀ u, 0 ≤ u → u ≤ t → flow R 0 u n ω = finite R (box B) 0 u n ω) := by
  filter_upwards [ae_noSimultaneous R,ae_horizon_stabilization R hR hL hN t ht n] with ω hn hω
  obtain ⟨C,_,hstab,hflow⟩ := hω
  let D := max B C
  have hsub : box B ⊆ box D := by
    intro z hz
    simp only [box,Finset.mem_Icc] at hz ⊢
    dsimp only [D]
    constructor <;> omega
  have he (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
      flow R 0 u n ω = finite R (box D) 0 u n ω := by
    exact (hflow u hu hut).trans (hstab D (le_max_right _ _) u hu hut).symm
  have hf := finite_window_iff hn hsub t ht (n : ℤ)
  constructor
  · intro h
    obtain ⟨hend,hpath⟩ := hf.mp (fun u hu hut => he u hu hut ▸ h u hu hut)
    exact ⟨hend, fun u hu hut => (he u hu hut).trans (hpath u hu hut)⟩
  · rintro ⟨hend,hpath⟩ u hu hut
    rw [hpath u hu hut]
    exact (finite_survival_iff_stays hn (box B) (n : ℤ) t ht).mp hend u hu hut

/-- Exact natural-rate window survival equivalence, retaining the entire
closed real-time horizon and allowing arbitrary finite initial coordinates. -/
theorem ae_flow_window_iff_endpoint (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∀ᵐ ω ∂law R,
      (∀ u, 0 ≤ u → u ≤ t → flow R 0 u n ω ∈ box B) ↔
        finite R (box B) 0 t n ω ∈ box B := by
  filter_upwards [ae_noSimultaneous R,ae_flow_window_iff R hR hL hN B t ht n] with ω hn hω
  constructor
  · exact fun h => (hω.mp h).1
  · intro h
    exact hω.mpr ⟨h,flow_eq_of_finite_survival hn B t ht n h⟩

/-- Actual independent product samples admit the finite-window endpoint/
noncollision comparison simultaneously in every coordinate. This is a
pathwise event equivalence, not an assumed probabilistic identification. -/
theorem ae_independent_window_event (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {N : ℕ} (x : Fin N → ℕ) (B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y : Fin N → ℤ) (hy : ∀ i, y i ∈ box B) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R N,
      (NaturalIndependentPaths.process R x t ω = y ∧
        ∀ u, 0 ≤ u → u ≤ t → StrictMono (NaturalIndependentPaths.process R x u ω) ∧
          ∀ i, NaturalIndependentPaths.process R x u ω i ∈ box B) ↔
      ((fun i => finite R (box B) 0 t (x i) (ω i)) = y ∧
        ∀ u, 0 ≤ u → u ≤ t → StrictMono (fun i => finite R (box B) 0 u (x i) (ω i))) := by
  have hi (i : Fin N) : ∀ᵐ ω ∂NaturalIndependentPaths.law R N,
      NoSimultaneous R (ω i) ∧
      ((∀ u, 0 ≤ u → u ≤ t → flow R 0 u (x i) (ω i) ∈ box B) ↔
        finite R (box B) 0 t (x i) (ω i) ∈ box B) := by
    exact (measurePreserving_eval (fun _ : Fin N => law R) i).quasiMeasurePreserving.ae
      ((ae_noSimultaneous R).and (ae_flow_window_iff_endpoint R hR hL hN B t ht (x i)))
  have ha := ae_all_iff.mpr hi
  filter_upwards [ha] with ω hω
  constructor
  · rintro ⟨hend,hpath⟩
    have he (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
        NaturalIndependentPaths.process R x u ω =
          (fun i => finite R (box B) 0 u (x i) (ω i)) := by
      funext i
      exact flow_eq_of_finite_survival (hω i).1 B t ht (x i)
        ((hω i).2.mp (fun v hv hvt => (hpath v hv hvt).2 i)) u hu hut
    exact ⟨(he t ht le_rfl) ▸ hend,fun u hu hut => (he u hu hut) ▸ (hpath u hu hut).1⟩
  · rintro ⟨hend,hpath⟩
    have hsurv (i : Fin N) : finite R (box B) 0 t (x i) (ω i) ∈ box B :=
      (congrFun hend i).symm ▸ hy i
    have he (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
        NaturalIndependentPaths.process R x u ω =
          (fun i => finite R (box B) 0 u (x i) (ω i)) := by
      funext i
      exact flow_eq_of_finite_survival (hω i).1 B t ht (x i) (hsurv i) u hu hut
    refine ⟨(he t ht le_rfl).trans hend,fun u hu hut => ⟨?_,?_⟩⟩
    · rw [he u hu hut]
      exact hpath u hu hut
    · intro i
      exact (hω i).2.mpr (hsurv i) u hu hut

#print axioms flow_eq_of_finite_survival
#print axioms ae_flow_window_iff_endpoint
#print axioms ae_independent_window_event
#print axioms run_filter_of_prefixes
#print axioms finite_congr_of_large_stays
#print axioms finite_window_iff
#print axioms ae_flow_window_iff
end KM.Graphical.FiniteWindowCongruence
