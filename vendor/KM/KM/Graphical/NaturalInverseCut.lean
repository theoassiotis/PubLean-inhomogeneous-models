module
public import KM.Graphical.NaturalProperFlow
/-! Actual backward inverse-cut duality for natural source rates on both
lattices, simultaneously at every nonnegative real interval. Spatial
properness makes the literal integer cut attained; finite forward drivers
at two adjacent sites then stabilize the unchanged reversed arrow drivers.
No negative-start clock stationarity or endpoint convention is substituted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalInverseCut
open InfiniteFlow NaturalNonnegativeFlow NaturalProperFlow

/-- Both infinities are controlled by actual source map values, giving a
nonempty bounded integer inverse cut. -/
theorem cut_nonempty_bddAbove {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    {x : ℤ | flow R s t x ω ≤ y}.Nonempty ∧ BddAbove {x : ℤ | flow R s t x ω ≤ y} := by
  obtain ⟨⟨l,hl⟩,r,hr⟩ := hg.2 s t hs hst y
  refine ⟨⟨l,hl⟩,r,?_⟩
  intro x hx
  by_contra h
  have hm := flow_monotone hg.1 s hs t (show r ≤ x by omega)
  change flow R s t r ω ≤ flow R s t x ω at hm
  change flow R s t x ω ≤ y at hx
  omega

/-- The existing literal `sSup` inverse cut is a greatest actual cut site. -/
theorem inverseCut_isGreatest {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    IsGreatest {x : ℤ | flow R s t x ω ≤ y} (DualInfiniteFlow.inverseCut R s t y ω) := by
  obtain ⟨hn,hb⟩ := cut_nonempty_bddAbove hg s t hs hst y
  exact ⟨Int.csSup_mem hn hb,fun _ hx => le_csSup hb hx⟩

theorem order_inverseCut {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (x y : ℤ) :
    flow R s t x ω ≤ y ↔ x ≤ DualInfiniteFlow.inverseCut R s t y ω := by
  constructor
  · exact fun h => (inverseCut_isGreatest hg s t hs hst y).2 h
  · intro h
    exact (flow_monotone hg.1 s hs t h).trans (inverseCut_isGreatest hg s t hs hst y).1

/-- Two adjacent actual forward values identify every sufficiently large
unchanged reversed finite driver, at the exact source arrow endpoints. -/
theorem eventually_finiteDual_eq_inverseCut {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ N : ℕ in atTop, DualInfiniteFlow.finiteDual R (box N) s t y ω=DualInfiniteFlow.inverseCut R s t y ω := by
  let z := DualInfiniteFlow.inverseCut R s t y ω
  have hz : flow R s t z ω ≤ y := (inverseCut_isGreatest hg s t hs hst y).1
  have hsucc : ¬flow R s t (z+1) ω ≤ y := by
    intro h
    have hh := (order_inverseCut hg s t hs hst (z+1) y).mp h
    change z+1 ≤ z at hh
    omega
  filter_upwards [eventually_finite_eq hg.1 s hs t z,eventually_finite_eq hg.1 s hs t (z+1)] with N hN hN'
  apply (DualInfiniteFlow.finiteDual_eq_iff R (box N) s t y z ω).mpr
  exact ⟨by rw [hN]; exact hz,by rw [hN']; exact hsucc⟩

/-- The actual stabilized backward graphical definition equals the literal
attained inverse cut, without a bounded-rate barrier event. -/
theorem dualFlow_eq_inverseCut {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    DualInfiniteFlow.dualFlow R s t y ω=DualInfiniteFlow.inverseCut R s t y ω :=
  DualInfiniteFlow.dualFlow_eq_of_eventually
    (eventually_atTop.mp (eventually_finiteDual_eq_inverseCut hg s t hs hst y))

theorem order_dualFlow {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (x y : ℤ) :
    flow R s t x ω ≤ y ↔ x ≤ DualInfiniteFlow.dualFlow R s t y ω := by
  rw [dualFlow_eq_inverseCut hg s t hs hst]
  exact order_inverseCut hg s t hs hst x y

theorem eventually_box_eq_dualFlow {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ N : ℕ in atTop, DualInfiniteFlow.finiteDual R (box N) s t y ω=DualInfiniteFlow.dualFlow R s t y ω := by
  rw [dualFlow_eq_inverseCut hg s t hs hst]
  exact eventually_finiteDual_eq_inverseCut hg s t hs hst y

theorem dualFlow_comp {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (y : ℤ) :
    DualInfiniteFlow.dualFlow R s t y ω=
      DualInfiniteFlow.dualFlow R s u (DualInfiniteFlow.dualFlow R u t y ω) ω := by
  have he (x : ℤ) : x ≤ DualInfiniteFlow.dualFlow R s t y ω ↔
      x ≤ DualInfiniteFlow.dualFlow R s u (DualInfiniteFlow.dualFlow R u t y ω) ω := by
    rw [← order_dualFlow hg s t hs (hsu.trans hut),← order_dualFlow hg s u hs hsu,
      flow_comp hg.1 hs hsu hut,order_dualFlow hg u t (hs.trans hsu) hut]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem dualFlow_monotone {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : Monotone (fun y => DualInfiniteFlow.dualFlow R s t y ω) := by
  intro y z hyz
  change DualInfiniteFlow.dualFlow R s t y ω ≤ DualInfiniteFlow.dualFlow R s t z ω
  apply (order_dualFlow hg s t hs hst _ z).mp
  exact ((order_dualFlow hg s t hs hst _ y).mpr le_rfl).trans hyz

theorem dualFlow_coalescence {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) {x y : ℤ}
    (hm : DualInfiniteFlow.dualFlow R u t x ω=DualInfiniteFlow.dualFlow R u t y ω) :
    DualInfiniteFlow.dualFlow R s t x ω=DualInfiniteFlow.dualFlow R s t y ω := by
  rw [dualFlow_comp hg hs hsu hut x,dualFlow_comp hg hs hsu hut y,hm]

theorem dualFlow_ge_cemetery {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (hL : R.lattice=.halfLine) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) {y : ℤ} (hy : -1 ≤ y) :
    -1 ≤ DualInfiniteFlow.dualFlow R s t y ω := by
  apply (order_dualFlow hg s t hs hst (-1) y).mp
  rw [flow_negative_fixed R hL ω s t (-1) (by norm_num)]
  exact hy

theorem liveCut_nonempty_iff {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    {x : ℤ | 0 ≤ x ∧ flow R s t x ω ≤ y}.Nonempty ↔ 0 ≤ DualInfiniteFlow.dualFlow R s t y ω := by
  constructor
  · rintro ⟨x,hx,hxy⟩
    exact hx.trans ((order_dualFlow hg s t hs hst x y).mp hxy)
  · intro hy
    exact ⟨DualInfiniteFlow.dualFlow R s t y ω,hy,(order_dualFlow hg s t hs hst _ y).mpr le_rfl⟩

/-- The actual half-line inverse retains its explicit empty-cut value −1. -/
theorem halfLineInverseCut_eq_dualFlow {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (hL : R.lattice=.halfLine) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) {y : ℤ} (hy : -1 ≤ y) :
    DualInfiniteFlow.halfLineInverseCut R s t y ω=DualInfiniteFlow.dualFlow R s t y ω := by
  by_cases h : 0 ≤ DualInfiniteFlow.dualFlow R s t y ω
  · have hgreat : IsGreatest {x : ℤ | 0 ≤ x ∧ flow R s t x ω ≤ y}
        (DualInfiniteFlow.dualFlow R s t y ω) := by
      refine ⟨⟨h,(order_dualFlow hg s t hs hst _ y).mpr le_rfl⟩,?_⟩
      exact fun x hx => (order_dualFlow hg s t hs hst x y).mp hx.2
    rw [DualInfiniteFlow.halfLineInverseCut,
      ite_eq_left ((liveCut_nonempty_iff hg s t hs hst y).mpr h),hgreat.csSup_eq]
  · have hempty := not_congr (liveCut_nonempty_iff hg s t hs hst y) |>.mpr h
    rw [DualInfiniteFlow.halfLineInverseCut,ite_eq_right hempty]
    have hge := dualFlow_ge_cemetery hg hL s t hs hst hy
    omega

/-- All-real nonnegative interval order and actual backward-driver
stabilization hold on one event under the literal source admissibility. -/
theorem ae_admissible_inverse (R : Rates) (hA : AdmissibleRates R) : ∀ᵐ ω ∂law R,
    ProperGood R ω ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ x y : ℤ,
      flow R s t x ω ≤ y ↔ x ≤ DualInfiniteFlow.dualFlow R s t y ω) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ y : ℤ, ∀ᶠ N : ℕ in atTop,
      DualInfiniteFlow.finiteDual R (box N) s t y ω=DualInfiniteFlow.dualFlow R s t y ω) := by
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  exact ⟨hg,fun s t hs hst x y => order_dualFlow hg s t hs hst x y,
    fun s t hs hst y => eventually_box_eq_dualFlow hg s t hs hst y⟩

#print axioms inverseCut_isGreatest
#print axioms dualFlow_eq_inverseCut
#print axioms order_dualFlow
#print axioms dualFlow_comp
#print axioms halfLineInverseCut_eq_dualFlow
#print axioms ae_admissible_inverse
end KM.Graphical.NaturalInverseCut
