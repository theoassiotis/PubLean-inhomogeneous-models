module

public import KM.Graphical.DualInfimumInverse

/-! The actual reversed paths on compact nonnegative physical intervals.
Forward stabilization can be made uniform in a varying start by choosing
one of the finitely many last clock times at the initial site. Two forward
paths then bound all backward labels on the interval, yielding one actual
finite master list with the paper's strict reversed observation cutoff. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped Topology
namespace KM.Graphical.DualInfimumRegularity
open InfiniteFlow NaturalNonnegativeFlow NaturalProperFlow NaturalInverseCut
open FiniteFlow FiniteArrows

/-- For a fixed input site, the same finite box suffices for all start and
observation times in a compact nonnegative physical interval. -/
theorem compact_forward_stabilization {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (T : ℝ) (hT : 0 ≤ T) (x : ℤ) : ∀ᶠ N : ℕ in atTop,
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        finite R (box N) s t x ω = flow R s t x ω := by
  let E : Finset ℝ := insert 0 ((siteEvents R {x} 0 T ω).toFinset.image Prod.fst)
  have he (q : ℝ) (hq : q ∈ E) : 0 ≤ q ∧ q ≤ T := by
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact ⟨le_rfl,hT⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      have hw := (mem_siteEvents_iff R {x} 0 T ω a).mp (List.mem_toFinset.mp ha)
      exact ⟨hw.2.1.le,hw.2.2.1⟩
  have hf (q : ℝ) (hq : q ∈ E) : ∀ᶠ N : ℕ in atTop,
      ∀ t : ℝ, q ≤ t → t ≤ T → finite R (box N) q t x ω = flow R q t x ω := by
    obtain ⟨B,hB⟩ := hg.2 q (he q hq).1 T (he q hq).2 x
    exact eventually_atTop.mpr ⟨B,fun N hN t hqt ht => (hB N hN t hqt ht).symm⟩
  filter_upwards [E.finite_toSet.eventually_all.mpr hf] with N hN s t hs hst ht
  let E' := E.filter (· ≤ s)
  have h0 : 0 ∈ E' := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hs⟩
  let q := E'.max' ⟨0,h0⟩
  have hq' : q ∈ E' := Finset.max'_mem _ _
  have hq : q ∈ E := (Finset.mem_filter.mp hq').1
  have hqs : q ≤ s := (Finset.mem_filter.mp hq').2
  have hquiet (v : ℝ) (hqv : q < v) (hvs : v ≤ s) (d : Direction) : ¬ ArrowAt R ω x d v := by
    intro ha
    have hv : (v, (⟨x,d⟩ : Arrow)) ∈ siteEvents R {x} 0 T ω :=
      (mem_siteEvents_iff R {x} 0 T ω _).mpr
        ⟨Finset.mem_singleton_self _, (he q hq).1.trans_lt hqv, hvs.trans (hst.trans ht), ha⟩
    have hv' : v ∈ E' := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hv,rfl⟩),hvs⟩
    exact (not_lt_of_ge (Finset.le_max' _ _ hv')) hqv
  have hfinite := finite_eq_initial_of_quiet hg.1 (box N) q s x hquiet
  have hflow : flow R q s x ω = x := by
    apply flow_eq_of_eventually
    exact ⟨0,fun n _ => finite_eq_initial_of_quiet hg.1 (box n) q s x hquiet⟩
  have hqt := hN q hq t (hqs.trans hst) ht
  rwa [finite_comp hg.1 _ hqs hst x, hfinite, NaturalNonnegativeFlow.flow_comp hg
    (he q hq).1 hqs hst x, hflow] at hqt

private theorem finite_box_bounds {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    (N : ℕ) (s t : ℝ) (x : ℤ) (hx : x ∈ box N) :
    finite R (box N) s t x ω ∈ Icc (-(N : ℤ)-1) ((N : ℤ)+1) := by
  have hx' := Finset.mem_Icc.mp hx
  have hw (a : Arrow) (ha : a ∈ (siteEvents R (box N) s t ω).map Prod.snd) :
      -(N : ℤ) ≤ a.site ∧ a.site ≤ (N : ℤ) := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact Finset.mem_Icc.mp ((mem_siteEvents_iff R (box N) s t ω e).mp he).1
  rw [finite_eq_run hn]
  apply run_mem_Icc _ (show x ∈ Icc (-(N : ℤ)-1) ((N : ℤ)+1) from
    ⟨by omega,by omega⟩)
  · intro a ha he
    have h := (hw a ha).1
    omega
  · intro a ha he
    have h := (hw a ha).2
    omega

private theorem forward_path_bounded {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (T : ℝ) (hT : 0 ≤ T) (x : ℤ) :
    ∃ B : ℕ, ∀ s ∈ Icc 0 T, flow R 0 s x ω ∈ Icc (-(B : ℤ)-1) ((B : ℤ)+1) := by
  obtain ⟨N,hN⟩ := exists_interval_subset_box x x
  obtain ⟨B,hB⟩ := hg.2 0 le_rfl T hT x
  refine ⟨max N B, fun s hs => ?_⟩
  rw [hB _ (le_max_right _ _) s hs.1 hs.2]
  exact finite_box_bounds hg.1 _ 0 s x (hN _ (le_max_left _ _) (by simp))

/-- A fixed bounded spatial interval contains every backward SUP location
at a fixed terminal time when the other end varies up to the terminal time. -/
theorem inverse_path_bounded {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (T : ℝ) (hT : 0 ≤ T) (y : ℤ) :
    ∃ a b : ℤ, ∀ s ∈ Icc 0 T, DualInfiniteFlow.dualFlow R s T y ω ∈ Icc a b := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := hg.2 0 T le_rfl hT y
  obtain ⟨L,hL⟩ := forward_path_bounded hg.1 T hT l
  obtain ⟨U,hU⟩ := forward_path_bounded hg.1 T hT r
  refine ⟨-(L : ℤ)-1,(U : ℤ)+1, fun s hs => ?_⟩
  rw [NaturalNonnegativeFlow.flow_comp hg.1 le_rfl hs.1 hs.2 l] at hl
  rw [NaturalNonnegativeFlow.flow_comp hg.1 le_rfl hs.1 hs.2 r] at hr
  have hcut := order_dualFlow hg s T hs.1 hs.2
  exact ⟨(hL s hs).1.trans ((hcut _ y).mp hl),
    (lt_of_not_ge (fun h => not_lt_of_ge ((hcut _ y).mpr h) hr)).le.trans (hU s hs).2⟩

/-- Uniform stabilization of the genuine SUP backward driver over every
nonnegative starting cut at the fixed terminal time. -/
theorem compact_sup_stabilization {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (T : ℝ) (hT : 0 ≤ T) (y : ℤ) : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 T, DualInfiniteFlow.finiteDual R (box N) s T y ω =
        DualInfiniteFlow.dualFlow R s T y ω := by
  obtain ⟨a,b,hab⟩ := inverse_path_bounded hg T hT y
  have h := (Set.finite_Icc a (b+1)).eventually_all.mpr
    (fun x _ => compact_forward_stabilization hg.1 T hT x)
  filter_upwards [h] with N hN s hs
  let z := DualInfiniteFlow.dualFlow R s T y ω
  have hz : z ∈ Icc a b := hab s hs
  have hh (x : ℤ) (hx : x ∈ Icc a (b+1)) :
      finite R (box N) s T x ω = flow R s T x ω := hN x hx s T hs.1 hs.2 le_rfl
  apply (DualInfiniteFlow.finiteDual_eq_iff R (box N) s T y z ω).mpr
  rw [hh z ⟨hz.1,by linarith [hz.2]⟩,hh (z+1) ⟨by linarith [hz.1],by linarith [hz.2]⟩,
    order_dualFlow hg s T hs.1 hs.2, order_dualFlow hg s T hs.1 hs.2]
  exact ⟨le_rfl,not_le.mpr (by omega)⟩

private theorem finiteDual_before {R : Rates} {ω : Sample} (sites : Finset ℤ)
    {s T : ℝ} (h : T ≤ s) (y : ℤ) : DualInfiniteFlow.finiteDual R sites s T y ω = y := by
  have he : siteEvents R sites s T ω = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hw := (mem_siteEvents_iff R sites s T ω a).mp ha
    exact (not_lt_of_ge (hw.2.2.1.trans h)) hw.2.1
  simp [DualInfiniteFlow.finiteDual, he, dualRun]

/-- The nonnegative physical part of the actual reversed SUP path,
extended constantly after physical time zero. Before its terminal start it
already has its initial label. The exact arrow cutoff is strict in reverse
time, including when the moving observation equals an event. -/
def supReversePath (R : Rates) (T : ℝ) (y : ℤ) (ω : Sample) (v : ℝ) : ℤ :=
  DualInfiniteFlow.dualFlow R (max 0 (-v)) T y ω

/-- One actual master list represents the whole backward SUP path. -/
theorem supReversePath_eq_master {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (T : ℝ) (hT : 0 ≤ T) (y : ℤ) :
    ∃ N : ℕ, supReversePath R T y ω =
      DualInfiniteFlow.backwardPath (siteEvents R (box N) 0 T ω) y := by
  obtain ⟨N,hN⟩ := (compact_sup_stabilization hg T hT y).exists
  let E := siteEvents R (box N) 0 T ω
  refine ⟨N,funext fun v => ?_⟩
  let s := max 0 (-v)
  change DualInfiniteFlow.dualFlow R s T y ω = DualInfiniteFlow.backwardPath E y v
  have hs : 0 ≤ s := le_max_left _ _
  have hcut (a : TimedArrow) (ha : a ∈ E) : (s < a.1 ∧ a.1 ≤ T) ↔ -a.1 < v := by
    have h := (mem_siteEvents_iff R (box N) 0 T ω a).mp ha
    rw [and_iff_left h.2.2.1, max_lt_iff]
    exact ⟨fun w => by linarith [w.2],fun w => ⟨h.2.1,by linarith⟩⟩
  have he := DualInfiniteFlow.finiteDual_eq_master hg.1.1 (box N) hs (le_rfl (a := T)) y
  change DualInfiniteFlow.finiteDual R (box N) s T y ω =
    dualRun ((E.filter fun a => decide (s < a.1 ∧ a.1 ≤ T)).map Prod.snd) y at he
  have hlist : (E.filter fun a => decide (s < a.1 ∧ a.1 ≤ T)) =
      E.filter fun a => decide (-a.1 < v) := by
    apply List.filter_congr
    intro a ha
    simp only [hcut a ha]
  rw [hlist] at he
  by_cases hst : s ≤ T
  · exact (hN s ⟨hs,hst⟩).symm.trans he
  · have hf : DualInfiniteFlow.dualFlow R s T y ω = y := by
      apply DualInfiniteFlow.dualFlow_eq_of_eventually
      exact ⟨0,fun n _ => finiteDual_before (box n) (le_of_not_ge hst) y⟩
    exact hf.trans ((finiteDual_before (box N) (le_of_not_ge hst) y).symm.trans he)

theorem supReversePath_isCaglad {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    (T : ℝ) (hT : 0 ≤ T) (y : ℤ) : IsCaglad (supReversePath R T y ω) := by
  obtain ⟨N,hN⟩ := supReversePath_eq_master hg T hT y
  rw [hN]
  exact DualInfiniteFlow.backwardPath_isCaglad _ _

/-- The corresponding INF path in the actual direct dual environment.
The threshold shift changes the sites, while preserving the reversed
physical arrow convention. -/
def infReversePath (R : Rates) (T : ℝ) (y : ℤ) (ω : Sample) (v : ℝ) : ℤ :=
  DualInfimumInverse.backward R (max 0 (-v)) T y ω

theorem infReversePath_isCaglad {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (T : ℝ) (hT : 0 ≤ T) (y : ℤ) : IsCaglad (infReversePath R T y ω) := by
  have h := supReversePath_isCaglad hg T hT (y-1)
  constructor
  · intro v
    exact (h.isLeftContinuous v).add_const 1
  · intro v
    obtain ⟨z,hz⟩ := h.tendsto_nhdsGT v
    exact ⟨z+1,hz.add_const 1⟩

theorem ae_supReversePath_isCaglad (R : Rates) (hA : AdmissibleRates R) :
    ∀ᵐ ω ∂law R, ∀ T : ℝ, 0 ≤ T → ∀ y : ℤ, IsCaglad (supReversePath R T y ω) := by
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  exact supReversePath_isCaglad hg

theorem ae_infReversePath_isCaglad (R : Rates) (hA : AdmissibleRates R) :
    ∀ᵐ ω ∂law (dualRates R), ∀ T : ℝ, 0 ≤ T → ∀ y : ℤ, IsCaglad (infReversePath R T y ω) := by
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
  exact infReversePath_isCaglad hg

#print axioms compact_forward_stabilization
#print axioms supReversePath_eq_master
#print axioms ae_supReversePath_isCaglad
#print axioms ae_infReversePath_isCaglad
end KM.Graphical.DualInfimumRegularity
