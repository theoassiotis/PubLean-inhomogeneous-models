module

public import KM.Graphical.Barriers
public import KM.Graphical.FiniteFlow
public import KM.Graphical.ClockRegularity

/-! Infinite-volume graphical evolution obtained by eventual stabilization
of the actual finite-site drivers. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
namespace KM.Graphical.InfiniteFlow
open FiniteArrows FiniteFlow

/-- Nearest-neighbour arrows cannot leave a closed interval unless they
point outward at an endpoint. -/
theorem update_mem_Icc (a : Arrow) {l r x : ℤ} (hx : x ∈ Icc l r)
    (hl : a.site = l → a.direction ≠ .left)
    (hr : a.site = r → a.direction ≠ .right) : update a x ∈ Icc l r := by
  cases a with
  | mk z dir =>
    cases dir <;> simp_all [update, mem_Icc] <;> split_ifs <;> omega

/-- Events outside the trapping interval act as the identity along the
whole trajectory, and can be deleted from its driver. -/
theorem run_filter_Icc (as : List Arrow) {l r x : ℤ} (hx : x ∈ Icc l r)
    (hl : ∀ a ∈ as, a.site = l → a.direction ≠ .left)
    (hr : ∀ a ∈ as, a.site = r → a.direction ≠ .right) :
    run as x = run (as.filter (fun a => decide (a.site ∈ Icc l r))) x := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    have hxl := update_mem_Icc a hx (hl a List.mem_cons_self) (hr a List.mem_cons_self)
    have hlt := fun b hb => hl b (List.mem_cons_of_mem a hb)
    have hrt := fun b hb => hr b (List.mem_cons_of_mem a hb)
    by_cases ha : a.site ∈ Icc l r
    · simp only [List.filter_cons, ha, decide_true, ↓reduceIte, run_cons]
      exact ih hxl hlt hrt
    · have hne : x ≠ a.site := fun h => ha (h ▸ hx)
      simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ↓reduceIte, run_cons]
      rw [update, ite_eq_right hne]
      exact ih hx hlt hrt

theorem run_mem_Icc (as : List Arrow) {l r x : ℤ} (hx : x ∈ Icc l r)
    (hl : ∀ a ∈ as, a.site = l → a.direction ≠ .left)
    (hr : ∀ a ∈ as, a.site = r → a.direction ≠ .right) : run as x ∈ Icc l r := by
  induction as generalizing x with
  | nil => exact hx
  | cons a as ih =>
    exact ih (update_mem_Icc a hx (hl a List.mem_cons_self) (hr a List.mem_cons_self))
      (fun b hb => hl b (List.mem_cons_of_mem a hb))
      (fun b hb => hr b (List.mem_cons_of_mem a hb))

/-- Chronological lists of actual events with the same membership agree,
because distinct site channels have no simultaneous arrows. -/
theorem actual_events_ext {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    {A B : List TimedArrow} (hA : A.Nodup) (hB : B.Nodup)
    (hsA : A.Pairwise (fun a b => a.1 ≤ b.1))
    (hsB : B.Pairwise (fun a b => a.1 ≤ b.1))
    (ha : ∀ a ∈ A, ArrowAt R ω a.2.site a.2.direction a.1)
    (hb : ∀ b ∈ B, ArrowAt R ω b.2.site b.2.direction b.1)
    (hm : ∀ a, a ∈ A ↔ a ∈ B) : A = B := by
  apply List.Perm.eq_of_pairwise ?_ hsA hsB
    ((List.perm_ext_iff_of_nodup hA hB).mpr hm)
  intro a b ha' hb' hab hba
  have ht : a.1 = b.1 := le_antisymm hab hba
  have he := hω a.2.site a.2.direction b.2.site b.2.direction a.1
    (ha a ha') (ht ▸ hb b hb')
  exact Prod.ext ht (by
    rcases a with ⟨_, ⟨_, _⟩⟩
    rcases b with ⟨_, ⟨_, _⟩⟩
    exact congrArg₂ Arrow.mk he.1 he.2)

/-- The finite event flow is the run of precisely the arrows in `(u,t]`. -/
theorem eventFlow_eq_run (events : List TimedArrow) (u t : ℝ) (x : ℤ) :
    eventFlow events u t x =
      run ((events.filter (fun a => decide (u < a.1 ∧ a.1 ≤ t))).map Prod.snd) x := by
  unfold eventFlow eventPath
  rw [List.filter_filter]
  congr 3
  funext a
  simp [and_comm]

/-- Restricting an exhaustive finite-site driver in space and time gives
exactly the smaller exhaustive driver. -/
theorem siteEvents_restrict {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    {sites larger : Finset ℤ} (hsub : sites ⊆ larger)
    {S T u t : ℝ} (hSu : S ≤ u) (htT : t ≤ T) :
    (siteEvents R larger S T ω).filter
      (fun a => decide (a.2.site ∈ sites ∧ u < a.1 ∧ a.1 ≤ t)) =
      siteEvents R sites u t ω := by
  apply actual_events_ext hω
    ((siteEvents_nodup R larger S T ω).filter _)
    (siteEvents_nodup R sites u t ω)
    ((siteEvents_sorted R larger S T ω).filter _)
    (siteEvents_sorted R sites u t ω)
  · intro a ha
    exact ((mem_siteEvents_iff R larger S T ω a).mp (List.mem_filter.mp ha).1).2.2.2
  · intro a ha
    exact ((mem_siteEvents_iff R sites u t ω a).mp ha).2.2.2
  · intro a
    simp only [List.mem_filter, decide_eq_true_eq, mem_siteEvents_iff]
    constructor
    · rintro ⟨⟨_, _, _, ha⟩, hs, hu, ht⟩
      exact ⟨hs, hu, ht, ha⟩
    · rintro ⟨hs, hu, ht, ha⟩
      exact ⟨⟨hsub hs, hSu.trans_lt hu, ht.trans htT, ha⟩, hs, hu, ht⟩

/-- A master finite driver may be replaced by the exhaustive driver on
its observation subinterval. -/
theorem siteFlow_eq_run {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    (sites : Finset ℤ) {S T u t : ℝ} (hSu : S ≤ u) (htT : t ≤ T) (x : ℤ) :
    siteFlow R sites S T u t x ω = run ((siteEvents R sites u t ω).map Prod.snd) x := by
  rw [siteFlow, eventFlow_eq_run]
  have he := siteEvents_restrict hω (Finset.Subset.refl sites) hSu htT
  have hf : (siteEvents R sites S T ω).filter
      (fun a => decide (u < a.1 ∧ a.1 ≤ t)) = siteEvents R sites u t ω := by
    rw [← he]
    apply List.filter_congr
    intro a ha
    have hs := ((mem_siteEvents_iff R sites S T ω a).mp ha).1
    simp only [hs, true_and]
  rw [hf]

/-- The all-event endpoint evolution on a finite set of sites. -/
def finite (R : Rates) (sites : Finset ℤ) (s t : ℝ) (x : ℤ) (ω : Sample) : ℤ :=
  siteFlow R sites s t s t x ω

theorem finite_eq_run {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    (sites : Finset ℤ) (s t : ℝ) (x : ℤ) :
    finite R sites s t x ω = run ((siteEvents R sites s t ω).map Prod.snd) x :=
  siteFlow_eq_run hω sites le_rfl le_rfl x

theorem finite_measurable (R : Rates) (sites : Finset ℤ) (s t : ℝ) (x : ℤ) :
    Measurable (finite R sites s t x) := siteFlow_measurable R sites s t s t x

/-- Empty endpoint channels trap every finite-volume trajectory and make
all arrows outside the interval irrelevant. -/
theorem finite_restrict {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    {sites : Finset ℤ} {l r x : ℤ} (hsub : Finset.Icc l r ⊆ sites)
    (hx : x ∈ Icc l r) {s t : ℝ}
    (hl : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω l .left v)
    (hr : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω r .right v) :
    finite R sites s t x ω = finite R (Finset.Icc l r) s t x ω := by
  rw [finite_eq_run hω, finite_eq_run hω]
  have hleft : ∀ a ∈ (siteEvents R sites s t ω).map Prod.snd,
      a.site = l → a.direction ≠ .left := by
    intro a ha hal had
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hae := (mem_siteEvents_iff R sites s t ω e).mp he
    exact hl e.1 hae.2.1 hae.2.2.1 (by simpa only [hal, had] using hae.2.2.2)
  have hright : ∀ a ∈ (siteEvents R sites s t ω).map Prod.snd,
      a.site = r → a.direction ≠ .right := by
    intro a ha har had
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hae := (mem_siteEvents_iff R sites s t ω e).mp he
    exact hr e.1 hae.2.1 hae.2.2.1 (by simpa only [har, had] using hae.2.2.2)
  rw [run_filter_Icc _ hx hleft hright, List.filter_map]
  have he := siteEvents_restrict hω hsub (S := s) (T := t) le_rfl le_rfl
  have hf : (siteEvents R sites s t ω).filter
      (fun a => decide (a.2.site ∈ Icc l r)) = siteEvents R (Finset.Icc l r) s t ω := by
    rw [← he]
    apply List.filter_congr
    intro a ha
    have hw := (mem_siteEvents_iff R sites s t ω a).mp ha
    simp only [Finset.mem_Icc, mem_Icc, hw.2.1, hw.2.2.1, and_true]
  simp only [Function.comp_def]
  rw [hf]

theorem finite_mem_Icc {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    (sites : Finset ℤ) {l r x : ℤ} (hx : x ∈ Icc l r) {s t : ℝ}
    (hl : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω l .left v)
    (hr : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω r .right v) :
    finite R sites s t x ω ∈ Icc l r := by
  rw [finite_eq_run hω]
  apply run_mem_Icc _ hx
  · intro a ha hal had
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hae := (mem_siteEvents_iff R sites s t ω e).mp he
    exact hl e.1 hae.2.1 hae.2.2.1 (by simpa only [hal, had] using hae.2.2.2)
  · intro a ha har had
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hae := (mem_siteEvents_iff R sites s t ω e).mp he
    exact hr e.1 hae.2.1 hae.2.2.1 (by simpa only [har, had] using hae.2.2.2)

/-- The symmetric spatial truncations exhaust the integer lattice. -/
def box (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

theorem exists_interval_subset_box (l r : ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, Finset.Icc l r ⊆ box n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-l) r)
  refine ⟨N, ?_⟩
  intro n hn x hx
  have hxn := Finset.mem_Icc.mp hx
  have hn' : (N : ℤ) ≤ n := by exact_mod_cast hn
  have hNl := lt_of_le_of_lt (le_max_left (-l) r) hN
  have hNr := lt_of_le_of_lt (le_max_right (-l) r) hN
  simp only [box, Finset.mem_Icc]
  omega

/-- All sufficiently large finite volumes agree for every pair of times
in a fixed compact interval and every starting site in the barrier interval. -/
theorem eventual_finite_stabilization {R : Rates} {ω : Sample}
    (hω : NoSimultaneous R ω) (hb : HasBarriers R ω) (M : ℝ) (a b : ℤ) :
    ∃ l r : ℤ, l < a ∧ b < r ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ s t : ℝ, |s| ≤ M → |t| ≤ M → ∀ x ∈ Icc l r,
        finite R (box n) s t x ω = finite R (Finset.Icc l r) s t x ω := by
  obtain ⟨l, r, hla, hbr, hl, hr⟩ := hb M a b
  obtain ⟨N, hN⟩ := exists_interval_subset_box l r
  refine ⟨l, r, hla, hbr, N, ?_⟩
  intro n hn s t hs ht x hx
  have hv : ∀ v, s < v → v ≤ t → |v| ≤ M := by
    intro v hsv hvt
    exact abs_le.mpr ⟨(abs_le.mp hs).1.trans hsv.le, hvt.trans (abs_le.mp ht).2⟩
  exact finite_restrict hω (hN n hn) hx (fun v hsv hvt => hl v (hv v hsv hvt))
    (fun v hsv hvt => hr v (hv v hsv hvt))

/-- A numerical eventual-constancy condition on the actual box evolutions. -/
def Stable (R : Rates) (s t : ℝ) (x : ℤ) (ω : Sample) (N : ℕ) : Prop :=
  ∀ n ≥ N, finite R (box n) s t x ω = finite R (box N) s t x ω

theorem measurableSet_stable (R : Rates) (s t : ℝ) (x : ℤ) (N : ℕ) :
    MeasurableSet {ω | Stable R s t x ω N} := by
  simp only [Stable, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro hn
  exact measurableSet_eq_fun (finite_measurable R (box n) s t x)
    (finite_measurable R (box N) s t x)

theorem exists_stable_or_no_stable (R : Rates) (s t : ℝ) (x : ℤ) (ω : Sample) :
    ∃ N, Stable R s t x ω N ∨ ¬ ∃ k, Stable R s t x ω k := by
  by_cases h : ∃ k, Stable R s t x ω k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr h⟩

/-- A genuine finite-volume value, selected from the stabilized sequence.
On a nonstabilizing exceptional sample the total definition uses box zero. -/
def flow (R : Rates) (s t : ℝ) (x : ℤ) (ω : Sample) : ℤ :=
  finite R (box (Nat.find (exists_stable_or_no_stable R s t x ω))) s t x ω

theorem flow_measurable (R : Rates) (s t : ℝ) (x : ℤ) : Measurable (flow R s t x) := by
  unfold flow
  apply Measurable.find (fun n => finite_measurable R (box n) s t x)
  intro n
  exact (measurableSet_stable R s t x n).union (by
    change MeasurableSet {ω : Sample | ¬ ∃ k, Stable R s t x ω k}
    have he : {ω : Sample | ¬ ∃ k, Stable R s t x ω k} =
        (⋃ k : ℕ, {ω : Sample | Stable R s t x ω k})ᶜ := by ext ω; simp
    rw [he]
    exact (MeasurableSet.iUnion (fun k => measurableSet_stable R s t x k)).compl)

theorem flow_eq_of_eventually {R : Rates} {ω : Sample} {s t : ℝ} {x y : ℤ}
    (h : ∃ N : ℕ, ∀ n ≥ N, finite R (box n) s t x ω = y) : flow R s t x ω = y := by
  obtain ⟨N, hN⟩ := h
  have hstable : Stable R s t x ω N := by
    intro n hn
    rw [hN n hn, hN N le_rfl]
  have hs := (Nat.find_spec (exists_stable_or_no_stable R s t x ω)).resolve_right
    (not_not_intro ⟨N, hstable⟩)
  unfold flow
  have hn := hs (max N (Nat.find (exists_stable_or_no_stable R s t x ω))) (le_max_right _ _)
  exact hn.symm.trans (hN _ (le_max_left _ _))

/-- Barrier localization identifies the total flow with an actual finite
exhaustive driver. The hypotheses mention only actual empty channels. -/
theorem flow_eq_finite_interval {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    {l r x : ℤ} (hx : x ∈ Icc l r) {s t : ℝ}
    (hl : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω l .left v)
    (hr : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω r .right v) :
    flow R s t x ω = finite R (Finset.Icc l r) s t x ω := by
  apply flow_eq_of_eventually
  obtain ⟨N, hN⟩ := exists_interval_subset_box l r
  exact ⟨N, fun n hn => finite_restrict hω (hN n hn) hx hl hr⟩

theorem finite_comp {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    (sites : Finset ℤ) {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (x : ℤ) :
    finite R sites s t x ω = finite R sites u t (finite R sites s u x ω) ω := by
  have he (v w : ℝ) (hsv : s ≤ v) (hwt : w ≤ t) (y : ℤ) :
      siteFlow R sites s t v w y ω = finite R sites v w y ω := by
    rw [siteFlow_eq_run hω sites hsv hwt, finite_eq_run hω]
  change siteFlow R sites s t s t x ω = _
  rw [siteFlow_comp R sites s t ω hsu hut x,
    he s u le_rfl hut, he u t hsu le_rfl]

theorem finite_monotone (R : Rates) (sites : Finset ℤ) (s t : ℝ) (ω : Sample) :
    Monotone (fun x => finite R sites s t x ω) := siteFlow_monotone R sites s t s t ω

@[simp] theorem finite_same_time (R : Rates) (sites : Finset ℤ) (s : ℝ) (x : ℤ) (ω : Sample) :
    finite R sites s s x ω = x := siteFlow_same_time R sites s s s x ω

@[simp] theorem flow_same_time (R : Rates) (s : ℝ) (x : ℤ) (ω : Sample) :
    flow R s s x ω = x := by
  apply flow_eq_of_eventually
  exact ⟨0, fun n _ => finite_same_time R (box n) s x ω⟩

/-- Every time between two endpoints of `[-M,M]` is also in that interval. -/
theorem abs_le_of_between {M s t v : ℝ} (hs : |s| ≤ M) (ht : |t| ≤ M)
    (hsv : s < v) (hvt : v ≤ t) : |v| ≤ M :=
  abs_le.mpr ⟨(abs_le.mp hs).1.trans hsv.le, hvt.trans (abs_le.mp ht).2⟩

/-- The common sample event used by all starting times and sites. -/
def Good (R : Rates) (ω : Sample) : Prop := NoSimultaneous R ω ∧ HasBarriers R ω

theorem ae_good (E : BoundedPaths.Environment) : ∀ᵐ ω ∂law E.rates, Good E.rates ω := by
  filter_upwards [ae_noSimultaneous E.rates, ae_bounded_hasBarriers E] with ω hn hb
  exact ⟨hn, hb⟩

theorem flow_eq_finite_of_barriers {R : Rates} {ω : Sample} (hω : NoSimultaneous R ω)
    {l r x : ℤ} (hx : x ∈ Icc l r) {M s t : ℝ} (hs : |s| ≤ M) (ht : |t| ≤ M)
    (hl : ∀ v, |v| ≤ M → ¬ ArrowAt R ω l .left v)
    (hr : ∀ v, |v| ≤ M → ¬ ArrowAt R ω r .right v) :
    flow R s t x ω = finite R (Finset.Icc l r) s t x ω :=
  flow_eq_finite_interval hω hx
    (fun v hsv hvt => hl v (abs_le_of_between hs ht hsv hvt))
    (fun v hsv hvt => hr v (abs_le_of_between hs ht hsv hvt))

/-- Actual all-starting-time flow composition, simultaneously on `Good`. -/
theorem flow_comp {R : Rates} {ω : Sample} (hg : Good R ω)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (x : ℤ) :
    flow R s t x ω = flow R u t (flow R s u x ω) ω := by
  let M := max |s| (max |u| |t|)
  have hs : |s| ≤ M := le_max_left _ _
  have hu : |u| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have ht : |t| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨l,r,hlx,hxr,hl,hr⟩ := hg.2 M x x
  have hx : x ∈ Icc l r := ⟨hlx.le,hxr.le⟩
  have he := fun {v w : ℝ} (hv : |v| ≤ M) (hw : |w| ≤ M) {y : ℤ}
    (hy : y ∈ Icc l r) => flow_eq_finite_of_barriers hg.1 hy hv hw hl hr
  have hy : finite R (Finset.Icc l r) s u x ω ∈ Icc l r :=
    finite_mem_Icc hg.1 _ hx
      (fun v hsv hvu => hl v (abs_le_of_between hs hu hsv hvu))
      (fun v hsv hvu => hr v (abs_le_of_between hs hu hsv hvu))
  rw [he hs ht hx, he hs hu hx, he hu ht hy, finite_comp hg.1 _ hsu hut]

/-- Order preservation for every pair of integer starting sites. -/
theorem flow_monotone {R : Rates} {ω : Sample} (hg : Good R ω) (s t : ℝ) :
    Monotone (fun x => flow R s t x ω) := by
  intro x y hxy
  change flow R s t x ω ≤ flow R s t y ω
  let M := max |s| |t|
  obtain ⟨l,r,hlx,hyr,hl,hr⟩ := hg.2 M x y
  have hx : x ∈ Icc l r := ⟨hlx.le, hxy.trans hyr.le⟩
  have hy : y ∈ Icc l r := ⟨hlx.le.trans hxy, hyr.le⟩
  rw [flow_eq_finite_of_barriers hg.1 hx (le_max_left _ _) (le_max_right _ _) hl hr,
    flow_eq_finite_of_barriers hg.1 hy (le_max_left _ _) (le_max_right _ _) hl hr]
  exact finite_monotone R _ s t ω hxy

/-- Once two actual graphical paths meet they share every later value. -/
theorem flow_coalescence {R : Rates} {ω : Sample} (hg : Good R ω)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) {x y : ℤ}
    (hmeet : flow R s u x ω = flow R s u y ω) :
    flow R s t x ω = flow R s t y ω := by
  rw [flow_comp hg hsu hut x, flow_comp hg hsu hut y, hmeet]

/-- The reflecting half-line graphical path stays on the live lattice. -/
theorem flow_halfLine_nonneg (E : BoundedPaths.Environment) {ω : Sample}
    {s t : ℝ} {x : ℤ} (hx : 0 ≤ x) : 0 ≤ flow E.rates s t x ω := by
  unfold flow finite siteFlow eventFlow eventPath
  apply run_nonneg _ _ hx
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  have he' := (List.mem_filter.mp (List.mem_filter.mp he).1).1
  exact events_halfLine E.rates E.positive E.halfLine _ s t ω he'

/-- Near each observation time the infinite path is exactly one fixed
finite master-driver path, including the jump at that time. -/
theorem flow_locally_finite {R : Rates} {ω : Sample} (hg : Good R ω)
    (s : ℝ) (x : ℤ) (t : ℝ) :
    ∃ (sites : Finset ℤ) (S T : ℝ), ∀ᶠ v in 𝓝 t,
      flow R s v x ω = siteFlow R sites S T s v x ω := by
  let M := max |s| (max |t - 1| |t + 1|)
  have hs : |s| ≤ M := le_max_left _ _
  have hminus : |t - 1| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hplus : |t + 1| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨l,r,hlx,hxr,hl,hr⟩ := hg.2 M x x
  have hx : x ∈ Icc l r := ⟨hlx.le,hxr.le⟩
  refine ⟨Finset.Icc l r, min s (t - 1), max s (t + 1), ?_⟩
  filter_upwards [Ioo_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)] with v hv
  have hvM : |v| ≤ M := abs_le_of_between hminus hplus hv.1 hv.2.le
  rw [flow_eq_finite_of_barriers hg.1 hx hs hvM hl hr, finite_eq_run hg.1,
    siteFlow_eq_run hg.1 _ (min_le_left _ _) (hv.2.le.trans (le_max_right _ _))]

/-- Càdlàg actual paths for every real starting time and every integer
starting site, all on the same common probability-one event. -/
theorem flow_isCadlag {R : Rates} {ω : Sample} (hg : Good R ω) (s : ℝ) (x : ℤ) :
    IsCadlag (fun t => flow R s t x ω) := by
  constructor
  · intro t
    obtain ⟨sites,S,T,he⟩ := flow_locally_finite hg s x t
    have hc := (siteFlow_isCadlag R sites S T s x ω).isRightContinuous t
    change Tendsto (fun v => flow R s v x ω) (𝓝[>] t) (𝓝 (flow R s t x ω))
    rw [he.self_of_nhds]
    have he' : (fun v => siteFlow R sites S T s v x ω) =ᶠ[𝓝[>] t]
        (fun v => flow R s v x ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)] with v hv
      exact hv.symm
    exact hc.congr' he'
  · intro t
    obtain ⟨sites,S,T,he⟩ := flow_locally_finite hg s x t
    obtain ⟨z,hz⟩ := (siteFlow_isCadlag R sites S T s x ω).tendsto_nhdsLT t
    have he' : (fun v => siteFlow R sites S T s v x ω) =ᶠ[𝓝[<] t]
        (fun v => flow R s v x ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)] with v hv
      exact hv.symm
    exact ⟨z, hz.congr' he'⟩

/-- Whole graphical path with its evaluation sigma algebra. -/
def pathMap (R : Rates) (s : ℝ) (x : ℤ) : Sample → (ℝ → ℤ) :=
  fun ω t => flow R s t x ω

theorem pathMap_measurable (R : Rates) (s : ℝ) (x : ℤ) : Measurable (pathMap R s x) :=
  Measurable.of_eval fun t => flow_measurable R s t x

/-- Actual infinite-volume graphical path law. Identification of its
one-particle transition kernel with the birth--death semigroup is separate. -/
def pathLaw (R : Rates) (s : ℝ) (x : ℤ) : Measure (ℝ → ℤ) :=
  (law R).map (pathMap R s x)

instance pathLaw_probability (R : Rates) (s : ℝ) (x : ℤ) :
    IsProbabilityMeasure (pathLaw R s x) := by
  unfold pathLaw
  infer_instance

/-- Uniform compact-time stabilization to the constructed infinite flow,
rather than to an unspecified limiting object. -/
theorem compact_stabilization {R : Rates} {ω : Sample} (hg : Good R ω)
    (M : ℝ) (a b : ℤ) :
    ∃ l r : ℤ, l < a ∧ b < r ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ s t : ℝ, |s| ≤ M → |t| ≤ M → ∀ x ∈ Icc l r,
        finite R (box n) s t x ω = flow R s t x ω := by
  obtain ⟨l,r,hla,hbr,hl,hr⟩ := hg.2 M a b
  obtain ⟨N,hN⟩ := exists_interval_subset_box l r
  refine ⟨l,r,hla,hbr,N,?_⟩
  intro n hn s t hs ht x hx
  rw [flow_eq_finite_of_barriers hg.1 hx hs ht hl hr]
  exact finite_restrict hg.1 (hN n hn) hx
    (fun v hsv hvt => hl v (abs_le_of_between hs ht hsv hvt))
    (fun v hsv hvt => hr v (abs_le_of_between hs ht hsv hvt))

/-- Actual finite-volume stabilization at every start/end time and site. -/
theorem eventually_box_eq_flow {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (x : ℤ) :
    ∀ᶠ n in atTop, finite R (box n) s t x ω = flow R s t x ω := by
  obtain ⟨l,r,hlx,hxr,N,hN⟩ := compact_stabilization hg (max |s| |t|) x x
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN n hn s t (le_max_left _ _) (le_max_right _ _) x ⟨hlx.le,hxr.le⟩

/-- The shared flow field includes every real starting time and every
integer initial site on one actual clock sample. -/
def flowMap (R : Rates) : Sample → (ℝ → ℝ → ℤ → ℤ) :=
  fun ω s t x => flow R s t x ω

theorem flowMap_measurable (R : Rates) : Measurable (flowMap R) :=
  Measurable.of_eval fun s => Measurable.of_eval fun t =>
    Measurable.of_eval fun x => flow_measurable R s t x

/-- The common graphical coupling, distinct from the as-yet-unidentified
one-particle birth--death transition law. -/
def flowLaw (R : Rates) : Measure (ℝ → ℝ → ℤ → ℤ) := (law R).map (flowMap R)

instance flowLaw_probability (R : Rates) : IsProbabilityMeasure (flowLaw R) := by
  unfold flowLaw
  infer_instance

/-- All path regularity and stabilization assertions hold simultaneously
for every starting time and site under the actual driving probability law. -/
theorem ae_bounded_flow (E : BoundedPaths.Environment) :
    ∀ᵐ ω ∂law E.rates,
      (∀ s x, IsCadlag (fun t => flow E.rates s t x ω)) ∧
      (∀ s t, Monotone (fun x => flow E.rates s t x ω)) ∧
      (∀ s u t, s ≤ u → u ≤ t → ∀ x,
        flow E.rates s t x ω = flow E.rates u t (flow E.rates s u x ω) ω) ∧
      (∀ s t x, ∀ᶠ n in atTop,
        finite E.rates (box n) s t x ω = flow E.rates s t x ω) := by
  filter_upwards [ae_good E] with ω hg
  exact ⟨flow_isCadlag hg, flow_monotone hg,
    fun _ _ _ hsu hut x => flow_comp hg hsu hut x,
    eventually_box_eq_flow hg⟩

end KM.Graphical.InfiniteFlow
