module

public import KM.Graphical.InfiniteFlow
public import KM.Graphical.DualEnvironment

/-! The backward shifted graphical flow, with the exact reversed endpoint
convention: primal `(s,t]` becomes `[-t,-s)`. Its finite drivers are the
reversed, shifted actual primal arrows, not an assumed dual process law. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
namespace KM.Graphical.DualInfiniteFlow
open FiniteArrows FiniteFlow InfiniteFlow

/-- Oppositely oriented empty channels, used to bound inverse cuts. -/
def InverseBarriers (R : Rates) (ω : Sample) : Prop :=
  ∀ M : ℝ, ∀ a b : ℤ, ∃ l r : ℤ, l < a ∧ b < r ∧
    (∀ t, |t| ≤ M → ¬ ArrowAt R ω l .right t) ∧
    (∀ t, |t| ≤ M → ¬ ArrowAt R ω r .left t)

theorem ae_inverseBarriers (R : Rates) {C : ℝ}
    (hC : ∀ x dir, samplingRate (channelRate R x dir) ≤ C) :
    ∀ᵐ ω ∂law R, InverseBarriers R ω := by
  have hright : ∀ᵐ ω ∂law R, ∀ m : ℕ,
      ∃ᶠ (n : ℕ) in atTop, GapBarrier R ω (n : ℤ) .left (m : ℝ) := by
    apply ae_all_iff.mpr
    intro m
    exact ae_frequently_gapBarrier R Nat.cast_injective .left
      (fun n => hC n .left) (Nat.cast_nonneg m)
  have hleft : ∀ᵐ ω ∂law R, ∀ m : ℕ,
      ∃ᶠ (n : ℕ) in atTop, GapBarrier R ω (-(n : ℤ)) .right (m : ℝ) := by
    apply ae_all_iff.mpr
    intro m
    exact ae_frequently_gapBarrier R (neg_injective.comp Nat.cast_injective) .right
      (fun n => hC (-(n : ℤ)) .right) (Nat.cast_nonneg m)
  filter_upwards [hright, hleft] with ω hr hl
  intro M a b
  obtain ⟨m, hm⟩ := exists_nat_gt M
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-a) b)
  obtain ⟨r, hNr, hrg⟩ := (frequently_atTop.mp (hr m)) N
  obtain ⟨l, hNl, hlg⟩ := (frequently_atTop.mp (hl m)) N
  refine ⟨-(l : ℤ), (r : ℤ), ?_, ?_, ?_, ?_⟩
  · have hNa : -(a : ℤ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hNl' : (N : ℤ) ≤ l := by exact_mod_cast hNl
    omega
  · have hNb : b < N := lt_of_le_of_lt (le_max_right _ _) hN
    have hNr' : (N : ℤ) ≤ r := by exact_mod_cast hNr
    omega
  · intro t ht
    exact gapBarrier_no_arrow hlg (ht.trans hm.le)
  · intro t ht
    exact gapBarrier_no_arrow hrg (ht.trans hm.le)

/-- One probability-one event for the primal and backward dual constructions. -/
def Good (R : Rates) (ω : Sample) : Prop := InfiniteFlow.Good R ω ∧ InverseBarriers R ω

theorem ae_good (E : BoundedPaths.Environment) : ∀ᵐ ω ∂law E.rates, Good E.rates ω := by
  filter_upwards [InfiniteFlow.ae_good E,
    ae_inverseBarriers E.rates (fun x dir => samplingRate_le_max (bounded_channelRate_le E x dir))]
    with ω hp hi
  exact ⟨hp,hi⟩

/-- The complete finite driver already lies in its defining time window. -/
theorem finite_eq_run_all (R : Rates) (ω : Sample) (sites : Finset ℤ) (s t : ℝ) (x : ℤ) :
    finite R sites s t x ω = run ((siteEvents R sites s t ω).map Prod.snd) x := by
  rw [finite, siteFlow, eventFlow_eq_run]
  have he : (siteEvents R sites s t ω).filter
      (fun a => decide (s < a.1 ∧ a.1 ≤ t)) = siteEvents R sites s t ω := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hw := (mem_siteEvents_iff R sites s t ω a).mp ha
    simpa only [decide_eq_true_eq] using And.intro hw.2.1 hw.2.2.1
  rw [he]

/-- The actual backward dual of one finite spatial driver. -/
def finiteDual (R : Rates) (sites : Finset ℤ) (s t : ℝ) (y : ℤ) (ω : Sample) : ℤ :=
  dualRun ((siteEvents R sites s t ω).map Prod.snd) y

theorem finite_order (R : Rates) (sites : Finset ℤ) (s t : ℝ) (x y : ℤ) (ω : Sample) :
    finite R sites s t x ω ≤ y ↔ x ≤ finiteDual R sites s t y ω := by
  rw [finite_eq_run_all]
  exact run_le_iff _ x y

theorem finiteDual_eq_iff (R : Rates) (sites : Finset ℤ) (s t : ℝ) (y z : ℤ) (ω : Sample) :
    finiteDual R sites s t y ω = z ↔
      finite R sites s t z ω ≤ y ∧ ¬ finite R sites s t (z + 1) ω ≤ y := by
  rw [finite_order, finite_order]
  omega

theorem finiteDual_measurable (R : Rates) (sites : Finset ℤ) (s t : ℝ) (y : ℤ) :
    Measurable (finiteDual R sites s t y) := by
  apply measurable_to_countable
  intro ω
  have he : (finiteDual R sites s t y) ⁻¹' {finiteDual R sites s t y ω} =
      {v | finite R sites s t (finiteDual R sites s t y ω) v ≤ y} ∩
      {v | ¬ finite R sites s t (finiteDual R sites s t y ω + 1) v ≤ y} := by
    ext v
    exact finiteDual_eq_iff R sites s t y _ v
  rw [he]
  exact (measurableSet_le (finite_measurable R sites s t _) measurable_const).inter
    (measurableSet_le (finite_measurable R sites s t _) measurable_const).compl

/-- A no-right-arrow site is an upper barrier for every trajectory
started on its left. -/
theorem run_le_barrier (as : List Arrow) {l x : ℤ} (hx : x ≤ l)
    (hl : ∀ a ∈ as, a.site = l → a.direction ≠ .right) : run as x ≤ l := by
  induction as generalizing x with
  | nil => exact hx
  | cons a as ih =>
    apply ih ?_ (fun b hb => hl b (List.mem_cons_of_mem a hb))
    have ha := hl a List.mem_cons_self
    cases a with
    | mk z dir => cases dir <;> simp_all [update] <;> split_ifs <;> omega

theorem run_ge_barrier (as : List Arrow) {r x : ℤ} (hx : r ≤ x)
    (hr : ∀ a ∈ as, a.site = r → a.direction ≠ .left) : r ≤ run as x := by
  induction as generalizing x with
  | nil => exact hx
  | cons a as ih =>
    apply ih ?_ (fun b hb => hr b (List.mem_cons_of_mem a hb))
    have ha := hr a List.mem_cons_self
    cases a with
    | mk z dir => cases dir <;> simp_all [update] <;> split_ifs <;> omega

theorem flow_le_barrier {R : Rates} {ω : Sample} {s t : ℝ} {l x : ℤ} (hx : x ≤ l)
    (hl : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω l .right v) : flow R s t x ω ≤ l := by
  unfold flow
  rw [finite_eq_run_all]
  apply run_le_barrier _ hx
  intro a ha hal had
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  have hae := (mem_siteEvents_iff R _ s t ω e).mp he
  exact hl e.1 hae.2.1 hae.2.2.1 (by simpa only [hal, had] using hae.2.2.2)

theorem flow_ge_barrier {R : Rates} {ω : Sample} {s t : ℝ} {r x : ℤ} (hx : r ≤ x)
    (hr : ∀ v, s < v → v ≤ t → ¬ ArrowAt R ω r .left v) : r ≤ flow R s t x ω := by
  unfold flow
  rw [finite_eq_run_all]
  apply run_ge_barrier _ hx
  intro a ha har had
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  have hae := (mem_siteEvents_iff R _ s t ω e).mp he
  exact hr e.1 hae.2.1 hae.2.2.1 (by simpa only [har, had] using hae.2.2.2)

/-- Every primal cut is nonempty and bounded above, proved from actual
opposite-direction barriers rather than an assumed properness condition. -/
theorem cut_nonempty_bddAbove {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (y : ℤ) :
    {x : ℤ | flow R s t x ω ≤ y}.Nonempty ∧ BddAbove {x : ℤ | flow R s t x ω ≤ y} := by
  let M := max |s| |t|
  obtain ⟨l,r,hly,hyr,hl,hr⟩ := hg.2 M y y
  have hleft : flow R s t l ω ≤ l := flow_le_barrier le_rfl
    (fun v hsv hvt => hl v (abs_le_of_between (le_max_left _ _) (le_max_right _ _) hsv hvt))
  have hright : r ≤ flow R s t r ω := flow_ge_barrier le_rfl
    (fun v hsv hvt => hr v (abs_le_of_between (le_max_left _ _) (le_max_right _ _) hsv hvt))
  refine ⟨⟨l,hleft.trans hly.le⟩, r, ?_⟩
  intro x hx
  by_contra hxr
  have hm := flow_monotone hg.1 s t (show r ≤ x by omega)
  change flow R s t x ω ≤ y at hx
  change flow R s t r ω ≤ flow R s t x ω at hm
  omega

/-- The literal bilateral inverse cut of the constructed primal flow. -/
def inverseCut (R : Rates) (s t : ℝ) (y : ℤ) (ω : Sample) : ℤ :=
  sSup {x : ℤ | flow R s t x ω ≤ y}

theorem inverseCut_isGreatest {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (y : ℤ) :
    IsGreatest {x : ℤ | flow R s t x ω ≤ y} (inverseCut R s t y ω) := by
  obtain ⟨hn,hb⟩ := cut_nonempty_bddAbove hg s t y
  exact ⟨Int.csSup_mem hn hb, fun _ hx => le_csSup hb hx⟩

theorem order_inverseCut {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (x y : ℤ) : flow R s t x ω ≤ y ↔ x ≤ inverseCut R s t y ω := by
  constructor
  · exact fun h => (inverseCut_isGreatest hg s t y).2 h
  · intro h
    exact (flow_monotone hg.1 s t h).trans (inverseCut_isGreatest hg s t y).1

/-- Stabilization of the actual reversed shifted finite drivers. -/
def Stable (R : Rates) (s t : ℝ) (y : ℤ) (ω : Sample) (N : ℕ) : Prop :=
  ∀ n ≥ N, finiteDual R (box n) s t y ω = finiteDual R (box N) s t y ω

theorem measurableSet_stable (R : Rates) (s t : ℝ) (y : ℤ) (N : ℕ) :
    MeasurableSet {ω | Stable R s t y ω N} := by
  simp only [Stable, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (finiteDual_measurable R (box n) s t y)
      (finiteDual_measurable R (box N) s t y)

theorem exists_stable_or_no_stable (R : Rates) (s t : ℝ) (y : ℤ) (ω : Sample) :
    ∃ N, Stable R s t y ω N ∨ ¬ ∃ k, Stable R s t y ω k := by
  by_cases h : ∃ k, Stable R s t y ω k
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,Or.inl hk⟩
  · exact ⟨0,Or.inr h⟩

/-- The backward dual is an actual stabilized reversed-arrow value.
The erased exceptional case uses its finite box-zero driver. -/
def dualFlow (R : Rates) (s t : ℝ) (y : ℤ) (ω : Sample) : ℤ :=
  finiteDual R (box (Nat.find (exists_stable_or_no_stable R s t y ω))) s t y ω

theorem dualFlow_measurable (R : Rates) (s t : ℝ) (y : ℤ) : Measurable (dualFlow R s t y) := by
  unfold dualFlow
  apply Measurable.find (fun n => finiteDual_measurable R (box n) s t y)
  intro n
  exact (measurableSet_stable R s t y n).union (by
    change MeasurableSet {ω : Sample | ¬ ∃ k, Stable R s t y ω k}
    have he : {ω : Sample | ¬ ∃ k, Stable R s t y ω k} =
        (⋃ k : ℕ, {ω : Sample | Stable R s t y ω k})ᶜ := by ext ω; simp
    rw [he]
    exact (MeasurableSet.iUnion (fun k => measurableSet_stable R s t y k)).compl)

theorem dualFlow_eq_of_eventually {R : Rates} {ω : Sample} {s t : ℝ} {y z : ℤ}
    (h : ∃ N : ℕ, ∀ n ≥ N, finiteDual R (box n) s t y ω = z) :
    dualFlow R s t y ω = z := by
  obtain ⟨N,hN⟩ := h
  have hstable : Stable R s t y ω N := by intro n hn; rw [hN n hn, hN N le_rfl]
  have hs := (Nat.find_spec (exists_stable_or_no_stable R s t y ω)).resolve_right
    (not_not_intro ⟨N,hstable⟩)
  unfold dualFlow
  exact (hs (max N (Nat.find (exists_stable_or_no_stable R s t y ω)))
    (le_max_right _ _)).symm.trans (hN _ (le_max_left _ _))

theorem eventually_finiteDual_eq_inverseCut {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (y : ℤ) :
    ∀ᶠ n in atTop, finiteDual R (box n) s t y ω = inverseCut R s t y ω := by
  let z := inverseCut R s t y ω
  have hz : flow R s t z ω ≤ y := (inverseCut_isGreatest hg s t y).1
  have hsucc : ¬ flow R s t (z+1) ω ≤ y := by
    intro h
    have hle := (order_inverseCut hg s t (z+1) y).mp h
    change z+1 ≤ z at hle
    omega
  filter_upwards [eventually_box_eq_flow hg.1 s t z,
    eventually_box_eq_flow hg.1 s t (z+1)] with n hn hn'
  exact (finiteDual_eq_iff R (box n) s t y z ω).mpr ⟨hn ▸ hz, hn' ▸ hsucc⟩

/-- The actual reversed-arrow flow is exactly the literal inverse cut. -/
theorem dualFlow_eq_inverseCut {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (y : ℤ) : dualFlow R s t y ω = inverseCut R s t y ω := by
  apply dualFlow_eq_of_eventually
  exact eventually_atTop.mp (eventually_finiteDual_eq_inverseCut hg s t y)

/-- Pathwise Siegmund order relation, including arbitrary arrow endpoints. -/
theorem order_dualFlow {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (x y : ℤ) : flow R s t x ω ≤ y ↔ x ≤ dualFlow R s t y ω := by
  rw [dualFlow_eq_inverseCut hg]
  exact order_inverseCut hg s t x y

theorem eventually_box_eq_dualFlow {R : Rates} {ω : Sample} (hg : Good R ω)
    (s t : ℝ) (y : ℤ) :
    ∀ᶠ n in atTop, finiteDual R (box n) s t y ω = dualFlow R s t y ω := by
  rw [dualFlow_eq_inverseCut hg]
  exact eventually_finiteDual_eq_inverseCut hg s t y

/-- Backward composition reverses the order of primal composition. -/
theorem dualFlow_comp {R : Rates} {ω : Sample} (hg : Good R ω)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (y : ℤ) :
    dualFlow R s t y ω = dualFlow R s u (dualFlow R u t y ω) ω := by
  have he (x : ℤ) : x ≤ dualFlow R s t y ω ↔
      x ≤ dualFlow R s u (dualFlow R u t y ω) ω := by
    rw [← order_dualFlow hg, ← order_dualFlow hg, flow_comp hg.1 hsu hut,
      order_dualFlow hg]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem dualFlow_monotone {R : Rates} {ω : Sample} (hg : Good R ω) (s t : ℝ) :
    Monotone (fun y => dualFlow R s t y ω) := by
  intro y z hyz
  change dualFlow R s t y ω ≤ dualFlow R s t z ω
  apply (order_dualFlow hg s t _ z).mp
  exact ((order_dualFlow hg s t _ y).mpr le_rfl).trans hyz

@[simp] theorem dualFlow_same_time (R : Rates) (s : ℝ) (y : ℤ) (ω : Sample) :
    dualFlow R s s y ω = y := by
  apply dualFlow_eq_of_eventually
  refine ⟨0,fun n _ => ?_⟩
  apply (finiteDual_eq_iff R (box n) s s y y ω).mpr
  simp

/-- Half-line event lists have exactly the reflecting primal wall rule. -/
theorem siteEvents_halfLine (E : BoundedPaths.Environment) (sites : Finset ℤ)
    (s t : ℝ) (ω : Sample) :
    ∀ a ∈ (siteEvents E.rates sites s t ω).map Prod.snd, OriginalHalfLineArrow a := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact events_halfLine E.rates E.positive E.halfLine _ s t ω he

@[simp] theorem finiteDual_cemetery (E : BoundedPaths.Environment) (sites : Finset ℤ)
    (s t : ℝ) (ω : Sample) : finiteDual E.rates sites s t (-1) ω = -1 :=
  dualRun_cemetery _ (siteEvents_halfLine E sites s t ω)

@[simp] theorem dualFlow_cemetery (E : BoundedPaths.Environment) (s t : ℝ) (ω : Sample) :
    dualFlow E.rates s t (-1) ω = -1 := by
  unfold dualFlow
  exact finiteDual_cemetery E _ s t ω

theorem dualFlow_ge_cemetery (E : BoundedPaths.Environment) {y : ℤ} (hy : -1 ≤ y)
    (s t : ℝ) (ω : Sample) : -1 ≤ dualFlow E.rates s t y ω := by
  unfold dualFlow finiteDual
  exact dualRun_ge_cemetery _ (siteEvents_halfLine E _ s t ω) hy

/-- The source live-site cut explicitly assigns -1 to an empty cut. -/
def halfLineInverseCut (R : Rates) (s t : ℝ) (y : ℤ) (ω : Sample) : ℤ :=
  if {x : ℤ | 0 ≤ x ∧ flow R s t x ω ≤ y}.Nonempty then
    sSup {x : ℤ | 0 ≤ x ∧ flow R s t x ω ≤ y}
  else -1

theorem liveCut_nonempty_iff {R : Rates} {ω : Sample} (hg : Good R ω) (s t : ℝ) (y : ℤ) :
    {x : ℤ | 0 ≤ x ∧ flow R s t x ω ≤ y}.Nonempty ↔ 0 ≤ dualFlow R s t y ω := by
  constructor
  · rintro ⟨x,hx,hxy⟩
    exact hx.trans ((order_dualFlow hg s t x y).mp hxy)
  · intro hy
    exact ⟨dualFlow R s t y ω,hy,(order_dualFlow hg s t _ y).mpr le_rfl⟩

/-- The half-line inverse cut equals the actual backward dual, including
its empty-cut value -1 and its absorbing cemetery. -/
theorem halfLineInverseCut_eq_dualFlow (E : BoundedPaths.Environment) {ω : Sample}
    (hg : Good E.rates ω) (s t : ℝ) {y : ℤ} (hy : -1 ≤ y) :
    halfLineInverseCut E.rates s t y ω = dualFlow E.rates s t y ω := by
  by_cases h : 0 ≤ dualFlow E.rates s t y ω
  · have hgreat : IsGreatest {x : ℤ | 0 ≤ x ∧ flow E.rates s t x ω ≤ y}
        (dualFlow E.rates s t y ω) := by
      refine ⟨⟨h,(order_dualFlow hg s t _ y).mpr le_rfl⟩,?_⟩
      exact fun x hx => (order_dualFlow hg s t x y).mp hx.2
    rw [halfLineInverseCut, ite_eq_left ((liveCut_nonempty_iff hg s t y).mpr h), hgreat.csSup_eq]
  · have hempty := not_congr (liveCut_nonempty_iff hg s t y) |>.mpr h
    rw [halfLineInverseCut, ite_eq_right hempty]
    have hge := dualFlow_ge_cemetery E hy s t ω
    omega

/-- The common measurable backward dual field on the same clock sample. -/
def dualFlowMap (R : Rates) : Sample → (ℝ → ℝ → ℤ → ℤ) :=
  fun ω s t y => dualFlow R s t y ω

theorem dualFlowMap_measurable (R : Rates) : Measurable (dualFlowMap R) :=
  Measurable.of_eval fun s => Measurable.of_eval fun t =>
    Measurable.of_eval fun y => dualFlow_measurable R s t y

/-- Exact shifted reflection of an actual primal arrow. -/
theorem dualArrow_actual (R : Rates) (hR : PositiveRates R) (ω : Sample)
    (a : Arrow) (t : ℝ) (ha : ArrowAt R ω a.site a.direction t) :
    ArrowAt (dualRates R) (dualSample ω) (dualArrow a).site (dualArrow a).direction (-t) := by
  obtain ⟨b,n,hn⟩ := ha
  rcases a with ⟨x,dir⟩
  cases dir with
  | right =>
    refine ⟨!b,n,?_⟩
    have he := arrowTime_dual R hR ω (x,.left,!b) n
    simp only [dualIndex, Bool.not_not] at he
    simpa only [dualArrow, hn, Option.map_some] using he
  | left =>
    refine ⟨!b,n,?_⟩
    have he := arrowTime_dual R hR ω (x-1,.right,!b) n
    simp only [dualIndex, Bool.not_not, sub_add_cancel] at he
    simpa only [dualArrow, hn, Option.map_some] using he

/-- A timed arrow reflected in time and shifted by the source inverse-cut
rule. This is not merely direction reversal at its old source. -/
def reflected (a : TimedArrow) : TimedArrow := (-a.1, dualArrow a.2)

/-- The exact chronological dual driver of the primal interval `(s,t]`.
Its time interval is `[-t,-s)`, including the opposite endpoints. -/
def dualEvents (R : Rates) (sites : Finset ℤ) (s t : ℝ) (ω : Sample) : List TimedArrow :=
  ((siteEvents R sites s t ω).reverse).map reflected

theorem dualEvents_sorted (R : Rates) (sites : Finset ℤ) (s t : ℝ) (ω : Sample) :
    (dualEvents R sites s t ω).Pairwise (fun a b => a.1 ≤ b.1) := by
  exact ((siteEvents_sorted R sites s t ω).reverse).map reflected
    (fun a b h => neg_le_neg h)

theorem dualEvents_actual (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ)
    (s t : ℝ) (ω : Sample) {a : TimedArrow} (ha : a ∈ dualEvents R sites s t ω) :
    -t ≤ a.1 ∧ a.1 < -s ∧
      ArrowAt (dualRates R) (dualSample ω) a.2.site a.2.direction a.1 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  have hw := (mem_siteEvents_iff R sites s t ω e).mp (List.mem_reverse.mp he)
  exact ⟨neg_le_neg hw.2.2.1, neg_lt_neg hw.2.1, dualArrow_actual R hR ω e.2 e.1 hw.2.2.2⟩

/-- The finite dual value literally follows the reflected actual arrows. -/
theorem finiteDual_eq_run_dualEvents (R : Rates) (sites : Finset ℤ) (s t : ℝ)
    (y : ℤ) (ω : Sample) :
    finiteDual R sites s t y ω = run ((dualEvents R sites s t ω).map Prod.snd) y := by
  simp only [finiteDual, dualRun, dualEvents, List.map_reverse, List.map_map,
    reflected, Function.comp_def]

/-- The infinite dual is eventually the run of actual dual-clock arrows
with the exact reversed time convention. -/
theorem eventually_actual_dual_driver {R : Rates} (hR : PositiveRates R) {ω : Sample}
    (hg : Good R ω) (s t : ℝ) (y : ℤ) :
    ∀ᶠ n in atTop,
      dualFlow R s t y ω = run ((dualEvents R (box n) s t ω).map Prod.snd) y ∧
      ∀ a ∈ dualEvents R (box n) s t ω, -t ≤ a.1 ∧ a.1 < -s ∧
        ArrowAt (dualRates R) (dualSample ω) a.2.site a.2.direction a.1 := by
  filter_upwards [eventually_box_eq_dualFlow hg s t y] with n hn
  exact ⟨hn.symm.trans (finiteDual_eq_run_dualEvents R (box n) s t y ω),
    fun _ ha => dualEvents_actual R hR (box n) s t ω ha⟩

/-- The inverse source shift from a dual arrow to its primal arrow. -/
def primalArrow (a : Arrow) : Arrow :=
  match a.direction with
  | .right => ⟨a.site + 1,.left⟩
  | .left => ⟨a.site,.right⟩

@[simp] theorem primalArrow_dualArrow (a : Arrow) : primalArrow (dualArrow a) = a := by
  rcases a with ⟨x,dir⟩
  cases dir <;> simp [dualArrow,primalArrow]

@[simp] theorem dualArrow_primalArrow (a : Arrow) : dualArrow (primalArrow a) = a := by
  rcases a with ⟨x,dir⟩
  cases dir <;> simp [dualArrow,primalArrow]

theorem primalArrow_actual (R : Rates) (hR : PositiveRates R) (ω : Sample)
    (a : Arrow) (u : ℝ)
    (ha : ArrowAt (dualRates R) (dualSample ω) a.site a.direction u) :
    ArrowAt R ω (primalArrow a).site (primalArrow a).direction (-u) := by
  obtain ⟨b,n,hn⟩ := ha
  rw [arrowTime_dual R hR ω (a.site,a.direction,b) n] at hn
  obtain ⟨v,hv,hvu⟩ := Option.map_eq_some_iff.mp hn
  have hvu' : v = -u := by linarith
  subst v
  rcases a with ⟨x,dir⟩
  cases dir <;> exact ⟨!b,n,hv⟩

theorem dualArrow_actual_iff (R : Rates) (hR : PositiveRates R) (ω : Sample)
    (a : Arrow) (t : ℝ) :
    ArrowAt (dualRates R) (dualSample ω) (dualArrow a).site (dualArrow a).direction (-t) ↔
      ArrowAt R ω a.site a.direction t := by
  constructor
  · intro h
    simpa only [primalArrow_dualArrow, neg_neg] using
      primalArrow_actual R hR ω (dualArrow a) (-t) h
  · exact dualArrow_actual R hR ω a t

theorem reflected_injective : Function.Injective reflected := by
  intro a b h
  have ht : a.1 = b.1 := neg_injective (congrArg Prod.fst h)
  have ha := congrArg (fun e : TimedArrow => primalArrow e.2) h
  simp only [reflected,primalArrow_dualArrow] at ha
  exact Prod.ext ht ha

theorem dualEvents_nodup (R : Rates) (sites : Finset ℤ) (s t : ℝ) (ω : Sample) :
    (dualEvents R sites s t ω).Nodup :=
  List.Nodup.map reflected_injective (List.nodup_reverse.mpr (siteEvents_nodup R sites s t ω))

/-- Full membership description of the actual reversed shifted driver. -/
theorem mem_dualEvents_iff (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ)
    (s t : ℝ) (ω : Sample) (a : TimedArrow) :
    a ∈ dualEvents R sites s t ω ↔
      (primalArrow a.2).site ∈ sites ∧ -t ≤ a.1 ∧ a.1 < -s ∧
        ArrowAt (dualRates R) (dualSample ω) a.2.site a.2.direction a.1 := by
  constructor
  · intro ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have hw := (mem_siteEvents_iff R sites s t ω e).mp (List.mem_reverse.mp he)
    exact ⟨by simpa only [reflected,primalArrow_dualArrow] using hw.1,
      neg_le_neg hw.2.2.1,neg_lt_neg hw.2.1,dualArrow_actual R hR ω e.2 e.1 hw.2.2.2⟩
  · rintro ⟨hsite,ht,hs,ha⟩
    apply List.mem_map.mpr
    refine ⟨(-a.1,primalArrow a.2),List.mem_reverse.mpr ?_,?_⟩
    · apply (mem_siteEvents_iff R sites s t ω _).mpr
      exact ⟨hsite,by linarith,by linarith,primalArrow_actual R hR ω a.2 a.1 ha⟩
    · simp only [reflected,neg_neg,dualArrow_primalArrow,Prod.mk.eta]

                                                                         
                                                                      
def EndpointFree (R : Rates) (ω : Sample) (s t : ℝ) : Prop :=
  ∀ x dir, ¬ ArrowAt R ω x dir s ∧ ¬ ArrowAt R ω x dir t

theorem ae_endpointFree (R : Rates) (s t : ℝ) : ∀ᵐ ω ∂law R, EndpointFree R ω s t := by
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro dir
  have hs : ∀ᵐ ω ∂law R, ¬ ArrowAt R ω x dir s := by
    rw [ae_iff]
    simpa only [not_not] using measure_arrowAt_zero R x dir s
  have ht : ∀ᵐ ω ∂law R, ¬ ArrowAt R ω x dir t := by
    rw [ae_iff]
    simpa only [not_not] using measure_arrowAt_zero R x dir t
  filter_upwards [hs,ht] with ω hs ht
  exact ⟨hs,ht⟩

theorem endpointFree_dual (R : Rates) (hR : PositiveRates R) {ω : Sample} {s t : ℝ}
    (hf : EndpointFree R ω s t) : EndpointFree (dualRates R) (dualSample ω) (-t) (-s) := by
  intro x dir
  constructor
  · intro h
    have hp := primalArrow_actual R hR ω (⟨x,dir⟩ : Arrow) (-t) h
    exact (hf _ _).2 (by simpa only [neg_neg] using hp)
  · intro h
    have hp := primalArrow_actual R hR ω (⟨x,dir⟩ : Arrow) (-s) h
    exact (hf _ _).1 (by simpa only [neg_neg] using hp)

theorem primalArrow_site_mem {l r : ℤ} (a : Arrow) (ha : a.site ∈ Finset.Icc l r) :
    (primalArrow a).site ∈ Finset.Icc l (r+1) := by
  rcases a with ⟨x,dir⟩
  cases dir <;> simp_all [primalArrow] <;> omega

/-- On an interval avoiding endpoint arrows, the exact reflected list
and the ordinary transformed-clock list have identical localized events. -/
theorem dualEvents_restrict (R : Rates) (hR : PositiveRates R) {ω : Sample}
    (hn : NoSimultaneous (dualRates R) (dualSample ω)) {s t : ℝ}
    (hf : EndpointFree R ω s t) {sites : Finset ℤ} {l r : ℤ}
    (hsub : Finset.Icc l (r+1) ⊆ sites) :
    (dualEvents R sites s t ω).filter (fun a => decide (a.2.site ∈ Finset.Icc l r)) =
      siteEvents (dualRates R) (Finset.Icc l r) (-t) (-s) (dualSample ω) := by
  have hfd := endpointFree_dual R hR hf
  apply actual_events_ext hn ((dualEvents_nodup R sites s t ω).filter _)
    (siteEvents_nodup _ _ _ _ _) ((dualEvents_sorted R sites s t ω).filter _)
    (siteEvents_sorted _ _ _ _ _)
  · intro a ha
    exact (dualEvents_actual R hR sites s t ω (List.mem_filter.mp ha).1).2.2
  · intro a ha
    exact ((mem_siteEvents_iff _ _ _ _ _ a).mp ha).2.2.2
  · intro a
    simp only [List.mem_filter,decide_eq_true_eq,mem_dualEvents_iff R hR,mem_siteEvents_iff]
    constructor
    · rintro ⟨⟨_,ht,hs,ha⟩,hsite⟩
      have hne : a.1 ≠ -t := by intro h; exact (hfd a.2.site a.2.direction).1 (h ▸ ha)
      exact ⟨hsite,lt_of_le_of_ne ht (Ne.symm hne),hs.le,ha⟩
    · rintro ⟨hsite,ht,hs,ha⟩
      have hne : a.1 ≠ -s := by intro h; exact (hfd a.2.site a.2.direction).2 (h ▸ ha)
      exact ⟨⟨hsub (primalArrow_site_mem a.2 hsite),ht.le,
        lt_of_le_of_ne hs hne,ha⟩,hsite⟩

/-- Reflection of time preserves the numerical clock-rate bound. -/
theorem dual_samplingRate_le (E : BoundedPaths.Environment) (x : ℤ) (dir : Direction) :
    samplingRate (channelRate (dualRates E.rates) x dir) ≤ max E.clock 1 := by
  rw [← channelRate_dualIndex E.rates E.positive (x,dir,true)]
  exact samplingRate_le_max (bounded_channelRate_le E _ _)

/-- The transformed actual environment itself supports the full ordinary
forward flow on a probability-one event. Its wall is absorbing, not reflecting. -/
theorem ae_transformed_good (E : BoundedPaths.Environment) :
    ∀ᵐ ω ∂law E.rates, InfiniteFlow.Good (dualRates E.rates) (dualSample ω) := by
  apply ae_of_ae_map measurable_dualSample.aemeasurable
  rw [map_dualSample E.rates E.positive]
  filter_upwards [ae_noSimultaneous (dualRates E.rates),
    ae_hasBarriers (dualRates E.rates) (dual_samplingRate_le E)] with ω hn hb
  exact ⟨hn,hb⟩

/-- A finite reversed driver localizes to the ordinary transformed driver
when both endpoint conventions coincide on the actual sample. -/
theorem finiteDual_eq_transformed_interval (R : Rates) (hR : PositiveRates R) {ω : Sample}
    (hn : NoSimultaneous (dualRates R) (dualSample ω)) {s t M : ℝ}
    (hs : |s| ≤ M) (ht : |t| ≤ M) (hf : EndpointFree R ω s t)
    {sites : Finset ℤ} {l r y : ℤ} (hsub : Finset.Icc l (r+1) ⊆ sites)
    (hy : y ∈ Icc l r)
    (hl : ∀ v, |v| ≤ M → ¬ ArrowAt (dualRates R) (dualSample ω) l .left v)
    (hr : ∀ v, |v| ≤ M → ¬ ArrowAt (dualRates R) (dualSample ω) r .right v) :
    finiteDual R sites s t y ω =
      finite (dualRates R) (Finset.Icc l r) (-t) (-s) y (dualSample ω) := by
  rw [finiteDual_eq_run_dualEvents,finite_eq_run_all]
  have hwin (e : TimedArrow) (he : e ∈ dualEvents R sites s t ω) : |e.1| ≤ M := by
    have hw := dualEvents_actual R hR sites s t ω he
    have hsa := abs_le.mp hs
    have hta := abs_le.mp ht
    apply abs_le.mpr
    constructor <;> linarith [hw.1,hw.2.1]
  have hleft : ∀ a ∈ (dualEvents R sites s t ω).map Prod.snd,
      a.site = l → a.direction ≠ .left := by
    intro a ha hal had
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact hl e.1 (hwin e he) (by
      simpa only [hal,had] using (dualEvents_actual R hR sites s t ω he).2.2)
  have hright : ∀ a ∈ (dualEvents R sites s t ω).map Prod.snd,
      a.site = r → a.direction ≠ .right := by
    intro a ha har had
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact hr e.1 (hwin e he) (by
      simpa only [har,had] using (dualEvents_actual R hR sites s t ω he).2.2)
  rw [run_filter_Icc _ hy hleft hright,List.filter_map]
  simp only [Function.comp_def]
  have he := dualEvents_restrict R hR hn hf hsub
  have he' : (dualEvents R sites s t ω).filter
      (fun a => decide (a.2.site ∈ Icc l r)) =
      siteEvents (dualRates R) (Finset.Icc l r) (-t) (-s) (dualSample ω) := by
    simpa only [mem_Icc,Finset.mem_Icc] using he
  rw [he']

/-- Comparison with the ordinary transformed forward flow is exact when
neither deterministic endpoint is an arrow. The global backward flow keeps
its own `[-t,-s)` convention at all other endpoints. -/
theorem dualFlow_eq_transformed (R : Rates) (hR : PositiveRates R) {ω : Sample}
    (hd : InfiniteFlow.Good (dualRates R) (dualSample ω)) {s t : ℝ}
    (hf : EndpointFree R ω s t) (y : ℤ) :
    dualFlow R s t y ω = flow (dualRates R) (-t) (-s) y (dualSample ω) := by
  let M := max |s| |t|
  have hs : |s| ≤ M := le_max_left _ _
  have ht : |t| ≤ M := le_max_right _ _
  obtain ⟨l,r,hly,hyr,hl,hr⟩ := hd.2 M y y
  have hy : y ∈ Icc l r := ⟨hly.le,hyr.le⟩
  have he := flow_eq_finite_of_barriers hd.1 hy (s := -t) (t := -s)
    (by simpa only [abs_neg] using ht)
    (by simpa only [abs_neg] using hs) hl hr
  obtain ⟨N,hN⟩ := exists_interval_subset_box l (r+1)
  apply dualFlow_eq_of_eventually
  refine ⟨N,fun n hn => ?_⟩
  rw [he]
  exact finiteDual_eq_transformed_interval R hR hd.1 hs ht hf (hN n hn) hy hl hr

/-- For each fixed pair of deterministic endpoints, every dual starting
site agrees simultaneously with the actual transformed-clock flow a.s. -/
theorem ae_dualFlow_eq_transformed (E : BoundedPaths.Environment) (s t : ℝ) :
    ∀ᵐ ω ∂law E.rates, ∀ y,
      dualFlow E.rates s t y ω = flow (dualRates E.rates) (-t) (-s) y (dualSample ω) := by
  filter_upwards [ae_transformed_good E,ae_endpointFree E.rates s t] with ω hd hf
  exact dualFlow_eq_transformed E.rates E.positive hd hf

/-- The one-step graphical dual distribution is exactly the graphical
flow distribution under the transformed clock law. No birth--death
semigroup identification is used in this statement. -/
theorem map_dualFlow_eq_transformed (E : BoundedPaths.Environment) (s t : ℝ) :
    (law E.rates).map (fun ω y => dualFlow E.rates s t y ω) =
      (law (dualRates E.rates)).map (fun ω y => flow (dualRates E.rates) (-t) (-s) y ω) := by
  have he : (fun ω y => dualFlow E.rates s t y ω) =ᵐ[law E.rates]
      (fun ω y => flow (dualRates E.rates) (-t) (-s) y (dualSample ω)) := by
    filter_upwards [ae_dualFlow_eq_transformed E s t] with ω hω
    exact funext hω
  rw [Measure.map_congr he]
  rw [← map_dualSample E.rates E.positive,Measure.map_map]
  · rfl
  · exact measurable_pi_iff.mpr fun y => flow_measurable (dualRates E.rates) (-t) (-s) y
  · exact measurable_dualSample

/-- Uniform stabilization of the actual backward drivers over all bounded
start/end times and every bounded set of dual starting sites. -/
theorem compact_dual_stabilization {R : Rates} {ω : Sample} (hg : Good R ω)
    (M : ℝ) (a b : ℤ) : ∃ N : ℕ, ∀ n ≥ N,
      ∀ s t : ℝ, |s| ≤ M → |t| ≤ M → ∀ y ∈ Icc a b,
        finiteDual R (box n) s t y ω = dualFlow R s t y ω := by
  obtain ⟨l,r,hla,hbr,hl,hr⟩ := hg.2 M a b
  obtain ⟨L,U,hLl,hrU,N,hN⟩ := compact_stabilization hg.1 M l r
  refine ⟨N,?_⟩
  intro n hn s t hs ht y hy
  have hleft : flow R s t l ω ≤ l := flow_le_barrier le_rfl
    (fun v hsv hvt => hl v (abs_le_of_between hs ht hsv hvt))
  have hright : r ≤ flow R s t r ω := flow_ge_barrier le_rfl
    (fun v hsv hvt => hr v (abs_le_of_between hs ht hsv hvt))
  have hlz : l ≤ dualFlow R s t y ω :=
    (order_dualFlow hg s t l y).mp (hleft.trans (hla.le.trans hy.1))
  have hyb : y ≤ b := hy.2
  have hzr : dualFlow R s t y ω < r := by
    by_contra h
    have hlow := (order_dualFlow hg s t r y).mpr (le_of_not_gt h)
    omega
  have hz : dualFlow R s t y ω ∈ Icc L U := by constructor <;> omega
  have hsucc : dualFlow R s t y ω + 1 ∈ Icc L U := by constructor <;> omega
  apply (finiteDual_eq_iff R (box n) s t y _ ω).mpr
  rw [hN n hn s t hs ht _ hz,hN n hn s t hs ht _ hsucc,order_dualFlow hg,order_dualFlow hg]
  omega

/-- A fixed finite master list represents every subinterval driver. -/
theorem finiteDual_eq_master {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    (sites : Finset ℤ) {S T s t : ℝ} (hSs : S ≤ s) (htT : t ≤ T) (y : ℤ) :
    finiteDual R sites s t y ω = dualRun (((siteEvents R sites S T ω).filter
      (fun a => decide (s < a.1 ∧ a.1 ≤ t))).map Prod.snd) y := by
  have he := siteEvents_restrict hn (Finset.Subset.refl sites) hSs htT
  have hf : (siteEvents R sites S T ω).filter
      (fun a => decide (s < a.1 ∧ a.1 ≤ t)) = siteEvents R sites s t ω := by
    rw [← he]
    apply List.filter_congr
    intro a ha
    have hsite := ((mem_siteEvents_iff R sites S T ω a).mp ha).1
    simp only [hsite,true_and]
  rw [hf]
  rfl

/-- Backward graphical paths cannot separate after meeting. -/
theorem dualFlow_coalescence {R : Rates} {ω : Sample} (hg : Good R ω)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) {x y : ℤ}
    (hmeet : dualFlow R u t x ω = dualFlow R u t y ω) :
    dualFlow R s t x ω = dualFlow R s t y ω := by
  rw [dualFlow_comp hg hsu hut x,dualFlow_comp hg hsu hut y,hmeet]

private theorem strict_threshold_left (a v : ℝ) :
    ∀ᶠ u in 𝓝[<] v, (a < u ↔ a < v) := by
  by_cases h : a < v
  · filter_upwards [Ioo_mem_nhdsLT h] with u hu
    exact iff_of_true hu.1 h
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact iff_of_false (not_lt_of_ge ((show u < v from hu).le.trans (le_of_not_gt h))) h

private theorem strict_threshold_right (a v : ℝ) :
    ∀ᶠ u in 𝓝[>] v, (a < u ↔ a ≤ v) := by
  by_cases h : a ≤ v
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact iff_of_true (h.trans_lt (show v < u from hu)) h
  · filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge h)] with u hu
    exact iff_of_false (not_lt_of_ge hu.2.le) h

/-- A reversed path includes a reflected arrow strictly before, rather
than at, its new observation time. This records `[-t,-s)` exactly. -/
def backwardPath (events : List TimedArrow) (y : ℤ) (v : ℝ) : ℤ :=
  dualRun ((events.filter (fun a => decide (-a.1 < v))).map Prod.snd) y

/-- Finite reversed graphical paths are left-continuous with right limits. -/
theorem backwardPath_isCaglad (events : List TimedArrow) (y : ℤ) :
    IsCaglad (backwardPath events y) := by
  constructor
  · intro v
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ u in 𝓝[<] v, ∀ a ∈ events, (-a.1 < u ↔ -a.1 < v) :=
      events.finite_toSet.eventually_all.mpr fun a _ => strict_threshold_left (-a.1) v
    filter_upwards [he] with u hu
    unfold backwardPath
    congr 2
    exact (List.filter_congr (fun a ha => by simp only [hu a ha])).symm
  · intro v
    refine ⟨dualRun ((events.filter (fun a => decide (-a.1 ≤ v))).map Prod.snd) y,
      tendsto_const_nhds.congr' ?_⟩
    have he : ∀ᶠ u in 𝓝[>] v, ∀ a ∈ events, (-a.1 < u ↔ -a.1 ≤ v) :=
      events.finite_toSet.eventually_all.mpr fun a _ => strict_threshold_right (-a.1) v
    filter_upwards [he] with u hu
    unfold backwardPath
    congr 2
    exact (List.filter_congr (fun a ha => by simp only [hu a ha])).symm

/-- Near any observation time the backward path follows one fixed
finite actual driver, uniformly throughout that neighborhood. -/
theorem dualFlow_locally_finite {R : Rates} {ω : Sample} (hg : Good R ω)
    (t : ℝ) (y : ℤ) (v : ℝ) :
    ∃ events : List TimedArrow, ∀ᶠ u in 𝓝 v,
      dualFlow R (-u) t y ω = backwardPath events y u := by
  let M := max |t| (max |v-1| |v+1|)
  have ht : |t| ≤ M := le_max_left _ _
  have hm : |v-1| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hp : |v+1| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N,hN⟩ := compact_dual_stabilization hg M y y
  let S := min (-v-1) t
  let events := siteEvents R (box N) S t ω
  refine ⟨events,?_⟩
  filter_upwards [Ioo_mem_nhds (show v-1 < v by linarith) (show v < v+1 by linarith)] with u hu
  have huM : |-u| ≤ M := by
    simpa only [abs_neg] using abs_le_of_between hm hp hu.1 hu.2.le
  have hSu : S ≤ -u := by
    have hS : S ≤ -v-1 := min_le_left _ _
    linarith [hu.2]
  rw [← hN N le_rfl (-u) t huM ht y ⟨le_rfl,le_rfl⟩,
    finiteDual_eq_master hg.1.1 (box N) hSu le_rfl]
  unfold backwardPath
  congr 2
  apply List.filter_congr
  intro a ha
  have hat := ((mem_siteEvents_iff R (box N) S t ω a).mp ha).2.2.1
  simp only [hat,and_true]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- The endpoint-exact time-reversed dual is càglàd, simultaneously at
all real times. Calling it globally càdlàg would swap arrow endpoints. -/
theorem dualFlow_reverse_isCaglad {R : Rates} {ω : Sample} (hg : Good R ω)
    (t : ℝ) (y : ℤ) : IsCaglad (fun v => dualFlow R (-v) t y ω) := by
  constructor
  · intro v
    obtain ⟨events,he⟩ := dualFlow_locally_finite hg t y v
    have hc := (backwardPath_isCaglad events y).isLeftContinuous v
    change Tendsto (fun u => dualFlow R (-u) t y ω) (𝓝[<] v)
      (𝓝 (dualFlow R (-v) t y ω))
    rw [he.self_of_nhds]
    have he' : (fun u => backwardPath events y u) =ᶠ[𝓝[<] v]
        (fun u => dualFlow R (-u) t y ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[<] v ≤ 𝓝 v)] with u hu
      exact hu.symm
    exact hc.congr' he'
  · intro v
    obtain ⟨events,he⟩ := dualFlow_locally_finite hg t y v
    obtain ⟨z,hz⟩ := (backwardPath_isCaglad events y).tendsto_nhdsGT v
    have he' : (fun u => backwardPath events y u) =ᶠ[𝓝[>] v]
        (fun u => dualFlow R (-u) t y ω) := by
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds : 𝓝[>] v ≤ 𝓝 v)] with u hu
      exact hu.symm
    exact ⟨z,hz.congr' he'⟩

/-- Joint primal/dual graphical field on the same actual arrow sample. -/
def jointFlowMap (R : Rates) : Sample →
    (ℝ → ℝ → ℤ → ℤ) × (ℝ → ℝ → ℤ → ℤ) :=
  fun ω => (InfiniteFlow.flowMap R ω, dualFlowMap R ω)

theorem jointFlowMap_measurable (R : Rates) : Measurable (jointFlowMap R) :=
  (InfiniteFlow.flowMap_measurable R).prodMk (dualFlowMap_measurable R)

/-- The common graphical coupling measure. A birth--death semigroup
identification of either marginal is a separate theorem. -/
def jointFlowLaw (R : Rates) : Measure ((ℝ → ℝ → ℤ → ℤ) × (ℝ → ℝ → ℤ → ℤ)) :=
  (law R).map (jointFlowMap R)

instance jointFlowLaw_probability (R : Rates) : IsProbabilityMeasure (jointFlowLaw R) := by
  unfold jointFlowLaw
  infer_instance

/-- All inverse-cut, path-regularity, and finite-volume assertions hold
on one probability-one event for all real endpoints and integer sites. -/
theorem ae_bounded_dualFlow (E : BoundedPaths.Environment) :
    ∀ᵐ ω ∂law E.rates,
      (∀ s t x y, flow E.rates s t x ω ≤ y ↔ x ≤ dualFlow E.rates s t y ω) ∧
      (∀ t y, IsCaglad (fun v => dualFlow E.rates (-v) t y ω)) ∧
      (∀ s t y, ∀ᶠ n in atTop,
        finiteDual E.rates (box n) s t y ω = dualFlow E.rates s t y ω) ∧
      (∀ s t y, -1 ≤ y →
        halfLineInverseCut E.rates s t y ω = dualFlow E.rates s t y ω) := by
  filter_upwards [ae_good E] with ω hg
  exact ⟨order_dualFlow hg,dualFlow_reverse_isCaglad hg,eventually_box_eq_dualFlow hg,
    fun s t y hy => halfLineInverseCut_eq_dualFlow E hg s t hy⟩

end KM.Graphical.DualInfiniteFlow
