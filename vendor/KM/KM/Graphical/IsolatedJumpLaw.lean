module

public import KM.Graphical.LocalJumpLaw
public import KM.Graphical.FlowShift

/-! Isolated one-arrow events for the actual infinite graphical flow.
Only the two adjacent sites touched by the particle are suppressed, giving
an explicit lower bound on each actual graphical jump probability. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace KM.Graphical.IsolatedJumpLaw
open DetStructures.Path.Clock LocalJumpLaw InfiniteFlow FiniteFlow FiniteArrows ClockIncrements

/-- The actual destination of a single nearest-neighbor arrow. -/
def destination (x : ℤ) (dir : KM.Direction) : ℤ :=
  match dir with | .right => x+1 | .left => x-1

/-- The two adjacent departure/arrival sites, with both outgoing directions. -/
def jumpChannels (x : ℤ) (dir : KM.Direction) : Finset Channel :=
  Finset.Icc (min x (destination x dir)) (max x (destination x dir)) ×ˢ Finset.univ

theorem selected_mem (x : ℤ) (dir : KM.Direction) : (x,dir) ∈ jumpChannels x dir := by
  simp [jumpChannels]

/-- Exactly one selected active arrow and no other outgoing arrows from the
two touched sites. Erased auxiliary channels contribute no fake arrows. -/
def IsolatedJump (R : Rates) (t : ℝ) (x : ℤ) (dir : KM.Direction) (ω : Sample) : Prop :=
  ∀ c ∈ jumpChannels x dir, channelCount R t c ω = if c=(x,dir) then 1 else 0

/-- A count of one produces one actual arrow time, and only that time, in
(0,t]. The positive selected rate is derived from the actual count. -/
theorem one_count_unique_arrow (R : Rates) (t : ℝ) (ht : 0 ≤ t) (c : Channel) (ω : Sample)
    (hg : GoodClock (ω (c.1,c.2,true))) (hc : channelCount R t c ω = 1) :
    ∃ u : ℝ, 0 < u ∧ u ≤ t ∧ ArrowAt R ω c.1 c.2 u ∧
      ∀ v : ℝ, 0 < v → v ≤ t → ArrowAt R ω c.1 c.2 v → v=u := by
  have hr : 0 < channelRate R c.1 c.2 := by
    by_contra hn
    simp [channelCount, clockCount, hn] at hc
  have hcount : count t (ω (c.1,c.2,true)) = 1 := by
    simpa only [channelCount, clockCount, hr, ite_true] using hc
  have hw := (count_eq_iff hg ht 1).mp hcount
  refine ⟨epoch (ω (c.1,c.2,true)) 1, Graphical.epoch_pos hg 0, hw.1, ?_, ?_⟩
  · exact (FlowShift.positive_arrow_iff (Graphical.epoch_pos hg 0) hg).mpr ⟨hr,0,rfl⟩
  · intro v hv hvt har
    obtain ⟨_,n,hn⟩ := (FlowShift.positive_arrow_iff hv hg).mp har
    have hle : n+1 ≤ count t (ω (c.1,c.2,true)) := (le_count_iff hg ht _).mpr (hn ▸ hvt)
    have hn0 : n=0 := by omega
    simpa only [hn0, zero_add] using hn.symm

/-- Exact isolated-event mass for the finite neighboring channel set. -/
theorem isolatedJump_mass (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    law E.rates {ω | IsolatedJump E.rates t x dir ω} =
      ENNReal.ofReal (channelRate E.rates x dir * t *
        Real.exp (-(∑ c ∈ jumpChannels x dir, channelRate E.rates c.1 c.2)*t)) := by
  rw [show {ω | IsolatedJump E.rates t x dir ω} =
      {ω | ∀ c ∈ jumpChannels x dir, channelCount E.rates t c ω = if c=(x,dir) then 1 else 0}
    from rfl, finite_channelCount_mass E.rates t ht _ _ (fun c _ => channelRate_nonneg E c.1 c.2)]
  have hm (c : Channel) : mass (channelRate E.rates c.1 c.2) t (if c=(x,dir) then 1 else 0) =
      ENNReal.ofReal (Real.exp (-channelRate E.rates c.1 c.2*t)) *
        (if c=(x,dir) then ENNReal.ofReal (channelRate E.rates x dir*t) else 1) := by
    by_cases hc : c=(x,dir)
    · subst c
      simp only [ite_true, mass, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp [hc, mass]
  simp_rw [hm]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' (jumpChannels x dir) (x,dir) (fun _ => ENNReal.ofReal (channelRate E.rates x dir*t)),
    ite_eq_left (selected_mem x dir),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  have he : (∑ c ∈ jumpChannels x dir, -channelRate E.rates c.1 c.2*t) =
      -(∑ c ∈ jumpChannels x dir, channelRate E.rates c.1 c.2)*t := by
    rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [he, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

/-- The isolated event follows its single arrow in the actual stabilized
infinite flow, using the adjacent sites as literal barriers. -/
theorem flow_eq_destination_of_isolated {R : Rates} {t : ℝ} (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) {ω : Sample} (hω : NoSimultaneous R ω)
    (hg : GoodClock (ω (x,dir,true))) (hjump : IsolatedJump R t x dir ω) :
    flow R 0 t x ω = destination x dir := by
  have hselected : channelCount R t (x,dir) ω = 1 := by
    simpa only [ite_true] using hjump (x,dir) (selected_mem x dir)
  obtain ⟨u,hu,hut,har,hunique⟩ := one_count_unique_arrow R t ht (x,dir) ω hg hselected
  have hzero (c : Channel) (hc : c ∈ jumpChannels x dir) (hne : c ≠ (x,dir)) :
      channelCount R t c ω = 0 := by simpa only [hne, ite_false] using hjump c hc
  let l := min x (destination x dir)
  let r := max x (destination x dir)
  have hx : x ∈ Icc l r := ⟨min_le_left _ _, le_max_left _ _⟩
  have hleftne : (l,KM.Direction.left) ≠ (x,dir) := by
    cases dir <;> simp [l, destination]
  have hrightne : (r,KM.Direction.right) ≠ (x,dir) := by
    cases dir <;> simp [r, destination]
  have hleftmem : (l,KM.Direction.left) ∈ jumpChannels x dir := by
    simp only [jumpChannels, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
    dsimp [l, r]
    exact ⟨le_rfl, min_le_max⟩
  have hrightmem : (r,KM.Direction.right) ∈ jumpChannels x dir := by
    simp only [jumpChannels, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
    dsimp [l, r]
    exact ⟨min_le_max, le_rfl⟩
  rw [flow_eq_finite_interval hω hx
    (fun v hv hvt => zero_count_no_arrow R t (l,.left) ω (hzero _ hleftmem hleftne) v hv hvt)
    (fun v hv hvt => zero_count_no_arrow R t (r,.right) ω (hzero _ hrightmem hrightne) v hv hvt),
    finite_eq_run hω]
  have hevents : siteEvents R (Finset.Icc l r) 0 t ω = [(u,⟨x,dir⟩)] := by
    apply actual_events_ext hω (siteEvents_nodup R _ 0 t ω) (by simp)
      (siteEvents_sorted R _ 0 t ω) (by simp)
    · intro a ha
      exact ((mem_siteEvents_iff R _ 0 t ω a).mp ha).2.2.2
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact har
    · intro a
      constructor
      · intro ha
        obtain ⟨hs,hv,hvt,ha⟩ := (mem_siteEvents_iff R _ 0 t ω a).mp ha
        have hc : (a.2.site,a.2.direction) ∈ jumpChannels x dir := by
          exact Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩
        by_cases he : (a.2.site,a.2.direction) = (x,dir)
        · have hsx := congrArg (fun c : Channel => c.1) he
          have hdir := congrArg (fun c : Channel => c.2) he
          change a.2.site=x at hsx
          change a.2.direction=dir at hdir
          have htime : a.1=u := hunique a.1 hv hvt (by simpa only [hsx,hdir] using ha)
          apply List.mem_singleton.mpr
          exact Prod.ext htime (congrArg₂ Arrow.mk hsx hdir)
        · exact (zero_count_no_arrow R t _ ω (hzero _ hc he) a.1 hv hvt ha).elim
      · intro ha
        obtain rfl := List.mem_singleton.mp ha
        exact actual_mem_siteEvents R _ 0 t ω (Finset.mem_Icc.mpr hx) hu hut har
  rw [hevents]
  cases dir <;> simp [run, update, destination]


/-- Total actual outgoing rate at a site, with empty channels already erased. -/
def exitRate (R : Rates) (x : ℤ) : ℝ :=
  channelRate R x .right + channelRate R x .left

theorem sum_jumpChannels (R : Rates) (x : ℤ) (dir : KM.Direction) :
    (∑ c ∈ jumpChannels x dir, channelRate R c.1 c.2) =
      exitRate R x + exitRate R (destination x dir) := by
  have hs : Finset.Icc (min x (destination x dir)) (max x (destination x dir)) =
      {x,destination x dir} := by
    cases dir <;> ext z <;> simp only [destination, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] <;> omega
  have hd : (Finset.univ : Finset KM.Direction) = {.right,.left} := by
    ext dir
    cases dir <;> simp
  have hne : x ≠ destination x dir := by cases dir <;> dsimp [destination] <;> omega
  simp [jumpChannels, hs, hd, Finset.sum_product, hne, exitRate]

/-- The actual jump probability dominates a concrete isolated-arrow event. -/
theorem flow_jump_lower_bound (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    ENNReal.ofReal (channelRate E.rates x dir * t *
      Real.exp (-(exitRate E.rates x + exitRate E.rates (destination x dir))*t)) ≤
        law E.rates {ω | flow E.rates 0 t x ω = destination x dir} := by
  have hs : ∀ᵐ ω ∂law E.rates, IsolatedJump E.rates t x dir ω →
      flow E.rates 0 t x ω = destination x dir := by
    filter_upwards [ae_noSimultaneous E.rates, ae_all_good E.rates] with ω hω hg hjump
    exact flow_eq_destination_of_isolated ht x dir hω (hg (x,dir,true)) hjump
  have h := measure_mono_ae hs
  change law E.rates {ω | IsolatedJump E.rates t x dir ω} ≤
    law E.rates {ω | flow E.rates 0 t x ω = destination x dir} at h
  rw [isolatedJump_mass E t ht x dir, sum_jumpChannels] at h
  exact h

theorem flow_jump_lower_bound_real (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    channelRate E.rates x dir * t *
      Real.exp (-(exitRate E.rates x + exitRate E.rates (destination x dir))*t) ≤
        (law E.rates).real {ω | flow E.rates 0 t x ω = destination x dir} := by
  have h := ENNReal.toReal_mono (measure_ne_top (law E.rates) _)
    (flow_jump_lower_bound E t ht x dir)
  simpa only [ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg (channelRate_nonneg E x dir) ht) (Real.exp_pos _).le), measureReal_def] using h

/-- Original right-jump lower bound, including the reflecting wall. -/
theorem flow_right_lower_bound (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (hx : 0 ≤ x) :
    ENNReal.ofReal (E.rates.birth x * t *
      Real.exp (-(E.rates.birth x + E.rates.death x +
        (E.rates.birth (x+1) + E.rates.death (x+1)))*t)) ≤
          law E.rates {ω | flow E.rates 0 t x ω = x+1} := by
  have hx' : InLattice E.rates.lattice x := Or.inr hx
  have hx1 : InLattice E.rates.lattice (x+1) := Or.inr (by omega)
  simpa only [destination, exitRate, channelRate, hx', hx1, ite_true] using
    flow_jump_lower_bound E t ht x .right

/-- Original left-jump lower bound at a positive live site. -/
theorem flow_left_lower_bound (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (hx : 0 < x) :
    ENNReal.ofReal (E.rates.death x * t *
      Real.exp (-(E.rates.birth x + E.rates.death x +
        (E.rates.birth (x-1) + E.rates.death (x-1)))*t)) ≤
          law E.rates {ω | flow E.rates 0 t x ω = x-1} := by
  have hx' : InLattice E.rates.lattice x := Or.inr hx.le
  have hx1 : InLattice E.rates.lattice (x-1) := Or.inr (by omega)
  simpa only [destination, exitRate, channelRate, hx', hx1, ite_true] using
    flow_jump_lower_bound E t ht x .left

/-- The actual reflecting-wall path cannot jump into the cemetery. -/
theorem flow_wall_left_mass_zero (E : BoundedPaths.Environment) (t : ℝ) :
    law E.rates {ω | flow E.rates 0 t 0 ω = -1} = 0 := by
  have he : {ω | flow E.rates 0 t 0 ω = -1} = (∅ : Set Sample) := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    have hn := flow_halfLine_nonneg E (s := 0) (t := t) (ω := ω) (x := 0) le_rfl
    omega
  rw [he, measure_empty]

end KM.Graphical.IsolatedJumpLaw
