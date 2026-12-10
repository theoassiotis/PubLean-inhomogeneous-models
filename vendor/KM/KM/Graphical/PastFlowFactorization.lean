module

public import KM.Graphical.FutureFlowIndependence
public import Mathlib.Algebra.Order.Floor.Ring

                                                                         
                                                                              
                                                                            
                                                                   

                                                                         
                                                                               
                                                                   
                                                                                 
                                                                              
                                                                        
                                                                          
                                                                       
                                                                        
                                                                          
                                                                         
                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.PastFlowFactorization
open DetStructures.Path.Clock ClockRenewal ClockPastFuture
open FiniteFlow InfiniteFlow FutureFlowIndependence

/-- Keep every completed holding interval, then add an explicit unit-spaced
clock after the deterministic cut. -/
def prefixClock (s : ℝ≥0) (ω : Space) (n : ℕ) : ℝ :=
  if n < count s ω then ω n else
    if n = count s ω then (s : ℝ) - epoch ω (count s ω) + 1 else 1

theorem epoch_prefixClock (s : ℝ≥0) (ω : Space) (n : ℕ) :
    epoch (prefixClock s ω) n =
      if n ≤ count s ω then epoch ω n else (s : ℝ) + (n - count s ω : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [epoch_succ, ih]
    by_cases hn : n < count s ω
    · have hn' : n ≤ count s ω := by omega
      have hn1 : n + 1 ≤ count s ω := by omega
      simp only [prefixClock, hn, ite_true, hn', hn1]
      exact (epoch_succ ω n).symm
    · by_cases he : n = count s ω
      · subst n
        simp only [le_refl, ite_true, prefixClock, lt_self_iff_false, ite_false,
          Nat.add_one_le_iff, lt_self_iff_false, Nat.add_sub_cancel_left, Nat.cast_one]
        ring
      · have hn' : ¬ n ≤ count s ω := by omega
        have hn1 : ¬ n + 1 ≤ count s ω := by omega
        have hd : n + 1 - count s ω = (n - count s ω) + 1 := by omega
        simp only [prefixClock, hn, he, hn', hn1, ite_false, hd, Nat.cast_add, Nat.cast_one]
        ring

theorem prefixClock_good (s : ℝ≥0) {ω : Space} (hω : GoodClock ω) :
    GoodClock (prefixClock s ω) := by
  constructor
  · intro n
    unfold prefixClock
    split_ifs with hn he
    · exact hω.1 n
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (epoch_count_le hω s.2)) zero_lt_one
    · exact zero_lt_one
  · apply tendsto_atTop.2
    intro M
    obtain ⟨K, hK⟩ := exists_nat_gt (M - (s : ℝ) + (count s ω : ℝ))
    filter_upwards [eventually_ge_atTop (max (count s ω + 1) K)] with n hn
    have hnN : count s ω ≤ n := by omega
    have hnN' : ¬ n ≤ count s ω := by omega
    have hnK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    rw [epoch_prefixClock, ite_eq_right hnN', Nat.cast_sub hnN]
    linarith

/-- Every epoch already observed at the cut is preserved exactly. -/
theorem epoch_prefixClock_of_le (s : ℝ≥0) (ω : Space) {n : ℕ}
    (hn : n ≤ count s ω) : epoch (prefixClock s ω) n = epoch ω n := by
  rw [epoch_prefixClock, ite_eq_left hn]

/-- Counts on the complete observed past are unchanged. -/
theorem count_prefixClock_past (s : ℝ≥0) {ω : Space} (hω : GoodClock ω)
    {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    count t (prefixClock s ω) = count t ω := by
  have hm : count t ω ≤ count s ω := count_mono hω ht hts
  apply (count_eq_iff (prefixClock_good s hω) ht (count t ω)).2
  constructor
  · rw [epoch_prefixClock_of_le s ω hm]
    exact epoch_count_le hω ht
  · by_cases hm1 : count t ω + 1 ≤ count s ω
    · rw [epoch_prefixClock_of_le s ω hm1]
      exact count_upper hω t
    · rw [epoch_prefixClock, ite_eq_right hm1]
      have he : count t ω = count s ω := by omega
      rw [he, Nat.add_sub_cancel_left, Nat.cast_one]
      linarith

/-- The explicit extension has the natural unit-rate deterministic tail. -/
theorem count_prefixClock_future (s : ℝ≥0) {ω : Space} (hω : GoodClock ω)
    {t : ℝ} (hst : (s : ℝ) < t) :
    count t (prefixClock s ω) = count s ω + ⌊t - (s : ℝ)⌋₊ := by
  have ht : 0 ≤ t := s.2.trans hst.le
  have hdiff : 0 ≤ t - (s : ℝ) := by linarith
  have hfloor := Nat.floor_le hdiff
  have hupper := Nat.lt_floor_add_one (t - (s : ℝ))
  apply (count_eq_iff (prefixClock_good s hω) ht _).2
  constructor
  · by_cases hk : ⌊t - (s : ℝ)⌋₊ = 0
    · rw [hk, Nat.add_zero, epoch_prefixClock_of_le s ω le_rfl]
      exact (epoch_count_le hω s.2).trans hst.le
    · rw [epoch_prefixClock, ite_eq_right (by omega :
        ¬ count s ω + ⌊t - (s : ℝ)⌋₊ ≤ count s ω), Nat.add_sub_cancel_left]
      linarith
  · rw [epoch_prefixClock, ite_eq_right (by omega :
      ¬ count s ω + ⌊t - (s : ℝ)⌋₊ + 1 ≤ count s ω)]
    have he : count s ω + ⌊t - (s : ℝ)⌋₊ + 1 - count s ω = ⌊t - (s : ℝ)⌋₊ + 1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    linarith

/-- Extend a past count trace to a full rational count trace using the
explicit deterministic unit-spaced tail. -/
def extendPastTrace (s : ℝ≥0) (T : PastTime s → ℕ) (q : RatTime) : ℕ :=
  if hq : (q.1 : ℝ) ≤ s then
    T ⟨⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩, hq⟩
  else T ⟨s, le_rfl⟩ + ⌊(q.1 : ℝ) - (s : ℝ)⌋₊

theorem extendPastTrace_measurable (s : ℝ≥0) : Measurable (extendPastTrace s) := by
  apply Measurable.of_eval
  intro q
  unfold extendPastTrace
  split_ifs with hq
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).add_const _

/-- The extended observed trace is exactly the encoding of the actual
prefix-preserving good clock completion. -/
theorem extendPastTrace_pastPath (s : ℝ≥0) {ω : Space} (hω : GoodClock ω) :
    extendPastTrace s (pastPath s ω) = encode (prefixClock s ω) := by
  funext q
  unfold extendPastTrace
  split_ifs with hq
  · exact (count_prefixClock_past s hω (Rat.cast_nonneg.mpr q.2) hq).symm
  · exact (count_prefixClock_future s hω (lt_of_not_ge hq)).symm

/-- Explicit measurable completion from the count trace alone; the existing
measurable decoder totalizes values outside the good encoded range. -/
def completedClock (s : ℝ≥0) (T : PastTime s → ℕ) : Space :=
  decode (extendPastTrace s T)

theorem completedClock_measurable (s : ℝ≥0) : Measurable (completedClock s) :=
  decode_measurable.comp (extendPastTrace_measurable s)

theorem completedClock_pastPath (s : ℝ≥0) {ω : Space} (hω : GoodClock ω) :
    completedClock s (pastPath s ω) = prefixClock s ω := by
  rw [completedClock, extendPastTrace_pastPath s hω, decode_encode (prefixClock_good s hω)]

/-- The whole sampled field completed measurably using only its past traces. -/
def completedField (s : ℝ≥0) (T : Index → PastTime s → ℕ) : Sample :=
  fun k => completedClock s (T k)

theorem completedField_measurable (s : ℝ≥0) : Measurable (completedField s) :=
  Measurable.of_eval fun k => (completedClock_measurable s).comp (measurable_pi_apply k)

theorem completedField_pastField (s : ℝ≥0) {ω : Sample} (hω : ∀ k, GoodClock (ω k)) :
    completedField s (pastField s ω) = fun k => prefixClock s (ω k) := by
  funext k
  exact completedClock_pastPath s (hω k)

/-- The deterministic prefix completion applied to each actual channel. -/
def prefixField (s : ℝ≥0) (ω : Sample) : Sample := fun k => prefixClock s (ω k)

/-- Exactly the same positive epochs occur before or at the cutoff. -/
theorem prefixClock_epochs_iff (s : ℝ≥0) {ω : Space} (hω : GoodClock ω)
    {u : ℝ} (hu : u ≤ s) :
    (∃ n, epoch (prefixClock s ω) (n + 1) = u) ↔ ∃ n, epoch ω (n + 1) = u := by
  constructor
  · rintro ⟨n, hn⟩
    have hle : n + 1 ≤ count s ω := by
      by_contra h
      rw [epoch_prefixClock, ite_eq_right h] at hn
      have hp : (0 : ℝ) < (n + 1 - count s ω : ℕ) := by
        exact_mod_cast (show 0 < n + 1 - count s ω by omega)
      linarith
    exact ⟨n, (epoch_prefixClock_of_le s ω hle).symm.trans hn⟩
  · rintro ⟨n, hn⟩
    have hle : n + 1 ≤ count s ω := (le_count_iff hω s.2 _).2 (hn.trans_le hu)
    exact ⟨n, (epoch_prefixClock_of_le s ω hle).trans hn⟩

/-- The completed field retains exactly the actual arrows in (0,s]. -/
theorem prefixField_arrow_iff {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hω : ∀ k, GoodClock (ω k)) {x : ℤ} {dir : Direction} {u : ℝ}
    (hu : 0 < u) (hus : u ≤ s) :
    ArrowAt R ω x dir u ↔ ArrowAt R (prefixField s ω) x dir u := by
  rw [positive_arrow_iff_general hu, positive_arrow_iff_general hu]
  change (0 < channelRate R x dir ∧ GoodClock (ω (x,dir,true)) ∧
      ∃ n, epoch (ω (x,dir,true)) (n+1) = u) ↔
    (0 < channelRate R x dir ∧ GoodClock (prefixClock s (ω (x,dir,true))) ∧
      ∃ n, epoch (prefixClock s (ω (x,dir,true))) (n+1) = u)
  rw [prefixClock_epochs_iff s (hω _) hus]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun _ => prefixClock_good s (hω _), fun _ => hω _⟩

/-- Every exhaustive finite driver on a nonnegative past window is retained.
Only the reference field needs the actual no-simultaneity property. -/
theorem siteEvents_prefixField_eq {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hn : NoSimultaneous R ω) (hω : ∀ k, GoodClock (ω k)) (sites : Finset ℤ)
    {a b : ℝ} (ha : 0 ≤ a) (hbs : b ≤ s) :
    siteEvents R sites a b ω = siteEvents R sites a b (prefixField s ω) := by
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he
    exact ((mem_siteEvents_iff R sites a b ω e).mp he).2.2.2
  · intro e he
    have hw := (mem_siteEvents_iff R sites a b (prefixField s ω) e).mp he
    exact (prefixField_arrow_iff s hω (ha.trans_lt hw.2.1) (hw.2.2.1.trans hbs)).mpr hw.2.2.2
  · intro e
    simp only [mem_siteEvents_iff]
    constructor <;> rintro ⟨hs,hat,hbt,har⟩
    · exact ⟨hs,hat,hbt,(prefixField_arrow_iff s hω (ha.trans_lt hat) (hbt.trans hbs)).mp har⟩
    · exact ⟨hs,hat,hbt,(prefixField_arrow_iff s hω (ha.trans_lt hat) (hbt.trans hbs)).mpr har⟩

theorem finite_prefixField_eq {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hn : NoSimultaneous R ω) (hω : ∀ k, GoodClock (ω k)) (sites : Finset ℤ)
    {a b : ℝ} (ha : 0 ≤ a) (hbs : b ≤ s) (x : ℤ) :
    finite R sites a b x ω = finite R sites a b x (prefixField s ω) := by
  rw [DualInfiniteFlow.finite_eq_run_all, DualInfiniteFlow.finite_eq_run_all,
    siteEvents_prefixField_eq s hn hω sites ha hbs]

/-- Stabilized actual past flows are retained even though the deterministic
tail completion need not have a globally good future graphical environment. -/
theorem flow_prefixField_eq {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hg : InfiniteFlow.Good R ω) (hω : ∀ k, GoodClock (ω k))
    {a b : ℝ} (ha : 0 ≤ a) (hbs : b ≤ s) (x : ℤ) :
    flow R a b x ω = flow R a b x (prefixField s ω) := by
  symm
  apply flow_eq_of_eventually
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_box_eq_flow hg a b x)
  exact ⟨N,fun n hn => (finite_prefixField_eq s hg.1 hω (box n) ha hbs x).symm.trans (hN n hn)⟩

/-- Actual nonnegative-time flow history at all observation times through s.
The additional restriction a≤b is unnecessary for the factorization. -/
def pastFlowMap (R : Rates) (s : ℝ≥0) (ω : Sample)
    (a b : PastTime s) (x : ℤ) : ℤ := flow R a.1 b.1 x ω

theorem pastFlowMap_measurable (R : Rates) (s : ℝ≥0) : Measurable (pastFlowMap R s) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b => Measurable.of_eval fun x =>
    flow_measurable R a.1 b.1 x

/-- A concrete measurable past-history factor using only the observed field. -/
def pastFactor (R : Rates) (s : ℝ≥0) (T : Index → PastTime s → ℕ)
    (a b : PastTime s) (x : ℤ) : ℤ := flow R a.1 b.1 x (completedField s T)

theorem pastFactor_measurable (R : Rates) (s : ℝ≥0) : Measurable (pastFactor R s) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b => Measurable.of_eval fun x =>
    (flow_measurable R a.1 b.1 x).comp (completedField_measurable s)

theorem pastFactor_eq {R : Rates} (s : ℝ≥0) {ω : Sample}
    (hg : InfiniteFlow.Good R ω) (hω : ∀ k, GoodClock (ω k)) :
    pastFactor R s (pastField s ω) = pastFlowMap R s ω := by
  funext a b x
  change flow R a.1 b.1 x (completedField s (pastField s ω)) = flow R a.1 b.1 x ω
  rw [completedField_pastField s hω]
  exact (flow_prefixField_eq s hg hω a.1.2 b.2 x).symm

/-- The whole actual sampled past flow is a measurable function of the
actual sampled past count field, on a single probability-one event. -/
theorem ae_pastFactor (E : BoundedPaths.Environment) (s : ℝ≥0) :
    ∀ᵐ ω ∂law E.rates, pastFactor E.rates s (pastField s ω) = pastFlowMap E.rates s ω := by
  filter_upwards [InfiniteFlow.ae_good E, ae_all_good E.rates] with ω hg hω
  exact pastFactor_eq s hg hω

/-- Explicit endpoint factor, directly usable as a past-measurable random
starting state in the actual future-flow independence theorem. -/
def endpointFactor (R : Rates) (s : ℝ≥0) (x : ℤ) (T : Index → PastTime s → ℕ) : ℤ :=
  flow R 0 s x (completedField s T)

theorem endpointFactor_measurable (R : Rates) (s : ℝ≥0) (x : ℤ) :
    Measurable (endpointFactor R s x) :=
  (flow_measurable R 0 s x).comp (completedField_measurable s)

theorem ae_endpointFactor (E : BoundedPaths.Environment) (s : ℝ≥0) (x : ℤ) :
    ∀ᵐ ω ∂law E.rates,
      endpointFactor E.rates s x (pastField s ω) = flow E.rates 0 s x ω := by
  filter_upwards [InfiniteFlow.ae_good E, ae_all_good E.rates] with ω hg hω
  change flow E.rates 0 s x (completedField s (pastField s ω)) = _
  rw [completedField_pastField s hω]
  exact (flow_prefixField_eq s hg hω le_rfl le_rfl x).symm

/-- Independence now applies to the actual past flow history itself, not
only to its sampled driving count field. -/
theorem pastFlow_indep_futureFlow (E : BoundedPaths.Environment) (s : ℝ≥0) :
    IndepFun (pastFlowMap E.rates s) (FlowShift.shiftedPositiveFlowMap E.rates s) (law E.rates) := by
  have h := (pastField_indep_futureFlow E s).comp (pastFactor_measurable E.rates s) measurable_id
  exact h.congr (ae_pastFactor E s) Filter.EventuallyEq.rfl

#print axioms completedClock_pastPath
#print axioms pastFactor_eq
#print axioms ae_endpointFactor
#print axioms pastFlow_indep_futureFlow

end KM.Graphical.PastFlowFactorization
