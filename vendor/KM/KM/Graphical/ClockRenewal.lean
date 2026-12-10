module

public import KM.Graphical.ClockShift
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The actual residual exponential clock at a deterministic nonnegative
time. Its gaps and epochs are explicitly constructed from the original
clock, before proving their probability law. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace KM.Graphical.ClockRenewal
open DetStructures.Path.Clock ClockShift

/-- First gap is the remaining time to the next epoch; later gaps are
the actual unused suffix of the original holding-time sequence. -/
def residual (s : ℝ) (ω : Space) (n : ℕ) : ℝ :=
  if n = 0 then epoch ω (count s ω + 1) - s else ω (count s ω + n)

@[simp] theorem residual_zero (s : ℝ) (ω : Space) :
    residual s ω 0 = epoch ω (count s ω + 1) - s := by simp [residual]

@[simp] theorem residual_succ (s : ℝ) (ω : Space) (n : ℕ) :
    residual s ω (n+1) = ω (count s ω + (n+1)) := by simp [residual]

theorem residual_measurable (s : ℝ) : Measurable (residual s) := by
  have he : Measurable (fun p : ℕ × Space => epoch p.2 p.1) :=
    measurable_from_prod_countable_right fun n => measurable_epoch n
  have hv : Measurable (fun p : ℕ × Space => p.2 p.1) :=
    measurable_from_prod_countable_right fun n => measurable_pi_apply n
  apply measurable_pi_iff.mpr
  intro n
  cases n with
  | zero =>
    simpa only [residual_zero,Function.comp_def,id_eq] using
      (he.comp (((measurable_count s).add_const 1).prodMk measurable_id)).sub_const s
  | succ n =>
    simpa only [residual_succ,Function.comp_def,id_eq] using
      hv.comp (((measurable_count s).add_const (n+1)).prodMk measurable_id)

/-- Every positive epoch of the residual clock is the corresponding
original epoch translated by exactly s. -/
theorem epoch_residual_succ (s : ℝ) (ω : Space) (n : ℕ) :
    epoch (residual s ω) (n+1) = epoch ω (count s ω + n + 1) - s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [epoch_succ,ih,residual_succ]
    conv_rhs => rw [show count s ω + (n+1) + 1 = (count s ω + n + 1) + 1 by omega,epoch_succ]
    rw [show count s ω + (n+1) = count s ω + n + 1 by omega]
    ring

theorem residual_good {s : ℝ} {ω : Space} (hω : GoodClock ω) : GoodClock (residual s ω) := by
  constructor
  · intro n
    cases n with
    | zero => simpa only [residual_zero,Function.comp_def,id_eq] using sub_pos.mpr (count_upper hω s)
    | succ n => simpa only [residual_succ] using hω.1 (count s ω + (n+1))
  · apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp hω.2 (b+s)
    refine ⟨N+1,?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      rw [epoch_residual_succ]
      have h := hN (count s ω + k + 1) (by omega)
      linarith

/-- The residual clock's actual count is the original count increment,
at every nonnegative future observation time, on every good clock. -/
theorem count_residual {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {ω : Space}
    (hω : GoodClock ω) : count t (residual s ω) = count (s+t) ω - count s ω := by
  let k := count (s+t) ω - count s ω
  have hm : count s ω ≤ count (s+t) ω := count_mono hω hs (by linarith)
  have hk : count s ω + k = count (s+t) ω := by omega
  apply (count_eq_iff (residual_good hω) ht k).mpr
  constructor
  · cases hkcase : k with
    | zero => simpa only [epoch_zero] using ht
    | succ n =>
      rw [epoch_residual_succ]
      have hk' : count s ω + n + 1 = count (s+t) ω := by rw [hkcase] at hk; omega
      rw [hk']
      have he := epoch_count_le hω (add_nonneg hs ht)
      linarith
  · rw [epoch_residual_succ]
    have hu := count_upper hω (s+t)
    rw [hk]
    linarith

theorem ae_residual_good {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∀ᵐ ω ∂clockMeasure c, GoodClock (residual s ω) :=
  (ae_goodClock hc).mono fun _ hω => residual_good hω

/-- Nonnegative rational observation times form a countable trace. -/
abbrev RatTime := {q : ℚ // 0 ≤ q}

/-- Rational count observations determine every good clock epoch. -/
def encode (ω : Space) (q : RatTime) : ℕ := count (q.1 : ℝ) ω

theorem encode_measurable : Measurable encode :=
  measurable_pi_iff.mpr fun q => measurable_count (q.1 : ℝ)

private theorem epoch_le_of_encode_eq {u v : Space} (hu : GoodClock u) (hv : GoodClock v)
    (he : encode u = encode v) (n : ℕ) : epoch u n ≤ epoch v n := by
  by_contra h
  obtain ⟨q,hvq,hqu⟩ := exists_rat_btwn (lt_of_not_ge h)
  have hv0 : 0 ≤ epoch v n := by
    simpa only [epoch_zero] using (strictMono_epoch hv.1).monotone (show 0 ≤ n by omega)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := hv0.trans hvq.le
  have hq : 0 ≤ q := Rat.cast_nonneg.mp hq0
  have hcount := congrFun he (⟨q,hq⟩ : RatTime)
  change count (q : ℝ) u = count (q : ℝ) v at hcount
  have hnv : n ≤ count (q : ℝ) v := (le_count_iff hv hq0 n).mpr hvq.le
  have hnu : ¬ n ≤ count (q : ℝ) u := by
    intro hn
    exact not_le_of_gt hqu ((le_count_iff hu hq0 n).mp hn)
  exact hnu (hcount.symm ▸ hnv)

/-- No two good holding-time sequences have the same rational count trace. -/
theorem encode_injective_good {u v : Space} (hu : GoodClock u) (hv : GoodClock v)
    (he : encode u = encode v) : u = v := by
  have hep (n : ℕ) : epoch u n = epoch v n := le_antisymm
    (epoch_le_of_encode_eq hu hv he n) (epoch_le_of_encode_eq hv hu he.symm n)
  funext n
  have hs := hep (n+1)
  rw [epoch_succ,epoch_succ,hep n] at hs
  linarith

abbrev GoodSpace := {ω : Space // GoodClock ω}

/-- Rational encoding is a genuine measurable embedding on good clocks. -/
theorem encode_good_embedding : MeasurableEmbedding (fun ω : GoodSpace => encode ω.1) := by
  let : StandardBorelSpace GoodSpace := measurableSet_goodClock.standardBorel
  apply (encode_measurable.comp measurable_subtype_coe).measurableEmbedding
  intro u v h
  exact Subtype.ext (encode_injective_good u.2 v.2 h)

/-- An explicit default good clock is used only to totalize measurable
subtype-valued maps on the null exceptional set. -/
def defaultClock : Space := fun _ => 1

theorem defaultClock_good : GoodClock defaultClock := by
  constructor
  · intro n
    exact zero_lt_one
  · have he : epoch defaultClock = fun n : ℕ => (n : ℝ) := by
      funext n
      simp [epoch,defaultClock]
    rw [he]
    exact tendsto_natCast_atTop_atTop

/-- Replace exceptional input clocks by an explicit unit-gap clock. -/
def sanitize (ω : Space) : Space := if GoodClock ω then ω else defaultClock

theorem sanitize_good (ω : Space) : GoodClock (sanitize ω) := by
  unfold sanitize
  split_ifs with h
  · exact h
  · exact defaultClock_good

theorem sanitize_measurable : Measurable sanitize :=
  Measurable.ite measurableSet_goodClock measurable_id measurable_const

def goodVersion (ω : Space) : GoodSpace := ⟨sanitize ω,sanitize_good ω⟩

def residualVersion (s : ℝ) (ω : Space) : GoodSpace :=
  ⟨residual s (sanitize ω),residual_good (sanitize_good ω)⟩

theorem goodVersion_measurable : Measurable goodVersion := sanitize_measurable.subtype_mk

theorem residualVersion_measurable (s : ℝ) : Measurable (residualVersion s) :=
  ((residual_measurable s).comp sanitize_measurable).subtype_mk

/-- Restriction of a complete real-time count trace to rational times. -/
def rationalTrace (f : ℝ≥0 → ℕ) (q : RatTime) : ℕ :=
  f ⟨(q.1 : ℝ),Rat.cast_nonneg.mpr q.2⟩

theorem rationalTrace_measurable : Measurable rationalTrace :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The actual residual holding-time sequence has the original full clock
law, proved by complete future count-trace stationarity and injective
rational reconstruction. No renewal law is an input. -/
theorem map_residual {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    (clockMeasure c).map (residual s) = clockMeasure c := by
  have henc : Measurable (fun ω : GoodSpace => encode ω.1) :=
    encode_measurable.comp measurable_subtype_coe
  have hres : (fun ω => encode (residualVersion s ω).1) =ᵐ[clockMeasure c]
      (rationalTrace ∘ futurePath s) := by
    filter_upwards [ae_goodClock hc] with ω hω
    funext q
    change count (q.1 : ℝ) (residual s (sanitize ω)) =
      count (s + (q.1 : ℝ)) ω - count s ω
    rw [sanitize,ite_eq_left hω]
    exact count_residual hs (Rat.cast_nonneg.mpr q.2) hω
  have horig : (fun ω => encode (goodVersion ω).1) =ᵐ[clockMeasure c]
      (rationalTrace ∘ countPath) := by
    filter_upwards [ae_goodClock hc] with ω hω
    funext q
    change count (q.1 : ℝ) (sanitize ω) = count (q.1 : ℝ) ω
    rw [sanitize,ite_eq_left hω]
  have htrace := congrArg (fun μ : Measure (ℝ≥0 → ℕ) => μ.map rationalTrace)
    (futurePath_stationary hc hs)
  rw [Measure.map_map rationalTrace_measurable (futurePath_measurable s),
    Measure.map_map rationalTrace_measurable countPath_measurable] at htrace
  have hsub : (clockMeasure c).map (residualVersion s) =
      (clockMeasure c).map goodVersion := by
    apply encode_good_embedding.map_injective
    rw [Measure.map_map henc (residualVersion_measurable s),
      Measure.map_map henc goodVersion_measurable]
    calc
      _ = (clockMeasure c).map (rationalTrace ∘ futurePath s) := Measure.map_congr hres
      _ = (clockMeasure c).map (rationalTrace ∘ countPath) := htrace
      _ = _ := Measure.map_congr horig.symm
  have hraw := congrArg (fun μ : Measure GoodSpace => μ.map Subtype.val) hsub
  rw [Measure.map_map measurable_subtype_coe (residualVersion_measurable s),
    Measure.map_map measurable_subtype_coe goodVersion_measurable] at hraw
  have hresraw : (Subtype.val ∘ residualVersion s) =ᵐ[clockMeasure c] residual s := by
    filter_upwards [ae_goodClock hc] with ω hω
    change residual s (sanitize ω) = residual s ω
    rw [sanitize,ite_eq_left hω]
  have horigraw : (Subtype.val ∘ goodVersion) =ᵐ[clockMeasure c] id := by
    filter_upwards [ae_goodClock hc] with ω hω
    change sanitize ω = ω
    rw [sanitize,ite_eq_left hω]
  calc
    _ = (clockMeasure c).map (Subtype.val ∘ residualVersion s) := Measure.map_congr hresraw.symm
    _ = (clockMeasure c).map (Subtype.val ∘ goodVersion) := hraw
    _ = (clockMeasure c).map id := Measure.map_congr horigraw
    _ = clockMeasure c := Measure.map_id

/-- Simultaneously at all future observation times the residual clock
realizes exactly the original count increments. -/
theorem ae_count_residual {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂clockMeasure c, GoodClock (residual s ω) ∧
      ∀ t : ℝ≥0, count (t : ℝ) (residual s ω) = futureCount s t ω := by
  filter_upwards [ae_goodClock hc] with ω hω
  exact ⟨residual_good hω,fun t => count_residual hs t.2 hω⟩

instance : Nonempty GoodSpace := ⟨⟨defaultClock,defaultClock_good⟩⟩

/-- A measurable reconstruction of a good clock from its rational count
trace. Outside the encoded range a default value totalizes the inverse. -/
def decode (trace : RatTime → ℕ) : Space := (encode_good_embedding.invFun trace).1

theorem decode_measurable : Measurable decode :=
  measurable_subtype_coe.comp encode_good_embedding.measurable_invFun

theorem decode_encode {ω : Space} (hω : GoodClock ω) : decode (encode ω) = ω := by
  exact congrArg Subtype.val (encode_good_embedding.leftInverse_invFun (⟨ω,hω⟩ : GoodSpace))

/-- The actual residual sequence is a measurable function of the complete
future count trace, with no hidden extra randomness. -/
theorem residual_from_future {s : ℝ} (hs : 0 ≤ s) {ω : Space} (hω : GoodClock ω) :
    decode (rationalTrace (futurePath s ω)) = residual s ω := by
  have he : rationalTrace (futurePath s ω) = encode (residual s ω) := by
    funext q
    exact (count_residual hs (Rat.cast_nonneg.mpr q.2) hω).symm
  rw [he,decode_encode (residual_good hω)]

/-- Deterministic-time renewal independence from the accumulated count.
Independence from the full past history is a stronger separate statement. -/
theorem initial_indep_residual {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    IndepFun (count s) (residual s) (clockMeasure c) := by
  have hi := (initial_indep_futurePath hc hs).comp measurable_id
    (decode_measurable.comp rationalTrace_measurable)
  apply hi.congr Filter.EventuallyEq.rfl
  filter_upwards [ae_goodClock hc] with ω hω
  exact residual_from_future hs hω

end KM.Graphical.ClockRenewal
