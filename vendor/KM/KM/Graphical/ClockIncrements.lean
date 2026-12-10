module

public import DetStructures.Path.PoissonClock.FDD
public import KM.Graphical.Arrows

/-! Stationary independent increments for the actual exponential product
clock, derived from its checked finite-dimensional count masses. This is a
clock prerequisite, not a graphical Markov or birth--death law assumption. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace KM.Graphical.ClockIncrements
open DetStructures.Path.Clock

/-- Poisson mass with real rate and interval length. -/
def mass (c t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c*t) * (c*t)^n / n.factorial)

private theorem cumulative_nonneg {m : ℕ} {δ : Fin m → ℝ} (hδ : ∀ i, 0 ≤ δ i) (i : Fin m) :
    0 ≤ cumulative δ i := by
  unfold cumulative
  exact Finset.sum_nonneg fun j _ => by split_ifs; exact hδ j; rfl

private theorem self_le_cumulative {m : ℕ} {δ : Fin m → ℝ} (hδ : ∀ i, 0 ≤ δ i) (i : Fin m) :
    δ i ≤ cumulative δ i := by
  unfold cumulative
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin m => if j ≤ i then δ j else 0)
    (fun j _ => by split_ifs; exact hδ j; rfl) (Finset.mem_univ i)
  simpa only [le_refl,ite_true] using h

                                                                         
                                                                
private theorem cumulative_succ {α : Type*} [AddCommMonoid α] {m : ℕ}
    (v : Fin (m+1) → α) (i : Fin m) :
    cumulative v i.succ = cumulative v i.castSucc + v i.succ := by
  unfold cumulative
  calc
    _ = ∑ j : Fin (m+1), ((if j ≤ i.castSucc then v j else 0) +
          (if j = i.succ then v j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp_all [Fin.le_iff_val_le_val,Fin.ext_iff] <;> omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp

@[simp] private theorem cumulative_zero {α : Type*} [AddCommMonoid α] {m : ℕ}
    (v : Fin (m+1) → α) : cumulative v 0 = v 0 := by
  conv_lhs => rw [← Fin.cons_self_tail v]
  exact cumulative_cons_zero _ _

/-- Count of actual epochs in an interval ending at a cumulative time.
The left endpoint is excluded and the right endpoint included. -/
def increment {m : ℕ} (s : ℝ) (δ : Fin m → ℝ) (i : Fin m) (ω : Space) : ℕ :=
  count (s + cumulative δ i) ω - count (s + cumulative δ i - δ i) ω

theorem increment_measurable {m : ℕ} (s : ℝ) (δ : Fin m → ℝ) (i : Fin m) :
    Measurable (increment s δ i) :=
  (measurable_count _).sub (measurable_count _)

/-- All increment observations telescope to the corresponding cumulative
count observations on every good actual clock. -/
theorem increments_eq_iff {m : ℕ} {s : ℝ} (hs : 0 ≤ s) {δ : Fin m → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (d : Fin m → ℕ) {ω : Space} (hω : GoodClock ω) :
    (∀ i, increment s δ i ω = d i) ↔
      ∀ i, count (s + cumulative δ i) ω = count s ω + cumulative d i := by
  cases m with
  | zero => simp
  | succ m =>
    constructor
    · intro h i
      induction i using Fin.induction with
      | zero =>
        have hi := h 0
        have hm := count_mono hω hs (show s ≤ s + δ 0 by linarith [hδ 0])
        simp only [increment,cumulative_zero,add_sub_cancel_right] at hi ⊢
        omega
      | succ i ih =>
        have hi := h i.succ
        have hp : s + cumulative δ i.succ - δ i.succ = s + cumulative δ i.castSucc := by
          rw [cumulative_succ]
          ring
        have hm := count_mono hω (add_nonneg hs (cumulative_nonneg hδ i.castSucc))
          (show s + cumulative δ i.castSucc ≤ s + cumulative δ i.succ by
            rw [cumulative_succ]; linarith [hδ i.succ])
        simp only [increment,hp] at hi
        rw [cumulative_succ d i]
        omega
    · intro h i
      cases i using Fin.cases with
      | zero =>
        have hi := h 0
        simp only [increment,cumulative_zero,add_sub_cancel_right] at hi ⊢
        omega
      | succ i =>
        have hp : s + cumulative δ i.succ - δ i.succ = s + cumulative δ i.castSucc := by
          rw [cumulative_succ]
          ring
        simp only [increment,hp,h i.succ,h i.castSucc,cumulative_succ d i]
        omega

/-- Poisson masses sum to one because they are the actual count fibers. -/
theorem mass_tsum {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (∑' n : ℕ, mass c t n) = 1 := by
  let := clockMeasure_probability hc
  have hm : ∀ n, MeasurableSet {ω : Space | count t ω = n} := fun n =>
    (measurable_count t) (measurableSet_singleton n)
  have hd : Pairwise (fun n m : ℕ => Disjoint {ω : Space | count t ω = n}
      {ω : Space | count t ω = m}) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro ω hn hm
    exact hnm (hn.symm.trans hm)
  have hu : (⋃ n : ℕ, {ω : Space | count t ω = n}) = univ := by
    ext ω
    simp
  calc
    _ = ∑' n : ℕ, clockMeasure c {ω | count t ω = n} := by
      apply tsum_congr
      intro n
      exact (measure_count hc n ht).symm
    _ = clockMeasure c univ := by rw [← measure_iUnion hd hm,hu]
    _ = 1 := measure_univ

/-- Full stationary independent-increment mass law after any deterministic
nonnegative time. Every count is the actual renewal count on the
exponential product clock; no increment law is assumed. -/
theorem measure_joint_increment {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) (d : Fin m → ℕ) :
    clockMeasure c {ω | ∀ i, increment s δ i ω = d i} = ∏ i, mass c (δ i) (d i) := by
  let B : ℕ → Set Space := fun n => {ω | ∀ i : Fin (m+1),
    count (cumulative (Fin.cons s δ) i) ω = cumulative (Fin.cons n d) i}
  have hm : ∀ n, MeasurableSet (B n) := by
    intro n
    simp only [B,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_count _) measurable_const
  have hd : Pairwise (fun n k : ℕ => Disjoint (B n) (B k)) := by
    intro n k hnk
    apply Set.disjoint_left.mpr
    intro ω hn hk
    have hn0 := hn 0
    have hk0 := hk 0
    simp only [cumulative_cons_zero] at hn0 hk0
    exact hnk (hn0.symm.trans hk0)
  have he : {ω : Space | ∀ i, increment s δ i ω = d i} =ᵐ[clockMeasure c] ⋃ n : ℕ, B n := by
    filter_upwards [ae_goodClock hc] with ω hω
    simp only [mem_ofPred_eq,mem_iUnion,B,Fin.forall_fin_succ,
      cumulative_cons_zero,cumulative_cons_succ]
    rw [increments_eq_iff hs hδ d hω]
    apply propext
    constructor
    · intro h
      exact ⟨count s ω,rfl,h⟩
    · rintro ⟨n,hn,h⟩
      simpa only [hn] using h
  have hmass (n : ℕ) : clockMeasure c (B n) = mass c s n * ∏ i, mass c (δ i) (d i) := by
    have hfull := measure_joint_count hc (Fin.cons s δ)
      (by simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hs hδ)
      (Fin.cons n d)
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mass] using hfull
  rw [measure_congr he,measure_iUnion hd hm]
  simp_rw [hmass]
  rw [ENNReal.tsum_mul_right,mass_tsum hc hs,one_mul]

/-- The full vector of actual increments has the product of the
corresponding zero-origin count laws. This identifies every measurable
increment-vector event, not only singleton masses. -/
theorem map_increment_eq_pi {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    (clockMeasure c).map (fun ω i => increment s δ i ω) =
      Measure.pi (fun i => (clockMeasure c).map (count (δ i))) := by
  let := clockMeasure_probability hc
  apply Measure.ext_of_singleton
  intro d
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => increment_measurable s δ i)
    (measurableSet_singleton d)]
  have hpre : (fun ω i => increment s δ i ω) ⁻¹' {d} =
      {ω : Space | ∀ i, increment s δ i ω = d i} := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,funext_iff]
  rw [hpre,measure_joint_increment hc hs δ hδ]
  have hsing : ({d} : Set (Fin m → ℕ)) = univ.pi (fun i => {d i}) := by
    ext f
    simp only [mem_singleton_iff,Set.mem_pi,mem_univ,true_implies,funext_iff]
  rw [hsing,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Measure.map_apply (measurable_count (δ i)) (measurableSet_singleton (d i))]
  exact (measure_count hc (d i) (hδ i)).symm

/-- Every single increment has the count law of its interval length. -/
theorem map_increment {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) (i : Fin m) :
    (clockMeasure c).map (increment s δ i) = (clockMeasure c).map (count (δ i)) := by
  let := clockMeasure_probability hc
  have he := congrArg (fun μ : Measure (Fin m → ℕ) => μ.map (Function.eval i))
    (map_increment_eq_pi hc hs δ hδ)
  rw [Measure.map_map (measurable_pi_apply i)
    (measurable_pi_iff.mpr fun j => increment_measurable s δ j),Measure.pi_map_eval] at he
  simpa only [Function.comp_def,Function.eval,measure_univ,Finset.prod_const_one,one_smul] using he

/-- Actual counts in successive disjoint intervals are independent,
including after an arbitrary deterministic nonnegative initial time. -/
theorem independent_increments {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    iIndepFun (increment s δ) (clockMeasure c) := by
  let := clockMeasure_probability hc
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (increment_measurable s δ i).aemeasurable)).mpr
  rw [map_increment_eq_pi hc hs δ hδ]
  congr 1
  funext i
  exact (map_increment hc hs δ hδ i).symm

/-- Stationary law of the actual count increment on `(s,t]`. -/
theorem measure_count_sub {c s t : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    clockMeasure c {ω | count t ω - count s ω = n} = mass c (t-s) n := by
  let δ : Fin 1 → ℝ := fun _ => t-s
  let d : Fin 1 → ℕ := fun _ => n
  have he := measure_joint_increment hc hs δ (fun _ => sub_nonneg.mpr hst) d
  have hinc : increment s δ 0 = fun ω => count t ω - count s ω := by
    funext ω
    simp only [increment,cumulative_zero,δ]
    congr 1 <;> congr 1 <;> ring
  simpa only [Fin.forall_fin_one,Fin.prod_univ_one,hinc,δ,d] using he

/-- The vector increment distribution is independent of its deterministic
starting time, as an equality of actual probability measures. -/
theorem increment_stationary {c s u : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hu : 0 ≤ u)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    (clockMeasure c).map (fun ω i => increment s δ i ω) =
      (clockMeasure c).map (fun ω i => increment u δ i ω) := by
  rw [map_increment_eq_pi hc hs δ hδ,map_increment_eq_pi hc hu δ hδ]

/-- Pulling a measurable clock observation back to one actual graphical
channel uses its already-proved marginal clock law. -/
theorem map_channel {α : Type*} [MeasurableSpace α] (R : Rates) (k : Index)
    (F : Space → α) (hF : Measurable F) :
    (law R).map (fun ω => F (ω k)) =
      (clockMeasure (samplingRate (channelRate R k.1 k.2.1))).map F := by
  change (law R).map (F ∘ fun ω => ω k) = _
  rw [← Measure.map_map hF (measurable_pi_apply k),map_clock]
  rfl

/-- All sampled site-channel counts in successive disjoint positive-time
intervals are jointly independent in both space and time. This is proved
for the actual product clock field; no graphical Markov law is assumed. -/
theorem independent_field_increments (R : Rates) {s : ℝ} (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    iIndepFun (fun p : Index × Fin m => fun ω : Sample => increment s δ p.2 (ω p.1)) (law R) := by
  apply iIndepFun_uncurry' (fun k i =>
    (increment_measurable s δ i).comp (measurable_pi_apply k))
  · exact (independent_clocks R).comp
      (fun _ w i => increment s δ i w)
      (fun _ => measurable_pi_iff.mpr fun i => increment_measurable s δ i)
  · intro k
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((increment_measurable s δ i).comp (measurable_pi_apply k)).aemeasurable)).mpr
    simp only [Function.comp_def]
    rw [map_channel R k _ (measurable_pi_iff.mpr fun i => increment_measurable s δ i),
      map_increment_eq_pi (samplingRate_pos _) hs δ hδ]
    congr 1
    funext i
    rw [map_channel R k _ (increment_measurable s δ i)]
    exact (map_increment (samplingRate_pos _) hs δ hδ i).symm

/-- The count already accumulated at `s` is independent of every later
increment in a prescribed finite interval partition. -/
theorem initial_and_future_independent {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    iIndepFun (Fin.cons (count s) (increment s δ) : Fin (m+1) → Space → ℕ) (clockMeasure c) := by
  have h := independent_increments hc (show (0 : ℝ) ≤ 0 by rfl) (Fin.cons s δ)
    (by simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hs hδ)
  apply h.congr
  intro i
  filter_upwards [ae_goodClock hc] with ω hω
  cases i using Fin.cases with
  | zero => simp only [increment,cumulative_cons_zero,Fin.cons_zero,zero_add,
      sub_self,count_zero hω,Nat.sub_zero]
  | succ i => simp only [increment,cumulative_cons_succ,Fin.cons_succ,zero_add]

end KM.Graphical.ClockIncrements
