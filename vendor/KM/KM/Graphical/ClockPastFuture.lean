module

public import KM.Graphical.ClockRenewal

/-! Independence of the entire past count trace and the entire future
renewal trace, derived from actual finite increment laws. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.ClockPastFuture
open DetStructures.Path.Clock ClockIncrements ClockShift ClockRenewal

private theorem cumulative_append_left {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (p : Fin m → α) (f : Fin n → α) (i : Fin m) :
    cumulative (Fin.append p f) (i.castAdd n) = cumulative p i := by
  unfold cumulative
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.le_iff_val_le_val,Fin.val_castAdd,Fin.val_natAdd]
  have hz : ∀ j : Fin n, ¬ m+j.val ≤ i.val := by intro j; omega
  simp only [hz,ite_false,Finset.sum_const_zero,add_zero]

private theorem cumulative_append_right {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (p : Fin m → α) (f : Fin n → α) (i : Fin n) :
    cumulative (Fin.append p f) (i.natAdd m) = (∑ j, p j) + cumulative f i := by
  unfold cumulative
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.le_iff_val_le_val,Fin.val_castAdd,Fin.val_natAdd,
    Nat.add_le_add_iff_left]
  have hall : ∀ j : Fin m, j.val ≤ m+i.val := by intro j; omega
  simp only [hall,ite_true]

private theorem block_independent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {X : Fin (m+n) → Ω → ℕ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) :
    IndepFun (fun (ω : Ω) (i : Fin m) => X (i.castAdd n) ω)
      (fun (ω : Ω) (j : Fin n) => X (j.natAdd m) ω) μ := by
  let S : Set (Fin (m+n)) := range (Fin.castAdd n : Fin m → Fin (m+n))
  let T : Set (Fin (m+n)) := range (Fin.natAdd m : Fin n → Fin (m+n))
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,hj⟩
    have he := congrArg Fin.val hj
    simp only [Fin.val_natAdd,Fin.val_castAdd] at he
    omega
  let L : (S → ℕ) → (Fin m → ℕ) := fun d i => d ⟨i.castAdd n,⟨i,rfl⟩⟩
  let U : (T → ℕ) → (Fin n → ℕ) := fun d j => d ⟨j.natAdd m,⟨j,rfl⟩⟩
  have hL : Measurable L := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hU : Measurable U := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact (hi.indepFun_set S T hd hm).comp hL hU

/-- Consecutive blocks of actual increments are independent as vectors. -/
theorem increment_blocks_independent {c : ℝ} (hc : 0 < c) {m n : ℕ}
    (p : Fin m → ℝ) (f : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) :
    IndepFun (fun ω i => increment 0 p i ω)
      (fun ω j => increment (∑ i, p i) f j ω) (clockMeasure c) := by
  let δ := Fin.append p f
  have hδ : ∀ i, 0 ≤ δ i := by
    apply Fin.addCases
    · intro i
      simpa only [δ,Fin.append_left] using hp i
    · intro i
      simpa only [δ,Fin.append_right] using hf i
  have hi := block_independent (fun i => increment_measurable 0 δ i)
    (independent_increments hc (show (0 : ℝ) ≤ 0 by rfl) δ hδ)
  simpa only [increment,δ,cumulative_append_left,cumulative_append_right,
    Fin.append_left,Fin.append_right,zero_add] using hi

private theorem monotone_snoc {m : ℕ} {t : Fin m → ℝ≥0} (ht : Monotone t)
    {s : ℝ≥0} (hts : ∀ i, t i ≤ s) : Monotone (Fin.snoc t s) := by
  intro i j hij
  cases j using Fin.lastCases with
  | last =>
    cases i using Fin.lastCases with
    | last => exact le_rfl
    | cast i => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using hts i
  | cast j =>
    cases i using Fin.lastCases with
    | last => have h := hij; change m ≤ j.val at h; omega
    | cast i => simpa only [Fin.snoc_castSucc] using ht (show i ≤ j by exact hij)

private theorem sum_intervalLength_snoc {m : ℕ} (t : Fin m → ℝ≥0) (s : ℝ≥0) :
    (∑ i, intervalLength (Fin.snoc t s) i) = (s : ℝ) := by
  have h := cumulative_intervalLength (Fin.snoc t s) (Fin.last m)
  simpa only [cumulative,Fin.le_last,ite_true,Fin.snoc_last] using h

/-- A whole finite past vector and a whole finite future vector are
independent. The past times may include the renewal time s. -/
theorem finite_past_future_independent {c : ℝ} (hc : 0 < c) (s : ℝ≥0)
    {m n : ℕ} (p : Fin m → ℝ≥0) (hp : Monotone p) (hps : ∀ i, p i ≤ s)
    (f : Fin n → ℝ≥0) (hf : Monotone f) :
    IndepFun (fun ω i => count (p i : ℝ) ω)
      (fun ω j => futureCount s (f j) ω) (clockMeasure c) := by
  let δp := intervalLength (Fin.snoc p s)
  let δf := intervalLength f
  have hδp : ∀ i, 0 ≤ δp i := intervalLength_nonneg _ (monotone_snoc hp hps)
  have hδf : ∀ i, 0 ≤ δf i := intervalLength_nonneg f hf
  have hi := increment_blocks_independent hc δp δf hδp hδf
  rw [sum_intervalLength_snoc] at hi
  let L : (Fin (m+1) → ℕ) → (Fin m → ℕ) := fun d i => cumulative d i.castSucc
  let U : (Fin n → ℕ) → (Fin n → ℕ) := fun d i => cumulative d i
  have hL : Measurable L := by unfold L cumulative; fun_prop
  have hU : Measurable U := by unfold U cumulative; fun_prop
  apply (hi.comp hL hU).congr
  · filter_upwards [future_count_cumulative hc (show (0 : ℝ) ≤ 0 by rfl) δp hδp,
      ae_goodClock hc] with ω he hω
    funext i
    have he' := congrFun he i.castSucc
    simpa only [Function.comp_def,L,zero_add,count_zero hω,Nat.sub_zero,
      δp,cumulative_intervalLength,Fin.snoc_castSucc] using he'.symm
  · filter_upwards [future_count_cumulative hc s.2 δf hδf] with ω he
    funext i
    dsimp only [Function.comp_def,U,futureCount]
    rw [← cumulative_intervalLength f i]
    exact congrFun he.symm i

/-- All nonnegative observation times at or before the renewal time. -/
abbrev PastTime (s : ℝ≥0) := {t : ℝ≥0 // t ≤ s}

/-- The complete past count trace, including time s itself. -/
def pastPath (s : ℝ≥0) (ω : Space) (t : PastTime s) : ℕ := count (t.1 : ℝ) ω

theorem pastPath_measurable (s : ℝ≥0) : Measurable (pastPath s) :=
  Measurable.of_eval fun t => measurable_count (t.1 : ℝ)

/-- Arbitrarily indexed finite past and future count vectors are
independent under the actual exponential product measure. -/
theorem finite_set_past_future_independent {c : ℝ} (hc : 0 < c) (s : ℝ≥0)
    (P : Finset (PastTime s)) (F : Finset ℝ≥0) :
    IndepFun (fun (ω : Space) (t : P) => pastPath s ω t)
      (fun (ω : Space) (t : F) => futureCount s t ω) (clockMeasure c) := by
  let ep := P.orderIsoOfFin rfl
  let ef := F.orderIsoOfFin rfl
  let p : Fin P.card → ℝ≥0 := fun i => (ep i).1.1
  let f : Fin F.card → ℝ≥0 := fun i => (ef i).1
  have hp : Monotone p := fun i j hij => ep.monotone hij
  have hf : Monotone f := fun i j hij => ef.monotone hij
  have hps : ∀ i, p i ≤ s := fun i => (ep i).1.2
  let L : (Fin P.card → ℕ) → (P → ℕ) := fun d t => d (ep.symm t)
  let U : (Fin F.card → ℕ) → (F → ℕ) := fun d t => d (ef.symm t)
  have hL : Measurable L := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hU : Measurable U := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  simpa only [Function.comp_def,L,U,p,f,OrderIso.apply_symm_apply,pastPath]
    using (finite_past_future_independent hc s p hp hps f hf).comp hL hU

/-- The entire count history through s is independent of the entire
future increment trace, with all nonnegative real observation times. -/
theorem past_indep_futurePath {c : ℝ} (hc : 0 < c) (s : ℝ≥0) :
    IndepFun (pastPath s) (futurePath s) (clockMeasure c) := by
  let := clockMeasure_probability hc
  exact IndepFun.process_indepFun_process (fun t => measurable_count (t.1 : ℝ))
    (futureCount_measurable s) (finite_set_past_future_independent hc s)

/-- The actual residual holding-time sequence is independent of the
whole count history through s. This strengthens independence merely from
count(s), and uses measurable reconstruction of the actual residual clock. -/
theorem past_indep_residual {c : ℝ} (hc : 0 < c) (s : ℝ≥0) :
    IndepFun (pastPath s) (residual s) (clockMeasure c) := by
  have hi := (past_indep_futurePath hc s).comp measurable_id
    (decode_measurable.comp rationalTrace_measurable)
  apply hi.congr Filter.EventuallyEq.rfl
  filter_upwards [ae_goodClock hc] with ω hω
  exact residual_from_future s.2 hω

private theorem bool_independent {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Bool → Ω → B}
    (_hm : ∀ b, Measurable (X b)) (hi : IndepFun (X true) (X false) μ) : iIndepFun X μ := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro K sets hsets
  by_cases ht : true ∈ K <;> by_cases hf : false ∈ K
  · have hk : K = Finset.univ := by ext b; cases b <;> simp [ht,hf]
    subst K
    have he : (⋂ i : Bool, X i ⁻¹' sets i) = X true ⁻¹' sets true ∩ X false ⁻¹' sets false := by
      ext ω
      simp [and_comm]
    simpa only [Finset.mem_univ,iInter_true,Fintype.prod_bool,he] using
      hi.measure_inter_preimage_eq_mul (sets true) (sets false)
        (hsets true (Finset.mem_univ _)) (hsets false (Finset.mem_univ _))
  · have hk : K = {true} := by ext b; cases b <;> simp [ht,hf]
    simp [hk]
  · have hk : K = {false} := by ext b; cases b <;> simp [ht,hf]
    simp [hk]
  · have hk : K = ∅ := by ext b; cases b <;> simp [ht,hf]
    simp [hk]

/-- The complete sampled past clock-count field. -/
def pastField (s : ℝ≥0) (ω : Sample) (k : Index) : PastTime s → ℕ := pastPath s (ω k)

/-- The complete field of actual residual holding-time sequences. -/
def residualField (s : ℝ≥0) (ω : Sample) (k : Index) : Space := residual s (ω k)

theorem pastField_measurable (s : ℝ≥0) : Measurable (pastField s) :=
  Measurable.of_eval fun k => (pastPath_measurable s).comp (measurable_pi_apply k)

theorem residualField_measurable (s : ℝ≥0) : Measurable (residualField s) :=
  Measurable.of_eval fun k => (residual_measurable s).comp (measurable_pi_apply k)

/-- All sampled channels' full past count traces are jointly independent
of all channels' actual residual clocks. -/
theorem pastField_indep_residualField (R : Rates) (s : ℝ≥0) :
    IndepFun (pastField s) (residualField s) (law R) := by
  let B := (PastTime s → ℕ) × Space
  let X : Index → Bool → Sample → B := fun k b ω =>
    if b then (pastPath s (ω k),defaultClock) else ((fun _ => 0),residual s (ω k))
  have hm : ∀ k b, Measurable (X k b) := by
    intro k b
    cases b
    · exact measurable_const.prodMk ((residual_measurable s).comp (measurable_pi_apply k))
    · exact ((pastPath_measurable s).comp (measurable_pi_apply k)).prodMk measurable_const
  have hpair (k : Index) : IndepFun (fun ω : Sample => pastPath s (ω k))
      (fun ω : Sample => residual s (ω k)) (law R) := by
    let := clockMeasure_probability (samplingRate_pos (channelRate R k.1 k.2.1))
    apply (indepFun_iff_map_prod_eq_prod_map_map
      ((pastPath_measurable s).comp (measurable_pi_apply k)).aemeasurable
      ((residual_measurable s).comp (measurable_pi_apply k)).aemeasurable).mpr
    simp only [Function.comp_def]
    rw [map_channel R k _ ((pastPath_measurable s).prodMk (residual_measurable s)),
      map_channel R k _ (pastPath_measurable s),map_channel R k _ (residual_measurable s)]
    exact (past_indep_residual (samplingRate_pos _) s).map_prod_eq_prod_map_map
      (pastPath_measurable s).aemeasurable (residual_measurable s).aemeasurable
  have hi : iIndepFun (fun p : Index × Bool => X p.1 p.2) (law R) := by
    apply iIndepFun_uncurry' hm
    · exact (independent_clocks R).comp
        (fun _ w (b : Bool) => if b then (pastPath s w,defaultClock) else ((fun _ => 0),residual s w))
        (fun _ => measurable_pi_iff.mpr fun (b : Bool) => by
          cases b
          · exact measurable_const.prodMk (residual_measurable s)
          · exact (pastPath_measurable s).prodMk measurable_const)
    · intro k
      apply bool_independent (hm k)
      exact (hpair k).comp
        ((measurable_id.prodMk measurable_const) : Measurable (fun p : PastTime s → ℕ => (p,defaultClock)))
        ((measurable_const.prodMk measurable_id) : Measurable (fun w : Space => ((fun _ : PastTime s => 0),w)))
  let A : Set (Index × Bool) := {p | p.2 = true}
  let C : Set (Index × Bool) := {p | p.2 = false}
  have hd : Disjoint A C := by apply Set.disjoint_left.mpr; intro p hp hq; exact Bool.noConfusion (hp.symm.trans hq)
  let L : (A → B) → (Index → PastTime s → ℕ) := fun d k => (d ⟨(k,true),rfl⟩).1
  let U : (C → B) → (Index → Space) := fun d k => (d ⟨(k,false),rfl⟩).2
  have hL : Measurable L := measurable_pi_iff.mpr fun k => measurable_fst.comp (measurable_pi_apply _)
  have hU : Measurable U := measurable_pi_iff.mpr fun k => measurable_snd.comp (measurable_pi_apply _)
  exact (hi.indepFun_set A C hd (fun p => hm p.1 p.2)).comp hL hU

end KM.Graphical.ClockPastFuture
