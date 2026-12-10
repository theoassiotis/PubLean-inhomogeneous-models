module

public import KM.Graphical.Arrows
public import KM.BoundedPaths

/-! Empty site channels on bounded time intervals. Uniformly bounded rates
provide barriers arbitrarily far in each spatial direction on one common
probability-one event. The proof uses the actual first exponential gaps. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace KM.Graphical

/-- Both time halves have their first epoch outside `[-M,M]`. -/
def GapBarrier (_R : Rates) (ω : Sample) (x : ℤ) (dir : Direction) (M : ℝ) : Prop :=
  ∀ b : Bool, M < ω (x, dir, b) 0

theorem measurableSet_gapBarrier (R : Rates) (x : ℤ) (dir : Direction) (M : ℝ) :
    MeasurableSet {ω | GapBarrier R ω x dir M} := by
  unfold GapBarrier
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun b =>
    measurableSet_lt measurable_const ((measurable_pi_apply 0).comp (measurable_pi_apply _))

theorem gapBarrier_no_arrow {R : Rates} {ω : Sample} {x : ℤ} {dir : Direction}
    {M t : ℝ} (h : GapBarrier R ω x dir M) (ht : |t| ≤ M) :
    ¬ ArrowAt R ω x dir t := by
  rintro ⟨b, n, hn⟩
  by_cases hg : 0 < channelRate R x dir ∧
      DetStructures.Path.Clock.GoodClock (ω (x, dir, b))
  · have he := (DetStructures.Path.Clock.strictMono_epoch hg.2.1).monotone
      (show 1 ≤ n + 1 by omega)
    rw [show DetStructures.Path.Clock.epoch (ω (x, dir, b)) 1 =
      ω (x, dir, b) 0 by simp] at he
    have hb := h b
    have hab := abs_le.mp ht
    rw [arrowTime, ite_eq_left hg] at hn
    have hn := Option.some.inj hn
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn <;> linarith
  · simp [arrowTime, hg] at hn

/-- Group disjoint pairs of independent events into independent events. -/
theorem iIndepSet_forall_bool {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ℕ × Bool → Set Ω} (hm : ∀ k, MeasurableSet (A k))
    (hi : iIndepSet A μ) : iIndepSet (fun n => ⋂ b : Bool, A (n,b)) μ := by
  apply (iIndepSet_iff_meas_biInter (fun n => MeasurableSet.iInter fun b => hm (n,b))).2
  intro K
  have hprod := hi.meas_biInter (K ×ˢ (Finset.univ : Finset Bool))
  have he : (⋂ k ∈ K ×ˢ (Finset.univ : Finset Bool), A k) =
      ⋂ n ∈ K, ⋂ b : Bool, A (n,b) := by
    ext ω
    simp only [mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
    aesop
  rw [he, Finset.prod_product] at hprod
  rw [hprod]
  apply Finset.prod_congr rfl
  intro n hn
  have hs := hi.meas_biInter ({n} ×ˢ (Finset.univ : Finset Bool))
  have hb : (⋂ b : Bool, A (n,b)) = A (n,true) ∩ A (n,false) := by
    ext ω
    simp [and_comm]
  simpa [Finset.prod_product, hb] using hs.symm

/-- The exact probability of a long first gap on either time half. -/
theorem measure_firstGap_gt (R : Rates) (x : ℤ) (dir : Direction) (b : Bool)
    {M : ℝ} (hM : 0 ≤ M) :
    law R {ω | M < ω (x,dir,b) 0} =
      ENNReal.ofReal (Real.exp (-(samplingRate (channelRate R x dir) * M))) := by
  have hm := Measure.map_apply (μ := law R)
    (measurable_pi_apply (x,dir,b)) (s := {w : ClockSpace | M < w 0})
    (measurableSet_lt measurable_const (measurable_pi_apply 0))
  rw [map_clock] at hm
  simp only [preimage_ofPred_eq] at hm
  rw [← hm]
  exact DetStructures.Path.Clock.measure_gap_gt (samplingRate_pos _) 0 hM

theorem independent_gapBarriers (R : Rates) {f : ℕ → ℤ}
    (hf : Function.Injective f) (dir : Direction) (M : ℝ) :
    iIndepSet (fun n => {ω | GapBarrier R ω (f n) dir M}) (law R) := by
  let A : ℕ × Bool → Set Sample := fun k => {ω | M < ω (f k.1,dir,k.2) 0}
  have hm : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_lt measurable_const ((measurable_pi_apply 0).comp (measurable_pi_apply _))
  have hix : Function.Injective (fun k : ℕ × Bool => (f k.1, dir, k.2)) := by
    intro k l h
    have hn := hf (congrArg Prod.fst h)
    have hb := congrArg (fun k : Index => k.2.2) h
    exact Prod.ext hn hb
  have hi : iIndepSet A (law R) := by
    apply (iIndepSet_iff_meas_biInter hm).2
    intro K
    exact ((independent_clocks R).precomp hix).measure_inter_preimage_eq_mul K
      (sets := fun _ => {w : ClockSpace | M < w 0})
      (fun _ _ => measurableSet_lt measurable_const (measurable_pi_apply 0))
  simpa only [A, GapBarrier, ← Set.ofPred_forall] using iIndepSet_forall_bool hm hi

theorem measure_gapBarrier (R : Rates) (x : ℤ) (dir : Direction)
    {M : ℝ} (hM : 0 ≤ M) :
    law R {ω | GapBarrier R ω x dir M} =
      ENNReal.ofReal (Real.exp (-(samplingRate (channelRate R x dir) * M))) ^ 2 := by
  have hne : (x,dir,true) ≠ (x,dir,false) := by simp
  have hi := ((independent_clocks R).indepFun hne).measure_inter_preimage_eq_mul
    {w : ClockSpace | M < w 0} {w : ClockSpace | M < w 0}
    (measurableSet_lt measurable_const (measurable_pi_apply 0))
    (measurableSet_lt measurable_const (measurable_pi_apply 0))
  have he : {ω | GapBarrier R ω x dir M} =
      {ω : Sample | M < ω (x,dir,true) 0} ∩ {ω : Sample | M < ω (x,dir,false) 0} := by
    ext ω
    simp [GapBarrier, and_comm]
  simp only [preimage_ofPred_eq] at hi
  rw [he, hi, measure_firstGap_gt R x dir true hM,
    measure_firstGap_gt R x dir false hM, pow_two]

/-- Every injective spatial sequence contains infinitely many barriers if
its sampling rates have one uniform numerical upper bound. -/
theorem ae_frequently_gapBarrier (R : Rates) {f : ℕ → ℤ}
    (hf : Function.Injective f) (dir : Direction) {C M : ℝ}
    (hC : ∀ n, samplingRate (channelRate R (f n) dir) ≤ C) (hM : 0 ≤ M) :
    ∀ᵐ ω ∂law R, ∃ᶠ n in atTop, GapBarrier R ω (f n) dir M := by
  let A : ℕ → Set Sample := fun n => {ω | GapBarrier R ω (f n) dir M}
  have hm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_gapBarrier R (f n) dir M
  have hsum : (∑' n, law R (A n)) = ∞ := by
    apply top_unique
    calc
      ∞ = ∑' _ : ℕ, ENNReal.ofReal (Real.exp (-(C * M))) ^ 2 := by
        symm
        exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
      _ ≤ ∑' n, law R (A n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        rw [show law R (A n) = _ from measure_gapBarrier R (f n) dir hM]
        exact pow_le_pow_left₀ (by positivity)
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
            (mul_le_mul_of_nonneg_right (hC n) hM)))) 2
  have hlim : ∀ᵐ ω ∂law R, ω ∈ limsup A atTop := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).2
    exact measure_limsup_eq_one hm (independent_gapBarriers R hf dir M) hsum
  filter_upwards [hlim] with ω hω
  exact mem_limsup_iff_frequently_mem.mp hω

/-- Leftward and rightward crossing barriers enclosing every finite set of
initial sites, valid throughout every bounded time interval. -/
def HasBarriers (R : Rates) (ω : Sample) : Prop :=
  ∀ M : ℝ, ∀ a b : ℤ, ∃ l r : ℤ, l < a ∧ b < r ∧
    (∀ t, |t| ≤ M → ¬ ArrowAt R ω l .left t) ∧
    (∀ t, |t| ≤ M → ¬ ArrowAt R ω r .right t)

/-- One probability-one event supplies barriers for all real time windows
and all initial sites. Only a numerical bound on channel rates is assumed. -/
theorem ae_hasBarriers (R : Rates) {C : ℝ}
    (hC : ∀ x dir, samplingRate (channelRate R x dir) ≤ C) :
    ∀ᵐ ω ∂law R, HasBarriers R ω := by
  have hright : ∀ᵐ ω ∂law R, ∀ m : ℕ,
      ∃ᶠ (n : ℕ) in atTop, GapBarrier R ω (n : ℤ) .right (m : ℝ) := by
    apply ae_all_iff.mpr
    intro m
    exact ae_frequently_gapBarrier R Nat.cast_injective .right
      (fun n => hC n .right) (Nat.cast_nonneg m)
  have hleft : ∀ᵐ ω ∂law R, ∀ m : ℕ,
      ∃ᶠ (n : ℕ) in atTop, GapBarrier R ω (-(n : ℤ)) .left (m : ℝ) := by
    apply ae_all_iff.mpr
    intro m
    exact ae_frequently_gapBarrier R (neg_injective.comp Nat.cast_injective) .left
      (fun n => hC (-(n : ℤ)) .left) (Nat.cast_nonneg m)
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

theorem samplingRate_le_max {r C : ℝ} (hr : r ≤ C) :
    samplingRate r ≤ max C 1 := by
  unfold samplingRate
  split_ifs
  · exact hr.trans (le_max_left _ _)
  · exact le_max_right _ _

/-- The bounded half-line environment supplies the channel bound used
above, including erased channels outside the lattice. -/
theorem bounded_channelRate_le (E : BoundedPaths.Environment) (x : ℤ) (dir : Direction) :
    channelRate E.rates x dir ≤ E.clock := by
  by_cases hx : InLattice E.rates.lattice x
  · have hx0 : 0 ≤ x := by simpa [InLattice, E.halfLine] using hx
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    have hb := E.original_bound n
    have hp := (BoundedPaths.original_birth_pos E n).le
    have hd := BoundedPaths.original_death_nonneg E n
    cases dir <;> simp only [channelRate, hx, ↓reduceIte] <;> linarith
  · simpa [channelRate, hx] using E.clock_pos.le

theorem ae_bounded_hasBarriers (E : BoundedPaths.Environment) :
    ∀ᵐ ω ∂law E.rates, HasBarriers E.rates ω := by
  exact ae_hasBarriers E.rates (fun x dir =>
    samplingRate_le_max (bounded_channelRate_le E x dir))

end KM.Graphical
