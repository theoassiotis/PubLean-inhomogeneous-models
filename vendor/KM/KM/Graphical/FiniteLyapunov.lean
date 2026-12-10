module
public import KM.Graphical.FiniteGraphicalGeneral
public import KM.NaturalBoundaryLyapunov
/-! Quantitative finite-box survival estimates from the actual graphical
matrix law. No stopped-process or nonexplosion premise is used. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.Operator
namespace KM.Graphical.FiniteLyapunov
open FiniteGraphicalLaw FiniteGraphicalExpansion

/-- A finite matrix row tested against a fixed vector is continuous and linear
for the operator norm; finite dimensionality supplies continuity. -/
def rowTest {S : Type*} [Fintype S] (i : S) (W : S → ℝ) : Matrix S S ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ∑ j, M i j*W j
      map_add' := by intro M N; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro c M; simp [Finset.mul_sum,mul_assoc] }

theorem exp_row_hasDerivAt {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (i : S) (W : S → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∑ j, NormedSpace.exp (u • Q) i j*W j)
      (∑ j, NormedSpace.exp (t • Q) i j*(∑ k, Q j k*W k)) t := by
  have h := (rowTest i W).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const Q t)
  change HasDerivAt _ (∑ j, (NormedSpace.exp (t • Q)*Q) i j*W j) t at h
  have he : (∑ j, (NormedSpace.exp (t • Q)*Q) i j*W j) =
      ∑ j, NormedSpace.exp (t • Q) i j*(∑ k, Q j k*W k) := by
    simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  rw [he] at h
  exact h

/-- A finite substochastic exponential with QW≥−1 loses at most the
Lyapunov budget. This is a deterministic finite matrix calculus lemma. -/
theorem matrix_survival_defect_bound {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ)
    (hn : ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ NormedSpace.exp (t • Q) i j)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ i, (∑ j, NormedSpace.exp (t • Q) i j) ≤ 1)
    (W : S → ℝ) (L : ℝ) (hW : ∀ j, W j ≤ L)
    (hQ : ∀ j, -1 ≤ ∑ k, Q j k*W k)
    (t : ℝ) (ht : 0 ≤ t) (i : S) :
    L*(1-∑ j, NormedSpace.exp (t • Q) i j) ≤ L-W i+t := by
  let u : ℝ → ℝ := fun a => ∑ j, NormedSpace.exp (a • Q) i j*W j
  let d : ℝ → ℝ := fun a => ∑ j, NormedSpace.exp (a • Q) i j*(∑ k, Q j k*W k)
  have hu (a : ℝ) : HasDerivAt u (d a) a := exp_row_hasDerivAt Q i W a
  have hd (a : ℝ) (ha : 0 ≤ a) : -1 ≤ d a := by
    calc
      -1 ≤ -(∑ j, NormedSpace.exp (a • Q) i j) := by linarith [hs a ha i]
      _ = ∑ j, NormedSpace.exp (a • Q) i j*(-1) := by simp
      _ ≤ d a := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQ j) (hn a ha i j)
  have hcmp : W i-t ≤ u t := by
    have h := image_le_of_deriv_right_le_deriv_boundary
      (f := fun a => W i-a) (f' := fun _ => -1)
      (B := u) (B' := d) (a := 0) (b := t)
      (by fun_prop)
      (fun a _ => by
        convert ((hasDerivAt_const a (W i)).sub (hasDerivAt_id a)).hasDerivWithinAt using 1
        · funext b; rfl
        · simp)
      (by simp [u,Matrix.one_apply])
      (fun a _ => (hu a).continuousAt.continuousWithinAt)
      (fun a _ => (hu a).hasDerivWithinAt)
      (fun a ha => hd a ha.1) (x := t) ⟨ht,le_rfl⟩
    exact h
  have hup : u t ≤ L*(∑ j, NormedSpace.exp (t • Q) i j) := by
    calc
      _ ≤ ∑ j, NormedSpace.exp (t • Q) i j*L :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hW j) (hn t ht i j)
      _ = _ := by rw [← Finset.sum_mul,mul_comm]
  nlinarith

/-- The actual finite graphical kernel supplies every matrix-law hypothesis
of the deterministic Lyapunov estimate. -/
theorem liveKernel_survival_defect_bound (R : Rates) (hR : PositiveRates R) (B : ℕ)
    (W : Fin (2*B+1) → ℝ) (L : ℝ) (hW : ∀ j, W j ≤ L)
    (hQ : ∀ j, -1 ≤ ∑ k, KM.boxGenerator R false B j k*W k)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin (2*B+1)) :
    L*(1-∑ j, liveKernel R B t i j) ≤ L-W i+t := by
  have he := FiniteGraphicalGeneral.liveKernel_eq_source_exp R hR B
  rw [he t ht]
  exact matrix_survival_defect_bound (KM.boxGenerator R false B)
    (fun a ha i j => by rw [← he a ha]; exact liveKernel_nonneg R B a i j)
    (fun a ha i => by rw [← he a ha]; exact liveKernel_row_sum_le_one R B a i)
    W L hW hQ t ht i

/-- Extension by zero of a live box vector, expressed without a choice
of an inverse label map. -/
def boxSelect (B : ℕ) (W : Fin (2*B+1) → ℝ) (z : ℤ) : ℝ :=
  ∑ j, if z=boxSite B j then W j else 0

@[simp] theorem boxSelect_site (B : ℕ) (W : Fin (2*B+1) → ℝ) (i : Fin (2*B+1)) :
    boxSelect B W (boxSite B i)=W i := by
  have he (j : Fin (2*B+1)) : boxSite B i=boxSite B j ↔ i=j := (boxSite_injective B).eq_iff
  simp [boxSelect,he]

theorem boxSelect_outside (B : ℕ) (W : Fin (2*B+1) → ℝ) (z : ℤ)
    (hz : z ∉ signedSites B) : boxSelect B W z=0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hne : z ≠ boxSite B j := fun h => hz (h ▸ boxSite_mem B j)
  simp [hne]

/-- The literal source box generator acts by the two actual source
channels, with test vector extended by zero at exits. -/
theorem boxGenerator_action (R : Rates) (hR : PositiveRates R) (B : ℕ)
    (W : Fin (2*B+1) → ℝ) (i : Fin (2*B+1)) :
    (∑ j, KM.boxGenerator R false B i j*W j) =
      channelRate R (boxSite B i) .right * (boxSelect B W (boxSite B i+1)-W i) +
      channelRate R (boxSite B i) .left * (boxSelect B W (boxSite B i-1)-W i) := by
  have he (j : Fin (2*B+1)) : KM.boxGenerator R false B i j*W j =
      channelRate R (boxSite B i) .right *
        ((if boxSite B i+1=boxSite B j then W j else 0)-(if boxSite B i=boxSite B j then W j else 0)) +
      channelRate R (boxSite B i) .left *
        ((if boxSite B i-1=boxSite B j then W j else 0)-(if boxSite B i=boxSite B j then W j else 0)) := by
    have hg := FiniteGraphicalGeneral.firstGenerator_eq_source R hR (signedSites B) (boxSite_mem B i) (boxSite B j)
    rw [firstGenerator_eq_arrowGenerator,arrowGenerator_source R (signedSites B) (boxSite_mem B i)] at hg
    change KM.generator R false (boxSite B i) (boxSite B j)*W j = _
    rw [← hg]
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  change _*(boxSelect B W (boxSite B i+1)-boxSelect B W (boxSite B i)) +
    _*(boxSelect B W (boxSite B i-1)-boxSelect B W (boxSite B i)) = _
  rw [boxSelect_site]

open NaturalBoundaryLyapunov

def lyapunovVector (R : Rates) (B : ℕ) (i : Fin (2*B+1)) : ℝ :=
  potential R (B+1)-potential R (boxSite B i).toNat

theorem lyapunovVector_le (R : Rates) (hR : PositiveRates R) (B : ℕ) (i : Fin (2*B+1)) :
    lyapunovVector R B i ≤ potential R (B+1) :=
  sub_le_self _ (potential_nonneg hR _)

theorem lyapunovVector_select (R : Rates) (B : ℕ) {z : ℤ} (hz : z ∈ signedSites B) :
    boxSelect B (lyapunovVector R B) z = potential R (B+1)-potential R z.toNat := by
  obtain ⟨i,rfl⟩ := boxSite_surjective B hz
  rw [boxSelect_site]
  rfl

theorem lyapunovVector_select_nonneg (R : Rates) (B : ℕ) (z : ℤ)
    (hz : 0 ≤ z) (hzB : z ≤ (B : ℤ)+1) :
    boxSelect B (lyapunovVector R B) z = potential R (B+1)-potential R z.toNat := by
  by_cases hzb : z ≤ (B : ℤ)
  · apply lyapunovVector_select
    simp only [signedSites,InfiniteFlow.box,Finset.mem_Icc]
    constructor <;> omega
  · have he : z=(B : ℤ)+1 := by omega
    rw [boxSelect_outside]
    · have hn : z.toNat=B+1 := by omega
      simp [hn]
    · simp only [signedSites,InfiniteFlow.box,Finset.mem_Icc]
      omega

theorem lyapunovVector_generator_nonnegative (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (i : Fin (2*B+1)) (hi : 0 ≤ boxSite B i) :
    (∑ j, KM.boxGenerator R false B i j*lyapunovVector R B j) = -1 := by
  let x := boxSite B i
  let n := x.toNat
  have hn : (n : ℤ)=x := Int.toNat_of_nonneg hi
  have hxb : x ≤ B := (Finset.mem_Icc.mp (boxSite_mem B i)).2
  have hxL : InLattice R.lattice x := Or.inr hi
  rw [boxGenerator_action R hR]
  rw [lyapunovVector_select_nonneg R B (x+1) (by omega) (by omega)]
  have hnp : (x+1).toNat=n+1 := by omega
  simp only [hnp,lyapunovVector]
  change channelRate R x .right * (_-(potential R (B+1)-potential R n)) +
    channelRate R x .left * (_-(potential R (B+1)-potential R n)) = -1
  simp only [channelRate,hxL,ite_true]
  have hg := generator_potential hR hL n
  by_cases hn0 : n=0
  · have hx0 : x=0 := by omega
    rw [hx0,hR.2.2 hL]
    simp only [zero_mul,add_zero]
    rw [hn0] at hg ⊢
    simp only [Nat.cast_zero,hR.2.2 hL,zero_mul,add_zero] at hg
    nlinarith
  · have hleft : 0 ≤ x-1 := by omega
    rw [lyapunovVector_select_nonneg R B (x-1) hleft (by omega)]
    have hnm : (x-1).toNat=n-1 := by omega
    rw [hnm]
    rw [hn] at hg
    nlinarith

/-- The explicit source potential supplies the finite generator inequality;
negative box labels are stationary dummy rows. -/
theorem lyapunovVector_generator_lower (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (i : Fin (2*B+1)) :
    -1 ≤ ∑ j, KM.boxGenerator R false B i j*lyapunovVector R B j := by
  by_cases hi : 0 ≤ boxSite B i
  · rw [lyapunovVector_generator_nonnegative R hR hL B i hi]
  · rw [boxGenerator_action R hR]
    have hx : ¬ InLattice R.lattice (boxSite B i) := by simpa [InLattice,hL] using hi
    simp [channelRate,hx]

/-- Actual finite killed graphical missing mass is bounded by the literal
source Lyapunov function, for unbounded positive half-line rates. -/
theorem lyapunov_survival_defect_bound (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (i : Fin (2*B+1)) :
    potential R (B+1)*(1-∑ j, liveKernel R B t i j) ≤
      potential R (boxSite B i).toNat+t := by
  have h := liveKernel_survival_defect_bound R hR B (lyapunovVector R B) (potential R (B+1))
    (lyapunovVector_le R hR B) (lyapunovVector_generator_lower R hR hL B) t ht i
  simpa only [lyapunovVector,sub_sub_cancel] using h

/-- Clipped natural initial label; it equals n once the box contains n. -/
def naturalLabel (B n : ℕ) : Fin (2*B+1) := ⟨min n B+B,by omega⟩

@[simp] theorem boxSite_naturalLabel (B n : ℕ) :
    boxSite B (naturalLabel B n)=(min n B : ℕ) := by
  simp only [boxSite,naturalLabel]
  omega

/-- Actual surviving mass in a finite killed graphical box. -/
def survival (R : Rates) (B : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ j, liveKernel R B t (naturalLabel B n) j

theorem survival_nonneg (R : Rates) (B : ℕ) (t : ℝ) (n : ℕ) : 0 ≤ survival R B t n :=
  Finset.sum_nonneg fun j _ => liveKernel_nonneg R B t _ j

theorem survival_le_one (R : Rates) (B : ℕ) (t : ℝ) (n : ℕ) : survival R B t n ≤ 1 :=
  liveKernel_row_sum_le_one R B t _

theorem potential_succ_pos (R : Rates) (hR : PositiveRates R) (B : ℕ) :
    0 < potential R (B+1) := by
  have h := potential_strictMono hR (show 0 < B+1 by omega)
  simpa using h

/-- Explicit missing-mass bound from the literal source potential. -/
theorem survival_defect_le (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    1-survival R B t n ≤ (potential R n+t)/potential R (B+1) := by
  have h := lyapunov_survival_defect_bound R hR hL B t ht (naturalLabel B n)
  simp only [boxSite_naturalLabel,Int.toNat_natCast] at h
  have hm := (potential_strictMono hR).monotone (Nat.min_le_left n B)
  apply (le_div_iff₀ (potential_succ_pos R hR B)).mpr
  change (1-∑ j,liveKernel R B t (naturalLabel B n) j)*potential R (B+1) ≤ _
  nlinarith

/-- Source natural-boundary series (8) alone forces the actual finite
killed graphical missing mass to vanish. -/
theorem survival_defect_tendsto_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun B : ℕ => 1-survival R B t n) atTop (nhds 0) := by
  have hsucc : Tendsto (fun B : ℕ => B+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b,fun B hB => by omega⟩
  have hlim := ((potential_tendsto_atTop hR hN).comp hsucc).const_div_atTop (potential R n+t)
  exact squeeze_zero (fun B => sub_nonneg.mpr (survival_le_one R B t n))
    (fun B => survival_defect_le R hR hL B t ht n) hlim

/-- Actual finite killed graphical survival converges to one for arbitrary
positive natural half-line rates; no global bound is used. -/
theorem survival_tendsto_one (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun B : ℕ => survival R B t n) atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (survival_defect_tendsto_zero R hR hL hN t ht n)
  simpa only [sub_sub_cancel,sub_zero] using h

/-- The finite matrix survival is the probability of the actual finite
trajectory's live endpoint, not an imposed subprobability kernel. -/
theorem survival_eq_live_probability (R : Rates) (B : ℕ) (t : ℝ) (n : ℕ) :
    survival R B t n = (law R).real
      {ω | InfiniteFlow.finite R (signedSites B) 0 t (boxSite B (naturalLabel B n)) ω ∈ signedSites B} := by
  let μ := FiniteGraphicalLaw.transition R (signedSites B) t (boxSite B (naturalLabel B n))
  have hd : Pairwise (fun j k : Fin (2*B+1) => Disjoint ({boxSite B j} : Set ℤ) {boxSite B k}) := by
    intro j k hjk
    exact disjoint_singleton.mpr (fun he => hjk (boxSite_injective B he))
  have hu : (⋃ j : Fin (2*B+1), ({boxSite B j} : Set ℤ)) = (signedSites B : Set ℤ) := by
    ext z
    simp only [mem_iUnion,mem_singleton_iff,Finset.mem_coe]
    constructor
    · rintro ⟨j,rfl⟩
      exact boxSite_mem B j
    · intro hz
      obtain ⟨j,hj⟩ := boxSite_surjective B hz
      exact ⟨j,hj.symm⟩
  have hm := FiniteGraphicalLaw.transition_apply R (signedSites B) t
    (boxSite B (naturalLabel B n)) (Finset.measurableSet (signedSites B))
  have hs : survival R B t n = μ.real (signedSites B : Set ℤ) := by
    change (∑ j : Fin (2*B+1), μ.real {boxSite B j}) = _
    rw [← measureReal_iUnion_fintype hd (fun j => measurableSet_singleton (boxSite B j)),hu]
  rw [hs]
  exact congrArg ENNReal.toReal hm

/-- An actual finite-driver trajectory frozen outside its source set
cannot exit and then return. Consequently a live endpoint certifies its
whole real-time segment stayed in the source set. -/
theorem finite_survival_iff_stays {R : Rates} {ω : Sample} (hn : NoSimultaneous R ω)
    (sites : Finset ℤ) (x : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    InfiniteFlow.finite R sites 0 t x ω ∈ sites ↔
      ∀ u, 0 ≤ u → u ≤ t → InfiniteFlow.finite R sites 0 u x ω ∈ sites := by
  constructor
  · intro hend u hu hut
    by_contra hout
    have hc := InfiniteFlow.finite_comp hn sites hu hut x
    rw [finite_fixes_outside R sites hout u t ω] at hc
    exact hout (hc ▸ hend)
  · intro hall
    exact hall t ht le_rfl

/-- Finite actual source drivers preserve the reflecting half-line for
arbitrary positive rates, including on off-support clock samples. -/
theorem finite_halfLine_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (sites : Finset ℤ) (s t : ℝ) (n : ℕ) (ω : Sample) :
    0 ≤ InfiniteFlow.finite R sites s t n ω := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  apply FiniteArrows.run_nonneg _ _ (Nat.cast_nonneg n)
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact FiniteFlow.events_halfLine R hR hL _ s t ω he

/-- Pure source-selector fact: no signed-box label is a natural endpoint
above the box. It does not require any rate hypothesis. -/
theorem finiteTransition_zero_above (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (n m : ℕ) (hm : B < m) : KM.finiteTransition R dual B t n m=0 := by
  unfold KM.finiteTransition
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  split_ifs with h
  · have hlabel := h.2
    have hjbound := j.2
    dsimp [boxSite] at hlabel
    omega
  · rfl

/-- Exact dictionary between the literal source finite natural row sum
and the actual graphical killed-box survival probability. -/
theorem finiteTransition_tsum_nat_eq_survival (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ B) :
    (∑' m : ℕ, ENNReal.ofReal (KM.finiteTransition R false B t n m)) =
      ENNReal.ofReal (survival R B t n) := by
  let Y : Sample → ℤ := InfiniteFlow.finite R (signedSites B) 0 t n
  let A : ℕ → Set Sample := fun m => {ω | Y ω=(m : ℤ) ∧ m ≤ B}
  have hY : Measurable Y := InfiniteFlow.finite_measurable R (signedSites B) 0 t n
  have hA (m : ℕ) : MeasurableSet (A m) := by
    by_cases h : m ≤ B
    · have he : A m=Y ⁻¹' {(m : ℤ)} := by ext ω; simp [A,h]
      rw [he]
      exact hY (measurableSet_singleton (m : ℤ))
    · have he : A m=∅ := by ext ω; simp [A,h]
      rw [he]
      exact MeasurableSet.empty
  have hd : Pairwise (fun m k : ℕ => Disjoint (A m) (A k)) := by
    intro m k hmk
    rw [Set.disjoint_left]
    intro ω hm hk
    exact hmk (by have he := hm.1.symm.trans hk.1; omega)
  have hm (m : ℕ) : ENNReal.ofReal (KM.finiteTransition R false B t n m) = law R (A m) := by
    by_cases hmb : m ≤ B
    · have h := FiniteGraphicalGeneral.finiteTransition_eq_actual_finite_probability R hR B t ht
        (naturalLabel B n) (naturalLabel B m)
      simp only [boxSite_naturalLabel,Nat.min_eq_left hn,Nat.min_eq_left hmb] at h
      rw [h]
      have he : A m={ω | Y ω=(m : ℤ)} := by ext ω; simp [A,hmb]
      rw [he,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [finiteTransition_zero_above R false B t n m (by omega),ENNReal.ofReal_zero]
      have he : A m=∅ := by ext ω; simp [A,hmb]
      simp [he]
  have hu : (⋃ m : ℕ, A m)={ω | Y ω ∈ signedSites B} := by
    ext ω
    simp only [mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨m,he,hmb⟩
      rw [he]
      simp only [signedSites,InfiniteFlow.box,Finset.mem_Icc]
      constructor <;> omega
    · intro hω
      have hy0 := finite_halfLine_nonneg R hR hL (signedSites B) 0 t n ω
      change 0 ≤ Y ω at hy0
      have hym : Y ω ≤ B := (Finset.mem_Icc.mp hω).2
      have hy : ((Y ω).toNat : ℤ)=Y ω := Int.toNat_of_nonneg hy0
      exact ⟨(Y ω).toNat,hy.symm,by omega⟩
  simp_rw [hm]
  rw [← measure_iUnion hd hA,hu]
  have hs := survival_eq_live_probability R B t n
  simp only [boxSite_naturalLabel,Nat.min_eq_left hn] at hs
  rw [hs,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end KM.Graphical.FiniteLyapunov
