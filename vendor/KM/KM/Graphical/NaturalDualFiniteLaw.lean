module
public import KM.Graphical.NaturalDualStabilization
/-! Finite source killed-dual endpoint law. The actual signed driver includes
its absorbing negative cemetery; the source live generator excludes negative
targets. A diagonal projection identifies the live blocks explicitly.

The finite expansion proof is adapted from checked
`KM.Graphical.FiniteGraphicalGeneral`, with its positive-source-rate premise
replaced by actual channel nonnegativity and its source generator replaced
by the actual arrow generator. The killed-dual channel nonnegativity premise
is proved below from original positive rates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.Operator
namespace KM.Graphical.NaturalDualFiniteLaw
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FlowShift FutureFlowIndependence
open PastFlowFactorization FiniteFlow InfiniteFlow TransitionSemigroup LocalJumpLaw FiniteGraphicalLaw
open FiniteGraphicalExpansion

def actualGenerator (R : Rates) (B : ℕ) : Matrix (Fin (2*B+1)) (Fin (2*B+1)) ℝ :=
  fun i j => firstGenerator R (signedSites B) (boxSite B i) (boxSite B j)

theorem zeroRings_mass (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) :
    law R {ω | ZeroRings R sites t ω} = ENNReal.ofReal (Real.exp (-totalRate R sites*t)) := by
  rw [show law R {ω | ZeroRings R sites t ω} =
      ∏ c ∈ channels sites, ClockIncrements.mass (channelRate R c.1 c.2) t 0 from
    finite_channelCount_mass R t ht (channels sites) (fun _ => 0)
      (fun c _ => hR c.1 c.2)]
  simp only [ClockIncrements.mass,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun c hc => (Real.exp_pos _).le),← Real.exp_sum]
  congr 2
  simp only [totalRate,Finset.sum_mul,Finset.sum_neg_distrib,neg_mul]

theorem oneRing_mass (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t)
    (c : Channel) (hc : c ∈ channels sites) :
    law R {ω | OneRing R sites t c ω} =
      ENNReal.ofReal (Real.exp (-totalRate R sites*t) * (channelRate R c.1 c.2*t)) := by
  have h := finite_channelCount_mass R t ht (channels sites) (fun d => if d=c then 1 else 0)
    (fun d _ => hR d.1 d.2)
  change law R {ω | OneRing R sites t c ω} = _ at h
  rw [h]
  have hm (d : Channel) : ClockIncrements.mass (channelRate R d.1 d.2) t (if d=c then 1 else 0) =
      ENNReal.ofReal (Real.exp (-channelRate R d.1 d.2*t)) *
        (if d=c then ENNReal.ofReal (channelRate R d.1 d.2*t) else 1) := by
    by_cases hdc : d=c <;> simp [hdc,ClockIncrements.mass,ENNReal.ofReal_mul,(Real.exp_pos _).le]
  simp_rw [hm]
  rw [Finset.prod_mul_distrib]
  have he : (∏ d ∈ channels sites, ENNReal.ofReal (Real.exp (-channelRate R d.1 d.2*t))) =
      ENNReal.ofReal (Real.exp (-totalRate R sites*t)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun d hd => (Real.exp_pos _).le),← Real.exp_sum]
    congr 2
    simp only [totalRate,Finset.sum_mul,Finset.sum_neg_distrib,neg_mul]
  rw [he]
  have hp : (∏ d ∈ channels sites, if d=c then ENNReal.ofReal (channelRate R d.1 d.2*t) else 1) =
      ENNReal.ofReal (channelRate R c.1 c.2*t) := by
    simpa only [eq_comm,ite_eq_left hc] using Finset.prod_ite_eq (channels sites) c
      (fun d => ENNReal.ofReal (channelRate R d.1 d.2*t))
  rw [hp,← ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem caseEvent_weight (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t)
    (i : RingCase sites) : (law R).real (caseEvent R sites t i) = caseWeight R sites t i := by
  cases i with
  | none =>
    rw [measureReal_def,caseEvent,zeroRings_mass R hR sites t ht,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  | some c =>
    rw [measureReal_def,caseEvent,oneRing_mass R hR sites t ht c.1 c.2,ENNReal.toReal_ofReal]
    · rfl
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hR _ _) ht)

theorem finite_probability_error (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (sites : Finset ℤ)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ remainderBound R sites t ∧
      (law R).real {ω | finite R sites 0 t x ω = y} = leading R sites t x y + r := by
  obtain ⟨r,hr,hrb,he⟩ := finite_partition_error (law R) (finite R sites 0 t x)
    (finite_measurable R sites 0 t x) (caseEvent R sites t)
    (caseEvent_measurable R sites t) (caseEvent_disjoint R sites t)
    (caseValue sites x) (caseEvent_value R sites t ht x) y
  simp_rw [caseEvent_weight R hR sites t ht] at hrb he
  rw [sum_caseWeight] at hrb
  exact ⟨r,hr,hrb,he⟩

theorem finite_probability_hasDerivWithinAt_zero (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d)
    (sites : Finset ℤ) (x y : ℤ) :
    HasDerivWithinAt (fun t => (law R).real {ω | finite R sites 0 t x ω=y})
      (firstGenerator R sites x y) (Ici 0) 0 := by
  let F : ℝ → ℝ := fun t => (law R).real {ω | finite R sites 0 t x ω=y}
  apply hasDerivWithinAt_of_error_bound F (fun t => leading R sites t x y)
    (remainderBound R sites) (firstGenerator R sites x y)
    (leading_hasDerivAt_zero R sites x y) (remainderBound_hasDerivAt_zero R sites)
  · simp [remainderBound]
  · obtain ⟨r,hr,hrb,he⟩ := finite_probability_error R hR sites 0 le_rfl x y
    have hrle : r ≤ 0 := by simpa [remainderBound] using hrb
    have hr0 : r=0 := le_antisymm hrle hr
    simpa only [hr0,add_zero] using he
  · intro t ht
    obtain ⟨r,hr,hrb,he⟩ := finite_probability_error R hR sites t ht x y
    change ‖(law R).real {ω | finite R sites 0 t x ω=y}-leading R sites t x y‖ ≤ _
    rw [he]
    simpa only [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hr] using hrb

/-- Actual killed live-box matrix entries have the proved right generator. -/
theorem liveKernel_entry_hasDerivWithinAt_zero (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (B : ℕ)
    (i j : Fin (2*B+1)) :
    HasDerivWithinAt (fun t => liveKernel R B t i j)
      (firstGenerator R (signedSites B) (boxSite B i) (boxSite B j)) (Ici 0) 0 := by
  have he : (fun t => liveKernel R B t i j) =
      (fun t => (law R).real {ω | finite R (signedSites B) 0 t (boxSite B i) ω=boxSite B j}) := by
    funext t
    have h := transition_apply R (signedSites B) t (boxSite B i) (measurableSet_singleton (boxSite B j))
    simpa only [liveKernel,liveMass,measureReal_def,mem_singleton_iff] using congrArg ENNReal.toReal h
  rw [he]
  exact finite_probability_hasDerivWithinAt_zero R hR (signedSites B) (boxSite B i) (boxSite B j)

theorem leadingMatrix_hasDerivAt_zero (R : Rates) (_hR : ∀ x d, 0 ≤ channelRate R x d) (B : ℕ) :
    HasDerivAt (leadingMatrix R B) (actualGenerator R B) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun c hc =>
    (caseWeight_hasDerivAt_zero R (signedSites B) c).smul_const (caseMatrix B c))
  have he : (∑ c : RingCase (signedSites B), caseDerivative R (signedSites B) c • caseMatrix B c) =
      actualGenerator R B := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,caseMatrix]
    have hh : (∑ c : RingCase (signedSites B), caseDerivative R (signedSites B) c *
        (if caseValue (signedSites B) (boxSite B i) c=boxSite B j then 1 else 0)) =
        firstGenerator R (signedSites B) (boxSite B i) (boxSite B j) := by
      apply Finset.sum_congr rfl
      intro c hc
      split_ifs <;> simp
    rw [hh]
    rfl
  rw [he] at h
  exact h

theorem liveKernel_norm_error (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖liveKernel R B t-leadingMatrix R B t‖ ≤
      Fintype.card (Fin (2*B+1))*remainderBound R (signedSites B) t := by
  have hr : 0 ≤ remainderBound R (signedSites B) t := by
    obtain ⟨r,hr,hrb,_⟩ := finite_probability_error R hR (signedSites B) t ht 0 0
    exact hr.trans hrb
  apply matrix_norm_le_card_mul _ _ hr
  intro i j
  simp only [Matrix.sub_apply,leadingMatrix_apply,liveKernel_eq_probability]
  obtain ⟨r,hr,hrb,he⟩ := finite_probability_error R hR (signedSites B) t ht (boxSite B i) (boxSite B j)
  rw [he]
  simpa only [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hr] using hrb

/-- The actual finite driver matrix has its actual arrow generator
as its operator-norm right derivative at zero. -/
theorem liveKernel_hasDerivWithinAt_zero (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (B : ℕ) :
    HasDerivWithinAt (liveKernel R B) (actualGenerator R B) (Ici 0) 0 := by
  let c := (Fintype.card (Fin (2*B+1)) : ℝ)
  have hr : HasDerivAt (fun t => c*remainderBound R (signedSites B) t) 0 0 := by
    simpa only [mul_zero] using HasDerivAt.const_mul c (remainderBound_hasDerivAt_zero R (signedSites B))
  apply hasDerivWithinAt_of_norm_error (liveKernel R B) (leadingMatrix R B)
    (fun t => c*remainderBound R (signedSites B) t) (actualGenerator R B)
    (leadingMatrix_hasDerivAt_zero R hR B) hr
  · simp [remainderBound]
  · have h := liveKernel_norm_error R hR B 0 le_rfl
    have he : ‖liveKernel R B 0-leadingMatrix R B 0‖ = 0 :=
      le_antisymm (by simpa [remainderBound] using h) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  · exact liveKernel_norm_error R hR B

theorem liveKernel_continuousOn (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (B : ℕ) :
    ContinuousOn (liveKernel R B) (Ici 0) := by
  exact ContractiveSemigroupContinuity.continuousOn_of_right_zero (liveKernel R B)
    (liveKernel_zero R B) (liveKernel_comp_real R B)
    (fun t _ => liveKernel_norm_le_one R B t)
    (liveKernel_hasDerivWithinAt_zero R hR B).continuousWithinAt

/-- The actual finite driver matrix is the exponential of its actual arrow
generator. The semigroup and derivative premises are proved from clocks. -/
theorem liveKernel_eq_actual_exp (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    liveKernel R B t = NormedSpace.exp (t • actualGenerator R B) := by
  exact BanachSemigroupUniqueness.eq_exp_of_right_semigroup (liveKernel R B)
    (actualGenerator R B) (liveKernel_zero R B)
    (liveKernel_continuousOn R hR B) (liveKernel_comp_real R B)
    (liveKernel_hasDerivWithinAt_zero R hR B) t ht


private theorem birthDeath_delta_formula (b d : ℝ) (x y : ℤ) :
    b*((if x+1=y then 1 else 0)-(if x=y then 1 else 0)) +
      d*((if x-1=y then 1 else 0)-(if x=y then 1 else 0)) =
      if y=x then -(b+d) else if y=x+1 then b else if y=x-1 then d else 0 := by
  by_cases he : y=x
  · subst y
    have hp : x+1 ≠ x := by omega
    have hm : x-1 ≠ x := by omega
    simp [hp,hm]
    ring
  · by_cases hp : y=x+1
    · subst y
      have hm : x-1 ≠ x+1 := by omega
      simp [Ne.symm he,hm]
    · by_cases hm : y=x-1
      · subst y
        simp [he,Ne.symm he,hp,Ne.symm hp]
      · simp [he,Ne.symm he,hp,Ne.symm hp,hm,Ne.symm hm]

theorem dual_channel_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (x : ℤ) (d : Direction) :
    0 ≤ channelRate (dualRates R) x d := by
  by_cases hx : 0 ≤ x
  · have hxL : InLattice (dualRates R).lattice x := Or.inr hx
    cases d with
    | right =>
      have h := hR.2.1 (x+1) (Or.inr (by omega)) (Or.inr (by omega))
      simpa [channelRate,dualRates,show InLattice R.lattice x from Or.inr hx] using h.le
    | left => simpa [channelRate,dualRates,show InLattice R.lattice x from Or.inr hx] using (hR.1 x (Or.inr hx)).le
  · simp [channelRate,dualRates,InLattice,hL,hx]

/-- Projection onto source live sites; the actual driver may reach −1,
which is outside this projection even when inside the signed clock box. -/
def liveProjection (B : ℕ) : Matrix (Fin (2*B+1)) (Fin (2*B+1)) ℝ :=
  Matrix.diagonal (fun i => if 0 ≤ boxSite B i then 1 else 0)

theorem actualGenerator_live (R : Rates) (hL : R.lattice=.halfLine)
    (B : ℕ) (i j : Fin (2*B+1)) (hj : 0 ≤ boxSite B j) :
    actualGenerator (dualRates R) B i j = KM.boxGenerator R true B i j := by
  unfold actualGenerator KM.boxGenerator
  rw [firstGenerator_eq_arrowGenerator,arrowGenerator_source _ _ (boxSite_mem B i),
    birthDeath_delta_formula]
  by_cases hi : 0 ≤ boxSite B i
  · have hil : InLattice (dualRates R).lattice (boxSite B i) := Or.inr hi
    have hjl : InLattice R.lattice (boxSite B j) := Or.inr hj
    have hil' : InLattice R.lattice (boxSite B i) := Or.inr hi
    simp [channelRate,hil,KM.generator,activeRates,hil',hjl]
  · have hil : ¬InLattice (dualRates R).lattice (boxSite B i) := by
      simp [InLattice,dualRates,hL,hi]
    have hil' : ¬InLattice R.lattice (boxSite B i) := by simp [InLattice,hL,hi]
    have hne : boxSite B j ≠ boxSite B i := by omega
    simp [channelRate,hil,KM.generator,hil',hne]

theorem projection_intertwines (R : Rates) (hL : R.lattice=.halfLine) (B : ℕ) :
    SemiconjBy (liveProjection B) (KM.boxGenerator R true B) (actualGenerator (dualRates R) B) := by
  change liveProjection B * KM.boxGenerator R true B = actualGenerator (dualRates R) B * liveProjection B
  ext i j
  simp only [liveProjection,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hj : 0 ≤ boxSite B j
  · rw [ite_eq_left hj,mul_one,actualGenerator_live R hL B i j hj]
    by_cases hi : 0 ≤ boxSite B i
    · simp [hi]
    · have hil : ¬InLattice R.lattice (boxSite B i) := by simp [InLattice,hL,hi]
      simp [hi,KM.boxGenerator,KM.generator,hil]
  · have hjl : ¬InLattice R.lattice (boxSite B j) := by simp [InLattice,hL,hj]
    simp [hj,KM.boxGenerator,KM.generator,hjl]

theorem actual_exp_live_eq_source (R : Rates) (hL : R.lattice=.halfLine)
    (B : ℕ) (t : ℝ) (i j : Fin (2*B+1))
    (hi : 0 ≤ boxSite B i) (hj : 0 ≤ boxSite B j) :
    NormedSpace.exp (t • actualGenerator (dualRates R) B) i j =
      NormedSpace.exp (t • KM.boxGenerator R true B) i j := by
  have hs : SemiconjBy (liveProjection B) (t • KM.boxGenerator R true B)
      (t • actualGenerator (dualRates R) B) :=
    (projection_intertwines R hL B).smul_right t
  have he := congrArg (fun A : Matrix (Fin (2*B+1)) (Fin (2*B+1)) ℝ => A i j) hs.exp_right.eq
  simpa only [liveProjection,Matrix.diagonal_mul,Matrix.mul_diagonal,ite_eq_left hi,ite_eq_left hj,
    one_mul,mul_one] using he.symm

/-- Exact finite source dual live endpoint law, with wall absorption still
present in the actual driver and excluded from the live source matrix. -/
theorem finiteTransition_eq_actual_finite_probability
    (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (i j : Fin (2*B+1))
    (hi : 0 ≤ boxSite B i) (hj : 0 ≤ boxSite B j) :
    KM.finiteTransition R true B t (boxSite B i) (boxSite B j) =
      (law (dualRates R)).real
        {ω | finite (dualRates R) (box B) 0 t (boxSite B i) ω=boxSite B j} := by
  have his (a : Fin (2*B+1)) : boxSite B a=boxSite B i ↔ a=i := (boxSite_injective B).eq_iff
  have hjs (a : Fin (2*B+1)) : boxSite B a=boxSite B j ↔ a=j := (boxSite_injective B).eq_iff
  calc
    _ = NormedSpace.exp (t • KM.boxGenerator R true B) i j := by
      simp [KM.finiteTransition,his,hjs,ite_and]
    _ = NormedSpace.exp (t • actualGenerator (dualRates R) B) i j :=
      (actual_exp_live_eq_source R hL B t i j hi hj).symm
    _ = liveKernel (dualRates R) B t i j := by
      rw [liveKernel_eq_actual_exp (dualRates R) (dual_channel_nonneg R hR hL) B t ht]
    _ = _ := liveKernel_eq_probability (dualRates R) B t i j

theorem finiteTransition_endpoint_mass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    ENNReal.ofReal (KM.finiteTransition R true B t n m)=
      law (dualRates R) {ω | finite (dualRates R) (box B) 0 t n ω=(m : ℤ)} := by
  have h := finiteTransition_eq_actual_finite_probability R hR hL B t ht
    (FiniteLyapunov.naturalLabel B n) (FiniteLyapunov.naturalLabel B m)
    (by simp [FiniteLyapunov.boxSite_naturalLabel]) (by simp [FiniteLyapunov.boxSite_naturalLabel])
  simp only [FiniteLyapunov.boxSite_naturalLabel,Nat.min_eq_left hn,Nat.min_eq_left hm] at h
  rw [h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Actual source killed-dual endpoints are exactly the literal source
minimal dual kernel for unbounded natural reflecting half-line rates. -/
theorem flow_endpoint_eq_transitionMass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    law (dualRates R) {ω | flow (dualRates R) 0 t n ω=(m : ℤ)} =
      KM.transitionMass R true t ⟨n,Or.inr (Nat.cast_nonneg n)⟩ ⟨m,Or.inr (Nat.cast_nonneg m)⟩ := by
  let A : Set Sample := {ω | flow (dualRates R) 0 t n ω=(m : ℤ)}
  let As : ℕ → Set Sample := fun B => {ω | finite (dualRates R) (box B) 0 t n ω=(m : ℤ)}
  have hA : MeasurableSet A := (flow_measurable (dualRates R) 0 t n) (measurableSet_singleton (m : ℤ))
  have hAs (B : ℕ) : MeasurableSet (As B) :=
    (finite_measurable (dualRates R) (box B) 0 t n) (measurableSet_singleton (m : ℤ))
  have hae : ∀ᵐ ω ∂law (dualRates R), ∀ᶠ B : ℕ in atTop, ω ∈ As B ↔ ω ∈ A := by
    filter_upwards [NaturalDualStabilization.ae_horizon_stabilization R hR hL hN t ht n] with ω hω
    obtain ⟨B,_,_,hstab,hflow⟩ := hω
    filter_upwards [eventually_ge_atTop B] with N hN
    change finite (dualRates R) (box N) 0 t n ω=(m : ℤ) ↔ flow (dualRates R) 0 t n ω=(m : ℤ)
    rw [hstab N hN t ht le_rfl,hflow t ht le_rfl]
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hAs hae
  have he : (fun B : ℕ => ENNReal.ofReal (KM.finiteTransition R true B t n m)) =ᶠ[atTop]
      (fun B => law (dualRates R) (As B)) := by
    filter_upwards [eventually_ge_atTop (max n m)] with B hB
    exact finiteTransition_endpoint_mass R hR hL B t ht n m
      ((le_max_left n m).trans hB) ((le_max_right n m).trans hB)
  have hsource := tendsto_atTop_iSup (BoundedRateLocalization.finiteTransition_mass_monotone hR hL true t ht n m)
  have hactual := hlim.congr' he.symm
  exact tendsto_nhds_unique hactual hsource

#print axioms liveKernel_eq_actual_exp
#print axioms projection_intertwines
#print axioms actual_exp_live_eq_source
#print axioms finiteTransition_eq_actual_finite_probability
#print axioms flow_endpoint_eq_transitionMass
end KM.Graphical.NaturalDualFiniteLaw
