module
public import KM.Graphical.FiniteGraphicalExpansion
/-! Actual finite killed graphical laws for all positive source rates.
Only finitely many rates enter; no global rate bound or natural-boundary
assumption is required, and both source lattices are included. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.Operator
namespace KM.Graphical.FiniteGraphicalGeneral
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FlowShift FutureFlowIndependence
open PastFlowFactorization FiniteFlow InfiniteFlow TransitionSemigroup LocalJumpLaw FiniteGraphicalLaw
open FiniteGraphicalExpansion

theorem channel_nonneg (R : Rates) (hR : PositiveRates R) (x : ℤ) (dir : Direction) :
    0 ≤ channelRate R x dir := by
  by_cases hx : InLattice R.lattice x
  · cases dir with
    | right => simpa [channelRate,hx] using (hR.1 x hx).le
    | left =>
      by_cases he : R.lattice = .halfLine ∧ x=0
      · rcases he with ⟨hL,rfl⟩
        simp [channelRate,hx,hR.2.2 hL]
      · have hd : R.lattice = .bilateral ∨ x ≠ 0 := by
          cases hL : R.lattice <;> simp_all
        simpa [channelRate,hx] using (hR.2.1 x hx hd).le
  · simp [channelRate,hx]

theorem zeroRings_mass (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) :
    law R {ω | ZeroRings R sites t ω} = ENNReal.ofReal (Real.exp (-totalRate R sites*t)) := by
  rw [show law R {ω | ZeroRings R sites t ω} =
      ∏ c ∈ channels sites, ClockIncrements.mass (channelRate R c.1 c.2) t 0 from
    finite_channelCount_mass R t ht (channels sites) (fun _ => 0)
      (fun c _ => channel_nonneg R hR c.1 c.2)]
  simp only [ClockIncrements.mass,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun c hc => (Real.exp_pos _).le),← Real.exp_sum]
  congr 2
  simp only [totalRate,Finset.sum_mul,Finset.sum_neg_distrib,neg_mul]

theorem oneRing_mass (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t)
    (c : Channel) (hc : c ∈ channels sites) :
    law R {ω | OneRing R sites t c ω} =
      ENNReal.ofReal (Real.exp (-totalRate R sites*t) * (channelRate R c.1 c.2*t)) := by
  have h := finite_channelCount_mass R t ht (channels sites) (fun d => if d=c then 1 else 0)
    (fun d _ => channel_nonneg R hR d.1 d.2)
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

theorem caseEvent_weight (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ) (t : ℝ) (ht : 0 ≤ t)
    (i : RingCase sites) : (law R).real (caseEvent R sites t i) = caseWeight R sites t i := by
  cases i with
  | none =>
    rw [measureReal_def,caseEvent,zeroRings_mass R hR sites t ht,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  | some c =>
    rw [measureReal_def,caseEvent,oneRing_mass R hR sites t ht c.1 c.2,ENNReal.toReal_ofReal]
    · rfl
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (channel_nonneg R hR _ _) ht)

theorem finite_probability_error (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ)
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

theorem finite_probability_hasDerivWithinAt_zero (R : Rates) (hR : PositiveRates R)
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
theorem liveKernel_entry_hasDerivWithinAt_zero (R : Rates) (hR : PositiveRates R) (B : ℕ)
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

theorem firstGenerator_eq_source (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ)
    {x : ℤ} (hx : x ∈ sites) (y : ℤ) :
    firstGenerator R sites x y = KM.generator R false x y := by
  rw [firstGenerator_eq_arrowGenerator,arrowGenerator_source R sites hx,birthDeath_delta_formula]
  cases hL : R.lattice with
  | bilateral => simp [channelRate,InLattice,hL,KM.generator,activeRates]
  | halfLine =>
      by_cases hx0 : 0 ≤ x
      · have hlx : InLattice R.lattice x := Or.inr hx0
        by_cases hy0 : 0 ≤ y
        · have hly : InLattice R.lattice y := Or.inr hy0
          simp [channelRate,hlx,KM.generator,activeRates,hly]
        · have hly : ¬ InLattice R.lattice y := by simpa [InLattice,hL] using hy0
          have hxy : y ≠ x := by omega
          have hr : y ≠ x+1 := by omega
          by_cases hxzero : x=0
          · subst x
            have hr' : y ≠ (1 : ℤ) := by omega
            simp [channelRate,hlx,KM.generator,hly,hxy,hr',hR.2.2 hL]
          · have hl : y ≠ x-1 := by omega
            simp [hlx,KM.generator,hly,hxy,hr,hl]
      · have hlx : ¬ InLattice R.lattice x := by simpa [InLattice,hL] using hx0
        simp [channelRate,hlx,KM.generator]
    
theorem leadingMatrix_hasDerivAt_zero (R : Rates) (hR : PositiveRates R) (B : ℕ) :
    HasDerivAt (leadingMatrix R B) (KM.boxGenerator R false B) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun c hc =>
    (caseWeight_hasDerivAt_zero R (signedSites B) c).smul_const (caseMatrix B c))
  have he : (∑ c : RingCase (signedSites B), caseDerivative R (signedSites B) c • caseMatrix B c) =
      KM.boxGenerator R false B := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,caseMatrix]
    have hh : (∑ c : RingCase (signedSites B), caseDerivative R (signedSites B) c *
        (if caseValue (signedSites B) (boxSite B i) c=boxSite B j then 1 else 0)) =
        firstGenerator R (signedSites B) (boxSite B i) (boxSite B j) := by
      apply Finset.sum_congr rfl
      intro c hc
      split_ifs <;> simp
    rw [hh,firstGenerator_eq_source R hR (signedSites B) (boxSite_mem B i)]
    rfl
  rw [he] at h
  exact h

theorem liveKernel_norm_error (R : Rates) (hR : PositiveRates R) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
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

/-- The actual finite killed transition matrix has the source generator
as its operator-norm right derivative at zero. -/
theorem liveKernel_hasDerivWithinAt_zero (R : Rates) (hR : PositiveRates R) (B : ℕ) :
    HasDerivWithinAt (liveKernel R B) (KM.boxGenerator R false B) (Ici 0) 0 := by
  let c := (Fintype.card (Fin (2*B+1)) : ℝ)
  have hr : HasDerivAt (fun t => c*remainderBound R (signedSites B) t) 0 0 := by
    simpa only [mul_zero] using HasDerivAt.const_mul c (remainderBound_hasDerivAt_zero R (signedSites B))
  apply hasDerivWithinAt_of_norm_error (liveKernel R B) (leadingMatrix R B)
    (fun t => c*remainderBound R (signedSites B) t) (KM.boxGenerator R false B)
    (leadingMatrix_hasDerivAt_zero R hR B) hr
  · simp [remainderBound]
  · have h := liveKernel_norm_error R hR B 0 le_rfl
    have he : ‖liveKernel R B 0-leadingMatrix R B 0‖ = 0 :=
      le_antisymm (by simpa [remainderBound] using h) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  · exact liveKernel_norm_error R hR B

theorem liveKernel_continuousOn (R : Rates) (hR : PositiveRates R) (B : ℕ) :
    ContinuousOn (liveKernel R B) (Ici 0) := by
  exact ContractiveSemigroupContinuity.continuousOn_of_right_zero (liveKernel R B)
    (liveKernel_zero R B) (liveKernel_comp_real R B)
    (fun t _ => liveKernel_norm_le_one R B t)
    (liveKernel_hasDerivWithinAt_zero R hR B).continuousWithinAt

                                                                        
                                                                   
                                                  
theorem liveKernel_eq_source_exp (R : Rates) (hR : PositiveRates R) (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    liveKernel R B t = NormedSpace.exp (t • KM.boxGenerator R false B) := by
  exact BanachSemigroupUniqueness.eq_exp_of_right_semigroup (liveKernel R B)
    (KM.boxGenerator R false B) (liveKernel_zero R B)
    (liveKernel_continuousOn R hR B) (liveKernel_comp_real R B)
    (liveKernel_hasDerivWithinAt_zero R hR B) t ht

                                                                     
                                                                    
theorem finiteTransition_eq_actual_finite_probability
    (R : Rates) (hR : PositiveRates R) (B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (i j : Fin (2*B+1)) :
    KM.finiteTransition R false B t (boxSite B i) (boxSite B j) =
      (law R).real {ω | finite R (signedSites B) 0 t (boxSite B i) ω=boxSite B j} := by
  rw [← liveKernel_eq_probability]
  rw [liveKernel_eq_source_exp R hR B t ht]
  have hi (a : Fin (2*B+1)) : boxSite B a=boxSite B i ↔ a=i :=
    (boxSite_injective B).eq_iff
  have hj (a : Fin (2*B+1)) : boxSite B a=boxSite B j ↔ a=j :=
    (boxSite_injective B).eq_iff
  simp [KM.finiteTransition,hi,hj,ite_and]

end KM.Graphical.FiniteGraphicalGeneral
