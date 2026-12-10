module
public import KM.Graphical.NaturalRateApproximation
public import KM.Graphical.BoundedDualGraphicalLaw
public import KM.NaturalUpIntertwining

                                                                              
                                                                            
                                                                         
                                                                         
                                                                            
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalSiegmundDuality
open InfiniteFlow NaturalRateApproximation NaturalGraphicalStabilization
  NaturalLinkIntertwining

/-- Bounded source duality stated for the actual direct forward clock laws
on both sides, with the killed dual cemetery included in its distribution. -/
theorem bounded_probability_duality (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    law E.rates {ω | flow E.rates 0 t n ω ≤ (m : ℤ)}=
      law (dualRates E.rates) {ω | (n : ℤ) ≤ flow (dualRates E.rates) 0 t m ω} := by
  change law E.rates {ω | flow E.rates 0 t n ω ∈ Iic (m : ℤ)}=
    law (dualRates E.rates) {ω | flow (dualRates E.rates) 0 t m ω ∈ Ici (n : ℤ)}
  rw [← SiegmundFlow.transition_apply _ _ _ _ measurableSet_Iic,
    ← SiegmundFlow.transition_apply _ _ _ _ measurableSet_Ici,
    DualBirthDeathLaw.original_transition_eq_endpointLaw E t ht n,
    BoundedDualGraphicalLaw.transition_eq_endpointLaw E t ht m,
    DualBirthDeathLaw.original_endpoint_Iic E t n m,
    DualBirthDeathLaw.dual_endpoint_Ici E t m n]
  exact BoundedDuality.pathLaw_lower_eq_dual_upper E t ht n m

/-- Natural infinity control makes the bounded source probability duality
pass to the unbounded actual endpoint distributions, including both walls. -/
theorem probability_duality (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    law R {ω | flow R 0 t n ω ≤ (m : ℤ)}=
      law (dualRates R) {ω | (n : ℤ) ≤ flow (dualRates R) 0 t m ω} := by
  have hF := endpoint_tendsto R hR hL hN false t ht n (Iic (m : ℤ))
  have hD := endpoint_tendsto R hR hL hN true t ht m (Ici (n : ℤ))
  have he (B : ℕ) := bounded_probability_duality
    (BoundedRateLocalization.environment R hR hL (B+1)) t ht n m
  have hF' : Tendsto (fun B : ℕ =>
      law (dualRates (BoundedRateLocalization.localizedRates R (B+1)))
        {ω | (n : ℤ) ≤ flow (dualRates (BoundedRateLocalization.localizedRates R (B+1))) 0 t m ω})
      atTop (𝓝 (law R {ω | flow R 0 t n ω ≤ (m : ℤ)})) := by
    apply hF.congr'
    exact Eventually.of_forall he
  exact tendsto_nhds_unique hF' hD

/-- Countable live endpoint decomposition on the actual clock probability
space. No source-kernel or desired transition identity is an input. -/
theorem flow_live_event (S : Rates) (t : ℝ) (x : ℤ) (P : ℕ → Prop) :
    law S {ω | ∃ k : ℕ, flow S 0 t x ω=(k : ℤ) ∧ P k}=
      ∑' k : ℕ, if P k then law S {ω | flow S 0 t x ω=(k : ℤ)} else 0 := by
  let A : ℕ → Set Sample := fun k => if P k then {ω | flow S 0 t x ω=(k : ℤ)} else ∅
  have he : {ω : Sample | ∃ k : ℕ, flow S 0 t x ω=(k : ℤ) ∧ P k}=⋃ k, A k := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨k,hk,hP⟩
      exact ⟨k,by simpa only [A,ite_eq_left hP,mem_ofPred_eq] using hk⟩
    · rintro ⟨k,hk⟩
      by_cases hP : P k
      · exact ⟨k,by simpa only [A,ite_eq_left hP,mem_ofPred_eq] using hk,hP⟩
      · simp only [A,ite_eq_right hP,mem_empty_iff_false] at hk
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    by_cases hPi : P i
    · by_cases hPj : P j
      · have hi' : flow S 0 t x ω=(i : ℤ) := by simpa only [A,ite_eq_left hPi,mem_ofPred_eq] using hi
        have hj' : flow S 0 t x ω=(j : ℤ) := by simpa only [A,ite_eq_left hPj,mem_ofPred_eq] using hj
        exact hij (Int.ofNat_injective (hi'.symm.trans hj'))
      · simp only [A,ite_eq_right hPj,mem_empty_iff_false] at hj
    · simp only [A,ite_eq_right hPi,mem_empty_iff_false] at hi
  have hm (k : ℕ) : MeasurableSet (A k) := by
    by_cases hk : P k
    · simp only [A,ite_eq_left hk]
      exact (flow_measurable S 0 t x) (measurableSet_singleton _)
    · simp only [A,ite_eq_right hk]
      exact MeasurableSet.empty
  rw [he,measure_iUnion hd hm]
  apply tsum_congr
  intro k
  by_cases hk : P k <;> simp only [A,hk,ite_true,ite_false,measure_empty]

/-- Literal lower CDF of the original source minimal transition kernel. -/
theorem original_lower (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    law R {ω | flow R 0 t n ω ≤ (m : ℤ)}=
      ∑' k : ℕ, if k ≤ m then KM.transitionMass R false t (liveSite R hL n) (liveSite R hL k) else 0 := by
  have he : {ω | flow R 0 t n ω ≤ (m : ℤ)} =ᵐ[law R]
      {ω | ∃ k : ℕ, flow R 0 t n ω=(k : ℤ) ∧ k ≤ m} := by
    filter_upwards [ae_forwardGood R hR hL hN] with ω hg
    apply propext
    constructor
    · intro hm
      obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le
        (NaturalGraphicalFDD.forward_flow_nonneg hR hL hg n t)
      exact ⟨k,hk,by omega⟩
    · rintro ⟨k,hk,hkm⟩
      omega
  rw [measure_congr he,flow_live_event]
  apply tsum_congr
  intro k
  by_cases hkm : k ≤ m
  · simp only [ite_eq_left hkm]
    exact flow_endpoint_eq_transitionMass R hR hL hN t ht n k
  · simp only [ite_eq_right hkm]

/-- Literal dual upper tail counts live states only. Its cutoff n is
nonnegative, so the killed cemetery contributes zero, even when n=0. -/
theorem dual_upper (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    law (dualRates R) {ω | (n : ℤ) ≤ flow (dualRates R) 0 t m ω}=
      ∑' k : ℕ, if n ≤ k then KM.transitionMass R true t (liveSite R hL m) (liveSite R hL k) else 0 := by
  have he : {ω | (n : ℤ) ≤ flow (dualRates R) 0 t m ω}=
      {ω | ∃ k : ℕ, flow (dualRates R) 0 t m ω=(k : ℤ) ∧ n ≤ k} := by
    ext ω
    change ((n : ℤ) ≤ flow (dualRates R) 0 t m ω) ↔
      ∃ k : ℕ, flow (dualRates R) 0 t m ω=(k : ℤ) ∧ n ≤ k
    constructor
    · intro hn
      obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg n).trans hn)
      exact ⟨k,hk,by omega⟩
    · rintro ⟨k,hk,hkN⟩
      omega
  rw [he,flow_live_event]
  apply tsum_congr
  intro k
  by_cases hnk : n ≤ k
  · simp only [ite_eq_left hnk]
    exact NaturalDualFiniteLaw.flow_endpoint_eq_transitionMass R hR hL hN t ht m k
  · simp only [ite_eq_right hnk]

/-- Exact Lemma2.1 source transition duality for all natural reflecting
half-line rates. No bounded-rate hypothesis remains. -/
theorem siegmund_duality (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) : SiegmundDuality R := by
  intro t ht x y
  obtain ⟨n,rfl⟩ := (liveEquiv R hL).surjective x
  obtain ⟨m,rfl⟩ := (liveEquiv R hL).surjective y
  rw [← (liveEquiv R hL).tsum_eq,← (liveEquiv R hL).tsum_eq]
  have h := (original_lower R hR hL hN t ht n m).symm.trans
    ((probability_duality R hR hL hN t ht n m).trans (dual_upper R hR hL hN t ht n m))
  convert h using 1 <;> apply tsum_congr <;> intro k
  · have he : liveSite R hL k ≤ liveSite R hL m ↔ k ≤ m := by change (k : ℤ) ≤ (m : ℤ) ↔ k ≤ m; omega
    simp only [liveSite,he]
  · have he : liveSite R hL n ≤ liveSite R hL k ↔ n ≤ k := by change (n : ℤ) ≤ (k : ℤ) ↔ n ≤ k; omega
    simp only [liveSite,he]

                                                                        
                                                                          
theorem intertwinings (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) :
    IntertwiningUp R ∧ IntertwiningSame R :=
  NaturalUpIntertwining.intertwinings R hR hL hN (siegmund_duality R hR hL hN)

end KM.Graphical.NaturalSiegmundDuality
