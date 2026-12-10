module
public import KM.Graphical.BilateralBoxDuality
public import KM.Graphical.FiniteRateApproximation
public import KM.BilateralMinimalSemigroup

/-! Exact source bilateral Siegmund duality from finite reflecting cutoffs.
The cutoff dual has absorbing endpoints, but they disappear only through
proved actual finite-driver survival at natural infinity. Arbitrary tail
event probabilities converge setwise before any singleton series is used.
No bounded-rate or additional duality premise remains in the final theorem.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.BilateralSiegmundDuality
open InfiniteFlow BilateralBoxDuality

/-- A cutoff one site beyond the compared box retains both original and
shifted dual source channels exactly. -/
theorem channel_cutoff (R : Rates) (hL : R.lattice=.bilateral) (dual : Bool)
    (B : ℕ) (z : ℤ) (hz : z ∈ box B) (d : Direction) :
    channelRate (activeRates R dual) z d=
      channelRate (activeRates (boxRates R (B+1)) dual) z d := by
  have hzB := Finset.mem_Icc.mp hz
  have ha : -((B+1 : ℕ) : ℤ) ≤ z ∧ z < ((B+1 : ℕ) : ℤ) := by constructor <;> omega
  have hb : -((B+1 : ℕ) : ℤ) < z ∧ z ≤ ((B+1 : ℕ) : ℤ) := by constructor <;> omega
  have hc : -((B+1 : ℕ) : ℤ) < z+1 ∧ z+1 ≤ ((B+1 : ℕ) : ℤ) := by constructor <;> omega
  cases dual <;> cases d <;>
    simp only [activeRates,Bool.false_eq_true,ite_false,ite_true,channelRate,dualRates,boxRates,
      InLattice,hL,true_or]
  · exact (ite_eq_left ha).symm
  · exact (ite_eq_left hb).symm
  · exact (ite_eq_left hc).symm
  · exact (ite_eq_left ha).symm

/-- Actual source stabilization supplies the generic approximation premise
for every signed initial site and both parities. -/
theorem ae_active_stable (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (x : ℤ) :
    ∀ᵐ ω ∂law (activeRates R dual), ∃ B : ℕ, ∀ N ≥ B,
      finite (activeRates R dual) (box N) 0 t x ω=flow (activeRates R dual) 0 t x ω ∧
      finite (activeRates R dual) (box N) 0 t x ω ∈ box N := by
  filter_upwards [BilateralMinimalSemigroup.ae_active_good R hR hL hN dual] with ω hg
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (NaturalNonnegativeFlow.eventually_finite_eq hg 0 le_rfl t x)
  obtain ⟨C,hC⟩ := exists_interval_subset_box
    (flow (activeRates R dual) 0 t x ω) (flow (activeRates R dual) 0 t x ω)
  refine ⟨max B C,?_⟩
  intro N hN
  have he := hB N ((le_max_left _ _).trans hN)
  refine ⟨he,?_⟩
  rw [he]
  exact hC N ((le_max_right _ _).trans hN) (by simp)

/-- Whole endpoint event probabilities of actual finite reflecting cutoffs
converge to the actual source laws, including infinite tails. -/
theorem endpoint_tendsto (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : ℤ) (A : Set ℤ) :
    Tendsto (fun B : ℕ => law (activeRates (boxRates R (B+1)) dual)
      {ω | flow (activeRates (boxRates R (B+1)) dual) 0 t x ω ∈ A}) atTop
      (𝓝 (law (activeRates R dual) {ω | flow (activeRates R dual) 0 t x ω ∈ A})) :=
  FiniteRateApproximation.endpoint_tendsto (activeRates R dual)
    (fun B => activeRates (boxRates R (B+1)) dual) (channel_cutoff R hL dual)
    t ht x (ae_active_stable R hR hL hN dual t x) A

/-- Bilateral actual probability duality, without any numerical clock bound. -/
theorem probability_duality (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    law R {ω | flow R 0 t x ω ≤ y}=
      law (dualRates R) {ω | x ≤ flow (dualRates R) 0 t y ω} := by
  have hF := endpoint_tendsto R hR hL hN false t ht x (Iic y)
  have hD := endpoint_tendsto R hR hL hN true t ht y (Ici x)
  obtain ⟨N,hN⟩ := exists_interval_subset_box (min x y) (max x y)
  have he : (fun B : ℕ => law (boxRates R (B+1)) {ω | flow (boxRates R (B+1)) 0 t x ω ≤ y})
      =ᶠ[atTop] (fun B : ℕ => law (dualRates (boxRates R (B+1)))
        {ω | x ≤ flow (dualRates (boxRates R (B+1))) 0 t y ω}) := by
    filter_upwards [eventually_ge_atTop N] with B hB
    apply BilateralBoxDuality.probability_duality R hR hL (B+1) t ht x y
    · exact hN (B+2) (by omega) (Finset.mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩)
    · exact hN (B+2) (by omega) (Finset.mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩)
  exact tendsto_nhds_unique (hF.congr' he) hD

                                                                        
                                               
theorem event_eq_source_sum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : Site R.lattice) (A : Set ℤ) :
    law (activeRates R dual) {ω | flow (activeRates R dual) 0 t x.val ω ∈ A}=
      ∑' z : Site R.lattice, if z.val ∈ A then KM.transitionMass R dual t x z else 0 := by
  let μ := SiegmundFlow.transition (activeRates R dual) 0 t x.val
  have hmA : MeasurableSet A := (Set.to_countable A).measurableSet
  have h := Measure.tsum_indicator_apply_singleton μ A hmA
  rw [← (BilateralMinimalSemigroup.siteEquiv R hL).tsum_eq
    (fun z : Site R.lattice => if z.val ∈ A then KM.transitionMass R dual t x z else 0)]
  calc
    _ = μ A := (SiegmundFlow.transition_apply _ _ _ _ hmA).symm
    _ = ∑' z : ℤ, if z ∈ A then μ {z} else 0 := by simpa only [Set.indicator_apply] using h.symm
    _ = _ := by
      apply tsum_congr
      intro z
      change (if z ∈ A then μ {z} else 0)=
        if z ∈ A then KM.transitionMass R dual t x (BilateralMinimalSemigroup.siteEquiv R hL z) else 0
      by_cases hz : z ∈ A
      · simp only [ite_eq_left hz]
        have hμ : μ {z}=law (activeRates R dual) {ω | flow (activeRates R dual) 0 t x.val ω=z} := by
          simpa only [mem_singleton_iff] using
            SiegmundFlow.transition_apply (activeRates R dual) 0 t x.val (measurableSet_singleton z)
        exact hμ.trans
          (BilateralMinimalSemigroup.active_endpoint_eq_transitionMass R hR hL hN dual t ht x.val z)
      · simp only [ite_eq_right hz]

/-- Exact source Lemma2.1 on the full admissible bilateral domain. -/
theorem siegmund_duality (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.bilateral) (hN : NaturalBilateral R) : SiegmundDuality R := by
  intro t ht x y
  have hlow : (∑' z : Site R.lattice, if z ≤ y then KM.transitionMass R false t x z else 0)=
      ∑' z : Site R.lattice, if z.val ≤ y.val then KM.transitionMass R false t x z else 0 := by
    apply tsum_congr
    intro z
    by_cases hz : z ≤ y
    · have hz' : z.val ≤ y.val := hz
      rw [ite_eq_left hz,ite_eq_left hz']
    · have hz' : ¬ z.val ≤ y.val := fun h => hz h
      rw [ite_eq_right hz,ite_eq_right hz']
  have hup : (∑' z : Site R.lattice, if x.val ≤ z.val then KM.transitionMass R true t y z else 0)=
      ∑' z : Site R.lattice, if x ≤ z then KM.transitionMass R true t y z else 0 := by
    apply tsum_congr
    intro z
    by_cases hz : x ≤ z
    · have hz' : x.val ≤ z.val := hz
      rw [ite_eq_left hz,ite_eq_left hz']
    · have hz' : ¬ x.val ≤ z.val := fun h => hz h
      rw [ite_eq_right hz,ite_eq_right hz']
  have h0 : law R {ω | flow R 0 t x.val ω ≤ y.val}=
      ∑' z : Site R.lattice, if z.val ≤ y.val then KM.transitionMass R false t x z else 0 := by
    simpa only [activeRates,Bool.false_eq_true,ite_false,mem_Iic] using
      event_eq_source_sum R hR hL hN false t ht x (Iic y.val)
  have h1 : law (dualRates R) {ω | x.val ≤ flow (dualRates R) 0 t y.val ω}=
      ∑' z : Site R.lattice, if x.val ≤ z.val then KM.transitionMass R true t y z else 0 := by
    simpa only [activeRates,ite_true,mem_Ici] using
      event_eq_source_sum R hR hL hN true t ht y (Ici x.val)
  exact hlow.trans (h0.symm.trans ((probability_duality R hR hL hN t ht x.val y.val).trans (h1.trans hup)))

end KM.Graphical.BilateralSiegmundDuality
