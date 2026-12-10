module

public import KM.Graphical.BlockFlowProbabilityMarginals
public import KM.Graphical.CoalescingCDFWeak
public import KM.Graphical.SharedKMCoupling

/-! Ordered backward y-atoms in (15) and (18). The opposite joint ray
probabilities follow by adjunction, cumulative Siegmund duality, and
transposing the weakly ordered CDF determinants. Finite rectangle differences
then give the exact opposite-parity Karlin–McGregor masses. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockFlowProbability
open InfiniteFlow NaturalProperFlow BlockKernels
universe u

private def cylinder {ι Ω : Type*} (s : Finset ι) (P : ι → Set Ω) : Set Ω :=
  ⋂ i ∈ (s : Set ι), P i

private theorem cylinder_measurable {ι Ω : Type*} [MeasurableSpace Ω] [Countable ι]
    (s : Finset ι) (P : ι → Set Ω) (hp : ∀ i, MeasurableSet (P i)) :
    MeasurableSet (cylinder s P) := MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hp i

private theorem cylinder_insert {ι Ω : Type*} [DecidableEq ι]
    (a : ι) (s : Finset ι) (P : ι → Set Ω) :
    cylinder (insert a s) P = P a ∩ cylinder s P := by
  simp only [cylinder, Finset.coe_insert, Set.biInter_insert]

/-- A box of differences of rays is determined by the masses of all
rectangles obtained by choosing one of the two rays in each coordinate. -/
private theorem cylinder_sdiff_mass {ι Ω Ξ : Type*} [DecidableEq ι] [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) (ν : Measure Ξ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Finset ι)
    (U V : ι → Set Ω) (W Z : ι → Set Ξ)
    (hUm : ∀ i, MeasurableSet (U i)) (hVm : ∀ i, MeasurableSet (V i))
    (hWm : ∀ i, MeasurableSet (W i)) (hZm : ∀ i, MeasurableSet (Z i))
    (hUV : ∀ i, V i ⊆ U i) (hWZ : ∀ i, Z i ⊆ W i)
    (P : Set Ω) (Q : Set Ξ) (hPm : MeasurableSet P) (hQm : MeasurableSet Q)
    (heq : ∀ e : ι → Bool,
      μ (P ∩ cylinder s (fun i => if e i then V i else U i)) =
        ν (Q ∩ cylinder s (fun i => if e i then Z i else W i))) :
    μ (P ∩ cylinder s (fun i => U i \ V i)) = ν (Q ∩ cylinder s (fun i => W i \ Z i)) := by
  induction s using Finset.induction_on generalizing P Q with
  | empty => simpa only [cylinder, Finset.coe_empty, Set.biInter_empty, inter_univ] using heq (fun _ => false)
  | @insert a s ha ih =>
    have hch (e : ι → Bool) (v : Bool) (U V : ι → Set Ω) :
        cylinder s (fun i => if (Function.update e a v) i then V i else U i) =
          cylinder s (fun i => if e i then V i else U i) := by
      ext ω
      simp only [cylinder, mem_iInter, Finset.mem_coe]
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Function.update_of_ne hia]
    have hch' (e : ι → Bool) (v : Bool) (W Z : ι → Set Ξ) :
        cylinder s (fun i => if (Function.update e a v) i then Z i else W i) =
          cylinder s (fun i => if e i then Z i else W i) := by
      ext ω
      simp only [cylinder, mem_iInter, Finset.mem_coe]
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Function.update_of_ne hia]
    have hbase := ih (P ∩ U a) (Q ∩ W a) (hPm.inter (hUm a)) (hQm.inter (hWm a)) (by
      intro e
      have h := heq (Function.update e a false)
      simpa only [cylinder_insert, Function.update_self, Bool.false_eq_true, ite_false, hch, hch',
        ← inter_assoc] using h)
    have hsub := ih (P ∩ V a) (Q ∩ Z a) (hPm.inter (hVm a)) (hQm.inter (hZm a)) (by
      intro e
      have h := heq (Function.update e a true)
      simpa only [cylinder_insert, Function.update_self, ite_true, hch, hch', ← inter_assoc] using h)
    let C := cylinder s (fun i => U i \ V i)
    let D := cylinder s (fun i => W i \ Z i)
    have hp : P ∩ ((U a \ V a) ∩ C) = ((P ∩ U a) ∩ C) \ ((P ∩ V a) ∩ C) := by
      ext ω
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    have hq : Q ∩ ((W a \ Z a) ∩ D) = ((Q ∩ W a) ∩ D) \ ((Q ∩ Z a) ∩ D) := by
      ext ω
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    have hmC : MeasurableSet C := cylinder_measurable s _ (fun i => MeasurableSet.diff (hUm i) (hVm i))
    have hmD : MeasurableSet D := cylinder_measurable s _ (fun i => MeasurableSet.diff (hWm i) (hZm i))
    rw [cylinder_insert, cylinder_insert]
    change μ (P ∩ ((U a \ V a) ∩ C)) = ν (Q ∩ ((W a \ Z a) ∩ D))
    rw [hp, hq, measure_sdiff (inter_subset_inter (inter_subset_inter_right _ (hUV a)) subset_rfl)
      ((hPm.inter (hVm a)).inter hmC).nullMeasurableSet (measure_ne_top μ _),
      measure_sdiff (inter_subset_inter (inter_subset_inter_right _ (hWZ a)) subset_rfl)
      ((hQm.inter (hZm a)).inter hmD).nullMeasurableSet (measure_ne_top ν _), hbase, hsub]

private theorem cumulative_duality (R : Rates) (hA : AdmissibleRates R)
    (t : ℝ≥0) (x y : ℤ) (hx : InLattice R.lattice x) :
    cumulativeInt R false false t x y = cumulativeInt R true true t y x := by
  by_cases hy : InLattice R.lattice y
  · have hg : SiegmundDuality R := by
      cases hL : R.lattice with
      | halfLine => exact NaturalSiegmundDuality.siegmund_duality R hA.1 hL (by simpa only [hL] using hA.2)
      | bilateral => exact BilateralSiegmundDuality.siegmund_duality R hA.1 hL (by simpa only [hL] using hA.2)
    have he := congrArg ENNReal.toReal (hg (t : ℝ) t.2 ⟨x,hx⟩ ⟨y,hy⟩)
    change (cumulativeMass R false false t ⟨x,hx⟩ y).toReal =
      (cumulativeMass R true true t ⟨y,hy⟩ x).toReal at he
    simpa only [cumulativeInt, dite_eq_left hx, dite_eq_left hy] using he
  · rw [CoalescingCDFWeak.cumulativeInt_lower_offLive R false t x y hy]
    simp only [cumulativeInt, dite_eq_right hy]

/-- Joint upper rays of the original-flow supremum inverse equal those of
the direct dual row, for every weakly ordered live threshold row. -/
theorem upBackward_upper (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y' : Chamber R.lattice n) (z : Fin n → ℤ) (hz : Monotone z)
    (hlive : ∀ i, InLattice R.lattice (z i)) :
    law R {ω | ∀ i, z i ≤ DualInfiniteFlow.dualFlow R 0 t (rowInt y' i) ω} =
      law (dualRates R) {ω | ∀ i, z i ≤ flow (dualRates R) 0 t (rowInt y' i) ω} := by
  have hy' : Monotone (rowInt y') := y'.property.monotone
  have ha : {ω | ∀ i, z i ≤ DualInfiniteFlow.dualFlow R 0 t (rowInt y' i) ω} =ᵐ[law R]
      {ω | ∀ i, flow R 0 t (z i) ω ≤ rowInt y' i} := by
    filter_upwards [ae_admissible_properGood R hA] with ω hg
    exact propext (forall_congr' (fun i => (NaturalInverseCut.order_dualFlow hg 0 t le_rfl t.2 _ _).symm))
  rw [measure_congr ha]
  have h := (CoalescingCDFWeak.lower_weak R hA z (rowInt y') hz hy' hlive t).trans
    (Eq.trans ?_ (CoalescingCDFWeak.upper_weak R hA (rowInt y') z hy' hz hlive t).symm)
  · exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  · rw [← Matrix.det_transpose]
    congr 1
    ext i j
    exact congrArg (fun a : ℝ => a - (if j < i then 1 else 0)) (cumulative_duality R hA t (z j) (rowInt y' i) (hlive j))

/-- Joint lower rays of the dual-flow infimum inverse equal those of the
direct original row. The predecessor threshold can be below the wall. -/
theorem sameBackward_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y' : Chamber R.lattice n) (z : Fin n → ℤ) (hz : Monotone z) :
    law (dualRates R) {ω | ∀ i, DualInfimumInverse.backward R 0 t (rowInt y' i) ω ≤ z i} =
      law R {ω | ∀ i, flow R 0 t (rowInt y' i) ω ≤ z i} := by
  have hy' : Monotone (rowInt y') := y'.property.monotone
  have hy'l (i : Fin n) : InLattice R.lattice (rowInt y' i) := (y'.val i).property
  have ha : {ω | ∀ i, DualInfimumInverse.backward R 0 t (rowInt y' i) ω ≤ z i} =ᵐ[law (dualRates R)]
      {ω | ∀ i, rowInt y' i ≤ flow (dualRates R) 0 t (z i) ω} := by
    filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    exact propext (forall_congr' (fun i => (DualInfimumInverse.order_backward hg 0 t le_rfl t.2 _ _).symm))
  rw [measure_congr ha]
  have h := (CoalescingCDFWeak.upper_weak R hA z (rowInt y') hz hy' hy'l t).trans
    (Eq.trans ?_ (CoalescingCDFWeak.lower_weak R hA (rowInt y') z hy' hz hy'l t).symm)
  · exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  · rw [← Matrix.det_transpose]
    congr 1
    ext i j
    exact congrArg (fun a : ℝ => a - (if i < j then 1 else 0)) (cumulative_duality R hA t (rowInt y' i) (z j) (hy'l i)).symm

private def shiftThreshold {ι : Type*} (upper : Bool) (y : ι → ℤ) (e : ι → Bool) (i : ι) : ℤ :=
  y i + if e i then (if upper then 1 else -1) else 0

private theorem shiftThreshold_monotone {ι : Type*} [LinearOrder ι] (upper : Bool)
    (y : ι → ℤ) (hy : StrictMono y) (e : ι → Bool) :
    Monotone (shiftThreshold upper y e) := by
  intro i j hij
  obtain rfl | h := hij.eq_or_lt
  · exact le_rfl
  have hlt := hy h
  cases upper <;> cases hi : e i <;> cases hj : e j <;> simp [shiftThreshold, hi, hj] <;> omega

private def ray {Ω ι : Type*} (upper : Bool) (F : Ω → ι → ℤ) (i : ι) (z : ℤ) : Set Ω :=
  {ω | if upper then z ≤ F ω i else F ω i ≤ z}

private theorem ray_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    (upper : Bool) (F : Ω → ι → ℤ) (i : ι) (z : ℤ) (hF : Measurable (fun ω => F ω i)) :
    MeasurableSet (ray upper F i z) := by
  cases upper
  · exact measurableSet_le hF measurable_const
  · exact measurableSet_le measurable_const hF

private theorem atom_eq_of_rays {ι : Type*} {Ω Ξ : Type u} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) (ν : Measure Ξ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (upper : Bool) (F : Ω → ι → ℤ) (G : Ξ → ι → ℤ)
    (hF : ∀ i, Measurable (fun ω => F ω i)) (hG : ∀ i, Measurable (fun ξ => G ξ i)) (y : ι → ℤ)
    (hrays : ∀ e : ι → Bool,
      μ {ω | ∀ i, if upper then shiftThreshold upper y e i ≤ F ω i
        else F ω i ≤ shiftThreshold upper y e i} =
      ν {ξ | ∀ i, if upper then shiftThreshold upper y e i ≤ G ξ i
        else G ξ i ≤ shiftThreshold upper y e i}) :
    μ {ω | ∀ i, F ω i = y i} = ν {ξ | ∀ i, G ξ i = y i} := by
  let d : ℤ := if upper then 1 else -1
  have hsubset {A : Type u} (H : A → ι → ℤ) (i : ι) :
      ray upper H i (y i + d) ⊆ ray upper H i (y i) := by
    intro ω h
    cases upper <;> simp [ray, d] at h ⊢ <;> omega
  have hatom {A : Type u} (H : A → ι → ℤ) :
      cylinder Finset.univ (fun i => ray upper H i (y i) \ ray upper H i (y i+d)) =
        {ω | ∀ i, H ω i = y i} := by
    ext ω
    simp only [cylinder, mem_iInter, Finset.mem_coe, Finset.mem_univ, true_implies, Set.mem_sdiff, ray, mem_ofPred_eq]
    apply forall_congr'
    intro i
    cases upper <;> simp [d] <;> omega
  have hbox {A : Type u} (H : A → ι → ℤ) (e : ι → Bool) :
      cylinder Finset.univ (fun i => if e i then ray upper H i (y i+d) else ray upper H i (y i)) =
        {ω | ∀ i, if upper then shiftThreshold upper y e i ≤ H ω i
          else H ω i ≤ shiftThreshold upper y e i} := by
    ext ω
    simp only [cylinder, mem_iInter, Finset.mem_coe, Finset.mem_univ, true_implies, mem_ofPred_eq]
    apply forall_congr'
    intro i
    cases hi : e i <;> simp [hi, d, shiftThreshold, ray]
  have he := cylinder_sdiff_mass μ ν Finset.univ
    (fun i => ray upper F i (y i)) (fun i => ray upper F i (y i+d))
    (fun i => ray upper G i (y i)) (fun i => ray upper G i (y i+d))
    (fun i => ray_measurable upper F i _ (hF i)) (fun i => ray_measurable upper F i _ (hF i))
    (fun i => ray_measurable upper G i _ (hG i)) (fun i => ray_measurable upper G i _ (hG i))
    (hsubset F) (hsubset G) univ univ MeasurableSet.univ MeasurableSet.univ
    (fun e => by rw [univ_inter, univ_inter, hbox F, hbox G]; exact hrays e)
  simpa only [univ_inter, hatom] using he

/-- The backward SUP row of (15) has the opposite direct flow's mass at
every ordered strictly increasing live endpoint row. -/
theorem upYEvent_eq_direct_atom (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y y' : Chamber R.lattice n) :
    law R (upYEvent R 0 t y y') =
      law (dualRates R) {ω | ∀ i, flow (dualRates R) 0 t (rowInt y' i) ω = rowInt y i} := by
  apply atom_eq_of_rays (law R) (law (dualRates R)) true
    (fun ω i => DualInfiniteFlow.dualFlow R 0 t (rowInt y' i) ω)
    (fun ω i => flow (dualRates R) 0 t (rowInt y' i) ω)
    (fun i => DualInfiniteFlow.dualFlow_measurable R 0 t (rowInt y' i))
    (fun i => flow_measurable (dualRates R) 0 t (rowInt y' i)) (rowInt y)
  intro e
  exact upBackward_upper R hA t y' _ (shiftThreshold_monotone true _ y.property e) fun i => by
    have h := (y.val i).property
    exact h.elim Or.inl (fun h0 => Or.inr (by
      change 0 ≤ rowInt y i at h0
      cases hi : e i <;> simp [shiftThreshold, hi] <;> omega))

/-- The backward INF row of (18) has the opposite direct flow's mass at
every ordered strictly increasing live endpoint row. -/
theorem sameYEvent_eq_direct_atom (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y y' : Chamber R.lattice n) :
    law (dualRates R) (sameYEvent R 0 t y y') =
      law R {ω | ∀ i, flow R 0 t (rowInt y' i) ω = rowInt y i} := by
  apply atom_eq_of_rays (law (dualRates R)) (law R) false
    (fun ω i => DualInfimumInverse.backward R 0 t (rowInt y' i) ω)
    (fun ω i => flow R 0 t (rowInt y' i) ω)
    (fun i => DualInfimumInverse.backward_measurable R 0 t (rowInt y' i))
    (fun i => flow_measurable R 0 t (rowInt y' i)) (rowInt y)
  intro e
  exact sameBackward_lower R hA t y' _ (shiftThreshold_monotone false _ y.property e)

theorem upYEvent_eq_kmDet (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y y' : Chamber R.lattice n) :
    law R (upYEvent R 0 t y y') = ENNReal.ofReal (kmDet R true t y' y) := by
  rw [upYEvent_eq_direct_atom R hA t y y']
  simpa only [show activeRates R true = dualRates R from rfl, funext_iff,
    UnboundedKilledPaths.chamberIntegers, rowInt] using
    SharedKMCoupling.endpoint_eq_kmDet R hA true y' y t t.2

theorem sameYEvent_eq_kmDet (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y y' : Chamber R.lattice n) :
    law (dualRates R) (sameYEvent R 0 t y y') = ENNReal.ofReal (kmDet R false t y' y) := by
  rw [sameYEvent_eq_direct_atom R hA t y y']
  simpa only [show activeRates R false = R from rfl, funext_iff,
    UnboundedKilledPaths.chamberIntegers, rowInt] using
    SharedKMCoupling.endpoint_eq_kmDet R hA false y' y t t.2

#print axioms upBackward_upper
#print axioms sameBackward_lower
#print axioms upYEvent_eq_kmDet
#print axioms sameYEvent_eq_kmDet
end KM.Graphical.BlockFlowProbability
