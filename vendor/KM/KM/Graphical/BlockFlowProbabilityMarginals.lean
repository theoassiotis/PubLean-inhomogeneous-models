module

public import KM.Graphical.BlockFlowProbabilitySemigroup

/-! Projection of the actual joint flow kernels onto the y-level. The
ordered backward atom partitions into terminal x-rows in its exact fiber.
This retains the lower bound at the half-line wall in both parities. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockFlowProbability
open InfiniteFlow NaturalProperFlow BlockKernels

/-- Backward y-atom for the upward joint kernel. -/
def upYEvent (R : Rates) {n : ℕ} (s t : ℝ) (y y' : Chamber R.lattice n) : Set Sample :=
  {ω | ∀ i, DualInfiniteFlow.dualFlow R s t (rowInt y' i) ω = rowInt y i}

/-- Backward y-atom for the same-level joint kernel. -/
def sameYEvent (R : Rates) {n : ℕ} (s t : ℝ) (y y' : Chamber R.lattice n) : Set Sample :=
  {ω | ∀ i, DualInfimumInverse.backward R s t (rowInt y' i) ω = rowInt y i}

/-- Under the upward backward y-atom, the actual forward endpoint x-row
interlaces the specified terminal y-row. -/
theorem up_y_event_has_joint {R : Rates} {ω : Sample} (hR : PositiveRates R) (hg : ProperGood R ω)
    {n : ℕ} (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : UpState R n) (y' : Chamber R.lattice n)
    (hy : ω ∈ upYEvent R s t a.y y') : ∃ b : {b : UpState R n // b.y = y'}, ω ∈ upEvent R s t a b.val := by
  let X := fun i => flow R s t (rowInt a.x i) ω
  have hi (i : Fin n) : X i.castSucc ≤ rowInt y' i ∧ rowInt y' i < X i.succ := by
    have hl := (NaturalInverseCut.order_dualFlow hg s t hs hst (rowInt a.x i.castSucc) (rowInt y' i)).mpr
    have hr := (NaturalInverseCut.order_dualFlow hg s t hs hst (rowInt a.x i.succ) (rowInt y' i)).mp
    rw [hy i] at hl hr
    exact ⟨hl (a.interlaces i).1, lt_of_not_ge (fun h => not_le_of_gt (a.interlaces i).2 (hr h))⟩
  have hx : StrictMono X := Fin.strictMono_iff_lt_succ.mpr fun i => (hi i).1.trans_lt (hi i).2
  have hX (i : Fin (n+1)) : InLattice R.lattice (X i) := by
    cases hL : R.lattice with
    | bilateral => exact Or.inl rfl
    | halfLine =>
      right
      exact NaturalNonnegativeFlow.flow_nonneg hg.1 hR hL s hs t (rowInt a.x i)
        ((a.x.val i).property.resolve_left (by rw [hL]; decide))
  let b : UpState R n := ⟨⟨fun i => ⟨X i,hX i⟩,hx⟩,y',hi⟩
  exact ⟨⟨b,rfl⟩,⟨fun _ => rfl, hy⟩⟩

/-- The same-level backward y-atom also determines a unique live forward
row. In particular it excludes all half-line direct-dual cemetery values. -/
theorem same_y_event_has_joint {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    {n : ℕ} (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : SameState R n) (y' : Chamber R.lattice n)
    (hy : ω ∈ sameYEvent R s t a.y y') :
    ∃ b : {b : SameState R n // b.y = y'}, ω ∈ sameEvent R s t a b.val := by
  let X := fun i => flow (dualRates R) s t (rowInt a.x i) ω
  have hl (i : Fin n) : rowInt y' i ≤ X i := by
    have h := (DualInfimumInverse.order_backward hg s t hs hst (rowInt a.x i) (rowInt y' i)).mpr
    rw [hy i] at h
    exact h (a.interlaces.1 i)
  have hr (i j : Fin n) (hij : i.val + 1 = j.val) : X i < rowInt y' j := by
    have h := (DualInfimumInverse.order_backward hg s t hs hst (rowInt a.x i) (rowInt y' j)).mp
    rw [hy j] at h
    exact lt_of_not_ge (fun he => not_le_of_gt (a.interlaces.2 i j hij) (h he))
  have hx : StrictMono X := by
    intro i j hij
    let k : Fin n := ⟨i.val+1, (Nat.succ_le_of_lt hij).trans_lt j.isLt⟩
    have hkj : k ≤ j := Nat.succ_le_of_lt hij
    have hy : rowInt y' k ≤ rowInt y' j := y'.property.monotone hkj
    exact (hr i k rfl).trans_le (hy.trans (hl j))
  have hX (i : Fin n) : InLattice R.lattice (X i) :=
    (y'.val i).property.elim Or.inl (fun h0 => Or.inr (h0.trans (hl i)))
  let b : SameState R n := ⟨⟨fun i => ⟨X i,hX i⟩,hx⟩,y',hl,hr⟩
  exact ⟨⟨b,rfl⟩,⟨fun _ => rfl, hy⟩⟩

/-- Actual marginal event mass for the y-level in (15). -/
theorem upEvent_y_marginal (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : UpState R n) (y' : Chamber R.lattice n) :
    (∑' b : {b : UpState R n // b.y = y'}, law R (upEvent R s t a b.val)) =
      law R (upYEvent R s t a.y y') := by
  let C := fun b : {b : UpState R n // b.y = y'} => upEvent R s t a b.val
  have hd : Pairwise (fun b c => Disjoint (C b) (C c)) := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    intro ω hb hc
    apply hbc
    apply Subtype.ext
    exact upState_ext_int (fun i => (hb.1 i).symm.trans (hc.1 i))
      (fun i => congrArg (fun y => rowInt y i) (b.property.trans c.property.symm))
  have he : upYEvent R s t a.y y' =ᵐ[law R] ⋃ b, C b := by
    filter_upwards [ae_admissible_properGood R hA] with ω hg
    apply propext
    constructor
    · intro h
      exact mem_iUnion.mpr (up_y_event_has_joint hA.1 hg s t hs hst a y' h)
    · intro h
      obtain ⟨b,hb⟩ := mem_iUnion.mp h
      intro i
      exact (congrArg (fun y => DualInfiniteFlow.dualFlow R s t (rowInt y i) ω)
        b.property.symm).trans (hb.2 i)
  rw [measure_congr he, measure_iUnion hd (fun b => upEvent_measurable R s t a b.val)]

/-- Actual marginal event mass for the y-level in (18). -/
theorem sameEvent_y_marginal (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : SameState R n) (y' : Chamber R.lattice n) :
    (∑' b : {b : SameState R n // b.y = y'}, law (dualRates R) (sameEvent R s t a b.val)) =
      law (dualRates R) (sameYEvent R s t a.y y') := by
  let C := fun b : {b : SameState R n // b.y = y'} => sameEvent R s t a b.val
  have hd : Pairwise (fun b c => Disjoint (C b) (C c)) := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    intro ω hb hc
    apply hbc
    apply Subtype.ext
    exact sameState_ext_int (fun i => (hb.1 i).symm.trans (hc.1 i))
      (fun i => congrArg (fun y => rowInt y i) (b.property.trans c.property.symm))
  have he : sameYEvent R s t a.y y' =ᵐ[law (dualRates R)] ⋃ b, C b := by
    filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    apply propext
    constructor
    · intro h
      exact mem_iUnion.mpr (same_y_event_has_joint hg s t hs hst a y' h)
    · intro h
      obtain ⟨b,hb⟩ := mem_iUnion.mp h
      intro i
      exact (congrArg (fun y => DualInfimumInverse.backward R s t (rowInt y i) ω)
        b.property.symm).trans (hb.2 i)
  rw [measure_congr he, measure_iUnion hd (fun b => sameEvent_measurable R s t a b.val)]

/-- Weighted y-projection for the actual kernel in (15). -/
theorem upJointMass_y_marginal (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : UpState R n) (y' : Chamber R.lattice n) :
    (∑' b : {b : UpState R n // b.y = y'}, upJointMass R s t a b.val) =
      ENNReal.ofReal ((∏ j, dualWeight R (rowInt y' j)) / upWeight R a) *
        law R (upYEvent R s t a.y y') := by
  rw [← upEvent_y_marginal R hA s t hs hst a y', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  rw [upJointMass, upWeight, b.property]

/-- Weighted y-projection for the actual kernel in (18). -/
theorem sameJointMass_y_marginal (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : SameState R n) (y' : Chamber R.lattice n) :
    (∑' b : {b : SameState R n // b.y = y'}, sameJointMass R s t a b.val) =
      ENNReal.ofReal ((∏ j, weight R (rowInt y' j)) / sameWeight R a) *
        law (dualRates R) (sameYEvent R s t a.y y') := by
  rw [← sameEvent_y_marginal R hA s t hs hst a y', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  rw [sameJointMass, sameWeight, b.property]

/-- Total row mass of (15) as the exact weighted backward y-atom sum. -/
theorem upJointMass_row (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : UpState R n) :
    (∑' b, upJointMass R s t a b) = ∑' y' : Chamber R.lattice n,
      ENNReal.ofReal ((∏ j, dualWeight R (rowInt y' j)) / upWeight R a) *
        law R (upYEvent R s t a.y y') := by
  rw [← (Equiv.sigmaFiberEquiv (fun b : UpState R n => b.y)).tsum_eq]
  change (∑' p : (y' : Chamber R.lattice n) × {b : UpState R n // b.y = y'},
    upJointMass R s t a p.2.val) = _
  exact (ENNReal.tsum_sigma (β := fun y' : Chamber R.lattice n => {b : UpState R n // b.y = y'})
    (fun _ b => upJointMass R s t a b.val)).trans (tsum_congr (upJointMass_y_marginal R hA s t hs hst a))

/-- Total row mass of (18) as the exact weighted backward y-atom sum. -/
theorem sameJointMass_row (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : SameState R n) :
    (∑' b, sameJointMass R s t a b) = ∑' y' : Chamber R.lattice n,
      ENNReal.ofReal ((∏ j, weight R (rowInt y' j)) / sameWeight R a) *
        law (dualRates R) (sameYEvent R s t a.y y') := by
  rw [← (Equiv.sigmaFiberEquiv (fun b : SameState R n => b.y)).tsum_eq]
  change (∑' p : (y' : Chamber R.lattice n) × {b : SameState R n // b.y = y'},
    sameJointMass R s t a p.2.val) = _
  exact (ENNReal.tsum_sigma (β := fun y' : Chamber R.lattice n => {b : SameState R n // b.y = y'})
    (fun _ b => sameJointMass R s t a b.val)).trans (tsum_congr (sameJointMass_y_marginal R hA s t hs hst a))

#print axioms upEvent_y_marginal
#print axioms sameEvent_y_marginal
#print axioms upJointMass_row
#print axioms sameJointMass_row
end KM.Graphical.BlockFlowProbability
