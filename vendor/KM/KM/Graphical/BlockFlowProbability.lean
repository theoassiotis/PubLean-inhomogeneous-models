module

public import KM.Graphical.DualInfimumFDD
public import KM.BlockKernels

/-! The genuine joint flow probabilities from §2.2, displays (15) and (18).
The two flow directions use their respective integer adjoints. Intermediate
interlacing states are forced by the actual joint event and flow composition. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockFlowProbability
open InfiniteFlow NaturalProperFlow BlockKernels

abbrev BackwardMap := ℝ → ℝ → ℤ → Sample → ℤ

/-- Integer coordinates with the original row indexing. -/
def rowInt {L : Lattice} {n : ℕ} (x : Chamber L n) : Fin n → ℤ := fun i => (x.val i).val

theorem rowInt_injective {L : Lattice} {n : ℕ} : Function.Injective (@rowInt L n) := by
  intro x y h
  exact Subtype.ext (funext (fun i => Subtype.ext (congrFun h i)))

def event {p q : ℕ} (A : Rates) (B : BackwardMap) (s t : ℝ)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) : Set Sample :=
  {ω | (∀ i, flow A s t (x i) ω = x' i) ∧ ∀ j, B s t (y' j) ω = y j}

theorem event_measurable {p q : ℕ} (A : Rates) (B : BackwardMap) (s t : ℝ)
    (hB : ∀ y, Measurable (B s t y)) (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) :
    MeasurableSet (event A B s t x x' y y') := by
  unfold event
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_eq_fun (flow_measurable _ _ _ _) measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_eq_fun (hB _) measurable_const)

/-- In (15), x moves with the original flow and y uses its supremum inverse. -/
def upEvent (R : Rates) {n : ℕ} (s t : ℝ) (a b : UpState R n) : Set Sample :=
  event R (DualInfiniteFlow.dualFlow R) s t (rowInt a.x) (rowInt b.x) (rowInt a.y) (rowInt b.y)

/-- In (18), x moves with the direct dual flow and y uses its infimum inverse. -/
def sameEvent (R : Rates) {n : ℕ} (s t : ℝ) (a b : SameState R n) : Set Sample :=
  event (dualRates R) (DualInfimumInverse.backward R) s t
    (rowInt a.x) (rowInt b.x) (rowInt a.y) (rowInt b.y)

theorem upEvent_measurable (R : Rates) {n : ℕ} (s t : ℝ) (a b : UpState R n) :
    MeasurableSet (upEvent R s t a b) :=
  event_measurable _ _ _ _ (DualInfiniteFlow.dualFlow_measurable R s t) _ _ _ _

theorem sameEvent_measurable (R : Rates) {n : ℕ} (s t : ℝ) (a b : SameState R n) :
    MeasurableSet (sameEvent R s t a b) :=
  event_measurable _ _ _ _ (DualInfimumInverse.backward_measurable R s t) _ _ _ _

/-- Literal adjacent-coordinate tests for the backward row in (15). -/
theorem upEvent_iff {R : Rates} {ω : Sample} (hg : ProperGood R ω)
    {n : ℕ} (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a b : UpState R n) :
    ω ∈ upEvent R s t a b ↔
      (∀ i, flow R s t (rowInt a.x i) ω = rowInt b.x i) ∧
      ∀ j, flow R s t (rowInt a.y j) ω ≤ rowInt b.y j ∧
        rowInt b.y j < flow R s t (rowInt a.y j + 1) ω := by
  simp only [upEvent, event, mem_ofPred_eq, and_congr_right_iff]
  intro _
  apply forall_congr'
  intro j
  rw [NaturalInverseCut.order_dualFlow hg s t hs hst,
    ← not_le, NaturalInverseCut.order_dualFlow hg s t hs hst]
  omega

/-- Literal adjacent-coordinate tests for the backward row in (18). -/
theorem sameEvent_iff {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    {n : ℕ} (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a b : SameState R n) :
    ω ∈ sameEvent R s t a b ↔
      (∀ i, flow (dualRates R) s t (rowInt a.x i) ω = rowInt b.x i) ∧
      ∀ j, rowInt b.y j ≤ flow (dualRates R) s t (rowInt a.y j) ω ∧
        flow (dualRates R) s t (rowInt a.y j - 1) ω < rowInt b.y j := by
  simp only [sameEvent, event, mem_ofPred_eq, DualInfimumFDD.backward_eq_iff hg s t hs hst]

private theorem chamber_ext_int {L : Lattice} {n : ℕ} {x y : Chamber L n}
    (h : ∀ i, rowInt x i = rowInt y i) : x = y := rowInt_injective (funext h)

theorem upState_ext_int {R : Rates} {n : ℕ} {a b : UpState R n}
    (hx : ∀ i, rowInt a.x i = rowInt b.x i) (hy : ∀ i, rowInt a.y i = rowInt b.y i) : a = b := by
  have hx' := chamber_ext_int hx
  have hy' := chamber_ext_int hy
  cases a
  cases b
  congr

theorem sameState_ext_int {R : Rates} {n : ℕ} {a b : SameState R n}
    (hx : ∀ i, rowInt a.x i = rowInt b.x i) (hy : ∀ i, rowInt a.y i = rowInt b.y i) : a = b := by
  have hx' := chamber_ext_int hx
  have hy' := chamber_ext_int hy
  cases a
  cases b
  congr

instance upState_countable (R : Rates) (n : ℕ) : Countable (UpState R n) := by
  apply Function.Injective.countable (f := fun a : UpState R n => (rowInt a.x, rowInt a.y))
  intro a b he
  exact upState_ext_int (congrFun (congrArg Prod.fst he)) (congrFun (congrArg Prod.snd he))

instance sameState_countable (R : Rates) (n : ℕ) : Countable (SameState R n) := by
  apply Function.Injective.countable (f := fun a : SameState R n => (rowInt a.x, rowInt a.y))
  intro a b he
  exact sameState_ext_int (congrFun (congrArg Prod.fst he)) (congrFun (congrArg Prod.snd he))

/-- The actual upward block event forces its mixed intermediate forward-X
and backward-Y row to lie in the exact interlacing state space. -/
theorem up_intermediate {R : Rates} {ω : Sample} (hR : PositiveRates R) (hg : ProperGood R ω)
    {n : ℕ} {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) {a b : UpState R n}
    (h : ω ∈ upEvent R s t a b) : ∃ c : UpState R n,
      ω ∈ upEvent R s u a c ∧ ω ∈ upEvent R u t c b := by
  change (∀ i, flow R s t (rowInt a.x i) ω = rowInt b.x i) ∧
    (∀ j, DualInfiniteFlow.dualFlow R s t (rowInt b.y j) ω = rowInt a.y j) at h
  let X := fun i => flow R s u (rowInt a.x i) ω
  let Y := fun j => DualInfiniteFlow.dualFlow R u t (rowInt b.y j) ω
  have hfx (i : Fin (n+1)) : flow R u t (X i) ω = rowInt b.x i :=
    (NaturalNonnegativeFlow.flow_comp hg.1 hs hsu hut _).symm.trans (h.1 i)
  have hby (j : Fin n) : DualInfiniteFlow.dualFlow R s u (Y j) ω = rowInt a.y j :=
    (NaturalInverseCut.dualFlow_comp hg hs hsu hut _).symm.trans (h.2 j)
  have hx : StrictMono X := by
    intro i j hij
    by_contra hn
    have he := NaturalNonnegativeFlow.flow_monotone hg.1 u (hs.trans hsu) t (le_of_not_gt hn)
    change flow _ u t (X j) ω ≤ flow _ u t (X i) ω at he
    rw [hfx, hfx] at he
    exact not_le_of_gt (b.x.property hij) he
  have hy : StrictMono Y := by
    intro i j hij
    by_contra hn
    have he := NaturalInverseCut.dualFlow_monotone hg s u hs hsu (le_of_not_gt hn)
    dsimp only at he
    rw [hby, hby] at he
    exact not_le_of_gt (a.y.property hij) he
  have hi (i : Fin n) : X i.castSucc ≤ Y i ∧ Y i < X i.succ := by
    have hl := (NaturalInverseCut.order_dualFlow hg s u hs hsu (rowInt a.x i.castSucc) (Y i)).mpr
    have hr := (NaturalInverseCut.order_dualFlow hg s u hs hsu (rowInt a.x i.succ) (Y i)).mp
    rw [hby] at hl hr
    exact ⟨hl (a.interlaces i).1, lt_of_not_ge (fun h => not_le_of_gt (a.interlaces i).2 (hr h))⟩
  have hX (i : Fin (n+1)) : InLattice R.lattice (X i) := by
    cases hL : R.lattice with
    | bilateral => exact Or.inl rfl
    | halfLine =>
      right
      exact NaturalNonnegativeFlow.flow_nonneg hg.1 hR hL s hs u (rowInt a.x i)
        ((a.x.val i).property.resolve_left (by rw [hL]; decide))
  have hY (i : Fin n) : InLattice R.lattice (Y i) :=
    (hX i.castSucc).elim Or.inl (fun h0 => Or.inr (h0.trans (hi i).1))
  let c : UpState R n := ⟨⟨fun i => ⟨X i,hX i⟩,hx⟩, ⟨fun i => ⟨Y i,hY i⟩,hy⟩, hi⟩
  exact ⟨c,⟨fun _ => rfl,hby⟩,⟨hfx,fun _ => rfl⟩⟩

/-- The same mixed intermediate support for (18). Here the infimum inverse
forces the y-labels to stay live, even though the direct dual can be killed. -/
theorem same_intermediate {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    {n : ℕ} {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) {a b : SameState R n}
    (h : ω ∈ sameEvent R s t a b) : ∃ c : SameState R n,
      ω ∈ sameEvent R s u a c ∧ ω ∈ sameEvent R u t c b := by
  change (∀ i, flow (dualRates R) s t (rowInt a.x i) ω = rowInt b.x i) ∧
    (∀ j, DualInfimumInverse.backward R s t (rowInt b.y j) ω = rowInt a.y j) at h
  let X := fun i => flow (dualRates R) s u (rowInt a.x i) ω
  let Y := fun j => DualInfimumInverse.backward R u t (rowInt b.y j) ω
  have hfx (i : Fin n) : flow (dualRates R) u t (X i) ω = rowInt b.x i :=
    (NaturalNonnegativeFlow.flow_comp hg.1 hs hsu hut _).symm.trans (h.1 i)
  have hby (j : Fin n) : DualInfimumInverse.backward R s u (Y j) ω = rowInt a.y j :=
    (DualInfimumInverse.backward_comp hg hs hsu hut _).symm.trans (h.2 j)
  have hx : StrictMono X := by
    intro i j hij
    by_contra hn
    have he := NaturalNonnegativeFlow.flow_monotone hg.1 u (hs.trans hsu) t (le_of_not_gt hn)
    change flow _ u t (X j) ω ≤ flow _ u t (X i) ω at he
    rw [hfx, hfx] at he
    exact not_le_of_gt (b.x.property hij) he
  have hy : StrictMono Y := by
    intro i j hij
    by_contra hn
    have he := DualInfimumInverse.backward_monotone hg s u hs hsu (le_of_not_gt hn)
    dsimp only at he
    rw [hby, hby] at he
    exact not_le_of_gt (a.y.property hij) he
  have hil (i : Fin n) : Y i ≤ X i := by
    have hb : DualInfimumInverse.backward R s u (Y i) ω ≤ rowInt a.x i :=
      (hby i).trans_le (a.interlaces.1 i)
    exact (DualInfimumInverse.order_backward hg s u hs hsu _ _).mpr hb
  have hir (i j : Fin n) (hij : i.val + 1 = j.val) : X i < Y j := by
    by_contra hn
    have hb := (DualInfimumInverse.order_backward hg s u hs hsu (rowInt a.x i) (Y j)).mp (le_of_not_gt hn)
    rw [hby] at hb
    exact not_le_of_gt (a.interlaces.2 i j hij) hb
  have hY (i : Fin n) : InLattice R.lattice (Y i) := by
    cases hL : R.lattice with
    | bilateral => exact Or.inl rfl
    | halfLine =>
      right
      exact DualInfimumInverse.backward_nonnegative hg hL u t (hs.trans hsu) hut
        ((b.y.val i).property.resolve_left (by rw [hL]; decide))
  have hX (i : Fin n) : InLattice R.lattice (X i) :=
    (hY i).elim Or.inl (fun h0 => Or.inr (h0.trans (hil i)))
  let c : SameState R n := ⟨⟨fun i => ⟨X i,hX i⟩,hx⟩, ⟨fun i => ⟨Y i,hY i⟩,hy⟩, hil, hir⟩
  exact ⟨c,⟨fun _ => rfl,hby⟩,⟨hfx,fun _ => rfl⟩⟩

#print axioms upEvent_iff
#print axioms sameEvent_iff
#print axioms up_intermediate
#print axioms same_intermediate
end KM.Graphical.BlockFlowProbability
