module

public import KM.Graphical.BlockFlowProbabilitySemigroup
public import KM.Graphical.SharedKMCoupling

/-! The actual backward endpoints identify the initial y-row in each joint
event, so summing the source link weights gives the upper-row projection
identity of Proposition 2.13. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockFlowLinkIntertwining
open InfiniteFlow BlockKernels BlockFlowProbability NaturalProperFlow

abbrev UpFiber {R : Rates} {n : ℕ} (x : Chamber R.lattice (n+1)) :=
  {y : Chamber R.lattice n // InterlacesUp y x}
abbrev SameFiber {R : Rates} {n : ℕ} (x : Chamber R.lattice n) :=
  {y : Chamber R.lattice n // InterlacesSame y x}

def upPair {R : Rates} {n : ℕ} (x : Chamber R.lattice (n+1)) (y : UpFiber x) :
    UpState R n := ⟨x,y.val,y.property⟩

def samePair {R : Rates} {n : ℕ} (x : Chamber R.lattice n) (y : SameFiber x) :
    SameState R n := ⟨x,y.val,y.property⟩

theorem up_source_exists {R : Rates} {ω : Sample} (hω : ProperGood R ω)
    {n : ℕ} (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Chamber R.lattice (n+1)) (b : UpState R n)
    (h : ∀ i, flow R s t (rowInt x i) ω = rowInt b.x i) :
    ∃ y : UpFiber x, ω ∈ upEvent R s t (upPair x y) b := by
  let Y := fun j => DualInfiniteFlow.dualFlow R s t (rowInt b.y j) ω
  have hI (i : Fin n) : rowInt x i.castSucc ≤ Y i ∧ Y i < rowInt x i.succ := by
    have hL := NaturalInverseCut.order_dualFlow hω s t hs hst
      (rowInt x i.castSucc) (rowInt b.y i)
    have hU := NaturalInverseCut.order_dualFlow hω s t hs hst
      (rowInt x i.succ) (rowInt b.y i)
    refine ⟨hL.mp ((h i.castSucc).trans_le (b.interlaces i).1), lt_of_not_ge ?_⟩
    intro hn
    exact not_le_of_gt (b.interlaces i).2 ((h i.succ).symm.trans_le (hU.mpr hn))
  have hY (i : Fin n) : InLattice R.lattice (Y i) :=
    (x.val i.castSucc).property.imp_right (fun hx => hx.trans (hI i).1)
  have hmono : StrictMono Y := by
    intro i j hij
    have hrow : rowInt x i.succ ≤ rowInt x j.castSucc :=
      x.property.monotone (show i.succ ≤ j.castSucc from hij)
    exact (hI i).2.trans_le (hrow.trans (hI j).1)
  let z : Chamber R.lattice n := ⟨fun i => ⟨Y i, hY i⟩, hmono⟩
  have hz : InterlacesUp z x := hI
  exact ⟨⟨z,hz⟩,h,fun _ => rfl⟩

theorem same_source_exists {R : Rates} {ω : Sample} (hω : ProperGood (dualRates R) ω)
    {n : ℕ} (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Chamber R.lattice n) (b : SameState R n)
    (h : ∀ i, flow (dualRates R) s t (rowInt x i) ω = rowInt b.x i) :
    ∃ y : SameFiber x, ω ∈ sameEvent R s t (samePair x y) b := by
  let Y := fun i => DualInfimumInverse.backward R s t (rowInt b.y i) ω
  have hI (i : Fin n) : Y i ≤ rowInt x i :=
    (DualInfimumInverse.order_backward hω s t hs hst _ _).mp (by
      rw [h i]
      exact b.interlaces.1 i)
  have hJ (i j : Fin n) (hij : i.val + 1 = j.val) : rowInt x i < Y j := by
    apply lt_of_not_ge
    intro hn
    have hb := (DualInfimumInverse.order_backward hω s t hs hst _ _).mpr hn
    rw [h i] at hb
    exact not_le_of_gt (b.interlaces.2 i j hij) hb
  have hY (i : Fin n) : InLattice R.lattice (Y i) := by
    by_cases hL : R.lattice = .halfLine
    · right
      exact DualInfimumInverse.backward_nonnegative hω hL s t hs hst
        ((b.y.val i).property.resolve_left (by simp [hL]))
    · left
      cases e : R.lattice <;> simp_all
  have hmono : StrictMono Y := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact (hI i.castSucc).trans_lt (hJ i.castSucc i.succ rfl)
  let z : Chamber R.lattice n := ⟨fun i => ⟨Y i,hY i⟩,hmono⟩
  have hz : InterlacesSame z x := ⟨hI,hJ⟩
  exact ⟨⟨z,hz⟩,h,fun _ => rfl⟩

theorem up_event_sourceFiber (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (hst : s ≤ t)
    (x : Chamber R.lattice (n+1)) (b : UpState R n) :
    (∑' y : UpFiber x, law R (upEvent R s t (upPair x y) b)) =
      law R {ω | ∀ i, flow R s t (rowInt x i) ω = rowInt b.x i} := by
  have hd : Pairwise (fun y y' : UpFiber x =>
      Disjoint (upEvent R s t (upPair x y) b) (upEvent R s t (upPair x y') b)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro ω hy hz
    have he : rowInt y.val = rowInt z.val :=
      funext fun i => (hy.2 i).symm.trans (hz.2 i)
    exact hyz (Subtype.ext (rowInt_injective he))
  rw [← measure_iUnion hd (fun _ => upEvent_measurable _ _ _ _ _)]
  apply measure_congr
  filter_upwards [ae_admissible_properGood R hA] with ω hω
  apply propext
  rw [mem_iUnion]
  exact ⟨fun ⟨_,hy⟩ => hy.1,
    fun h => up_source_exists hω s t s.2 (by exact_mod_cast hst) x b h⟩

theorem same_event_sourceFiber (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (hst : s ≤ t)
    (x : Chamber R.lattice n) (b : SameState R n) :
    (∑' y : SameFiber x, law (dualRates R) (sameEvent R s t (samePair x y) b)) =
      law (dualRates R) {ω | ∀ i, flow (dualRates R) s t (rowInt x i) ω = rowInt b.x i} := by
  have hd : Pairwise (fun y y' : SameFiber x =>
      Disjoint (sameEvent R s t (samePair x y) b) (sameEvent R s t (samePair x y') b)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro ω hy hz
    have he : rowInt y.val = rowInt z.val :=
      funext fun i => (hy.2 i).symm.trans (hz.2 i)
    exact hyz (Subtype.ext (rowInt_injective he))
  rw [← measure_iUnion hd (fun _ => sameEvent_measurable _ _ _ _ _)]
  apply measure_congr
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hω
  apply propext
  rw [mem_iUnion]
  exact ⟨fun ⟨_,hy⟩ => hy.1,
    fun h => same_source_exists hω s t s.2 (by exact_mod_cast hst) x b h⟩

theorem mul_weight_ratio (a b : ℝ) (ha : 0 < a) :
    ENNReal.ofReal a * ENNReal.ofReal (b/a) = ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_mul ha.le, ← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne']

/-- Proposition 2.13, upward direction, with the literal initial link fiber
and its dual symmetrizing weights. -/
theorem proposition213_up (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (x : Chamber R.lattice (n+1)) (b : UpState R n) :
    (∑' y : UpFiber x, ENNReal.ofReal (linkUp R x y.val) *
        upJointMass R 0 t (upPair x y) b) =
      ENNReal.ofReal (kmDet R false t x b.x) * ENNReal.ofReal (linkUp R b.x b.y) := by
  classical
  have hy (y : UpFiber x) : linkUp R x y.val = upWeight R (upPair x y) := by
    simp [linkUp, y.property, upWeight, upPair, rowInt]
  have hb : linkUp R b.x b.y = upWeight R b := by simp [linkUp, b.interlaces, upWeight, rowInt]
  simp_rw [hy, upJointMass, ← mul_assoc, mul_weight_ratio _ _ (upWeight_pos R hA.1 _)]
  have hs := up_event_sourceFiber R hA 0 t zero_le x b
  simp only [NNReal.coe_zero] at hs
  rw [ENNReal.tsum_mul_left, hs, hb]
  have he : {ω | ∀ i, flow R 0 t (rowInt x i) ω = rowInt b.x i} =
      {ω | (fun i => flow (activeRates R false) 0 t
        (UnboundedKilledPaths.chamberIntegers x i) ω) = UnboundedKilledPaths.chamberIntegers b.x} := by
    ext ω
    exact funext_iff.symm
  rw [he, show law R = law (activeRates R false) from rfl,
    SharedKMCoupling.endpoint_eq_kmDet R hA false x b.x t t.2]
  ac_rfl

/-- Proposition 2.13, same-size direction with the original rate weights. -/
theorem proposition213_same (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (x : Chamber R.lattice n) (b : SameState R n) :
    (∑' y : SameFiber x, ENNReal.ofReal (linkSame R x y.val) *
        sameJointMass R 0 t (samePair x y) b) =
      ENNReal.ofReal (kmDet R true t x b.x) * ENNReal.ofReal (linkSame R b.x b.y) := by
  classical
  have hy (y : SameFiber x) : linkSame R x y.val = sameWeight R (samePair x y) := by
    simp [linkSame, y.property, sameWeight, samePair, rowInt]
  have hb : linkSame R b.x b.y = sameWeight R b := by
    simp [linkSame, b.interlaces, sameWeight, rowInt]
  simp_rw [hy, sameJointMass, ← mul_assoc, mul_weight_ratio _ _ (sameWeight_pos R hA.1 _)]
  have hs := same_event_sourceFiber R hA 0 t zero_le x b
  simp only [NNReal.coe_zero] at hs
  rw [ENNReal.tsum_mul_left, hs, hb]
  have he : {ω | ∀ i, flow (dualRates R) 0 t (rowInt x i) ω = rowInt b.x i} =
      {ω | (fun i => flow (activeRates R true) 0 t
        (UnboundedKilledPaths.chamberIntegers x i) ω) = UnboundedKilledPaths.chamberIntegers b.x} := by
    ext ω
    exact funext_iff.symm
  rw [he, show law (dualRates R) = law (activeRates R true) from rfl,
    SharedKMCoupling.endpoint_eq_kmDet R hA true x b.x t t.2]
  ac_rfl

#print axioms proposition213_up
#print axioms proposition213_same
end KM.Graphical.BlockFlowLinkIntertwining
