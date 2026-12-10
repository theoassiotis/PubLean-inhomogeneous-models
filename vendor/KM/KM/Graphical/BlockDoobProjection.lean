module

public import KM.Graphical.BlockDoobProjectionKM
public import KM.Graphical.BlockFlowLiteralProjection
public import KM.MainIntertwinings

/-! The two-level Doob kernels and their two normalized intertwinings
in arXiv:1709.10444v2, §2.3, Theorems 2.14 and 2.16, (28)–(31).
The positive lower eigenfunction may vary freely within the source domain.
The equal-size theorem uses the finite link lift stated before Theorem 2.16. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal BigOperators

namespace KM.Graphical.BlockDoobProjection

open BlockKernels BlockFlowDifferences BlockFlowLinkIntertwining
open BlockDoobProjectionAlgebra
open AdmissibleDoobHorizon (Eigenfunction)
open DetStructures (CountingProbability StochasticSemigroup)

def upLift (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) :
    Chamber R.lattice (n+1) → ℝ := lift (linkUp R) h

def sameLift (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) :
    Chamber R.lattice n → ℝ := lift (linkSame R) h

/-- Finiteness of the positive equal-size lift, as stated in the paragraph
before Theorem 2.16. The real series is required to converge. -/
def SameLiftFinite (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) : Prop :=
  ∀ x, Summable (fun y => linkSame R x y * h y)

theorem sameLiftFinite_iff_mass_ne_top (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 ≤ h y) :
    SameLiftFinite R h ↔ ∀ x, (∑' y, ENNReal.ofReal (linkSame R x y) * ENNReal.ofReal (h y)) ≠ ∞ := by
  have hs (x : Chamber R.lattice n) (y : Chamber R.lattice n) :
      0 ≤ linkSame R x y * h y :=
    mul_nonneg (LinkIntertwining.linkSame_nonneg R hR x y) (hh y)
  simp_rw [← ENNReal.ofReal_mul (LinkIntertwining.linkSame_nonneg R hR _ _)]
  constructor
  · intro hfin x
    rw [← ENNReal.ofReal_tsum_of_nonneg (hs x) (hfin x)]
    exact ENNReal.ofReal_ne_top
  · intro hfin x
    simpa only [ENNReal.toReal_ofReal (hs x _)] using ENNReal.summable_toReal (hfin x)

theorem sameLiftFinite_halfLine (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) : SameLiftFinite R h :=
  fun x => RecursiveHarmonic.same_summable hL x h

theorem upLift_summable (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (x : Chamber R.lattice (n+1)) : Summable (fun y => linkUp R x y * h y) := by
  let S (i : Fin n) := Set.Ico (x.val i.castSucc).val (x.val i.succ).val
  have hfin : {y : Chamber R.lattice n | InterlacesUp y x}.Finite := by
    have hs := Set.Finite.pi (fun i : Fin n => Set.finite_Ico (x.val i.castSucc).val (x.val i.succ).val)
    refine (hs.preimage (RecursiveHarmonic.rowIntegers_injective R.lattice n).injOn).subset ?_
    intro y hy
    change RecursiveHarmonic.rowIntegers y ∈ Set.pi Set.univ S
    intro i _
    exact hy i
  apply summable_of_ne_finset_zero (s := hfin.toFinset)
  intro y hy
  have hn : ¬ InterlacesUp y x := by simpa using hy
  simp [linkUp, hn]

private theorem upLift_pos (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y) (x : Chamber R.lattice (n+1)) :
    0 < upLift R h x := by
  apply lift_pos (linkUp R) h (UpIntertwining.linkUp_nonneg R hR) hh (upLift_summable R h)
  intro x
  refine ⟨RecursiveHarmonic.rowPrefix x, ?_⟩
  rw [linkUp, ite_eq_left (RecursiveHarmonic.rowPrefix_interlaces x)]
  exact Finset.prod_pos fun i _ => hR.dualWeight_pos ((RecursiveHarmonic.rowPrefix x).val i).property

private theorem sameLift_pos (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y) (hf : SameLiftFinite R h)
    (x : Chamber R.lattice n) : 0 < sameLift R h x := by
  apply lift_pos (linkSame R) h (LinkIntertwining.linkSame_nonneg R hR) hh hf
  intro x
  refine ⟨x, ?_⟩
  rw [linkSame, ite_eq_left (RecursiveHarmonic.self_interlaces x)]
  exact Finset.prod_pos fun i _ => hR.weight_pos (x.val i).property

theorem upLift_eigenfunction (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) :
    Eigenfunction R false (upLift R h) c := by
  have hl := upLift_pos R hA.1 h he.1
  refine ⟨hl, fun t ht x => ?_⟩
  exact lift_eigen (kmDet R false t) (kmDet R true t) (linkUp R) h
    (BlockDoobProjectionKM.kmDet_nonneg R hA false t ht)
    (BlockDoobProjectionKM.kmDet_nonneg R hA true t ht)
    (UpIntertwining.linkUp_nonneg R hA.1) he.1 (upLift_summable R h) hl x _
    (Real.exp_pos _).le ((MainIntertwinings.theorem11 R hA).1 n t ht x) (he.2 t ht)

theorem sameLift_eigenfunction (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) : Eigenfunction R true (sameLift R h) c := by
  have hl := sameLift_pos R hA.1 h he.1 hf
  refine ⟨hl, fun t ht x => ?_⟩
  exact lift_eigen (kmDet R true t) (kmDet R false t) (linkSame R) h
    (BlockDoobProjectionKM.kmDet_nonneg R hA true t ht)
    (BlockDoobProjectionKM.kmDet_nonneg R hA false t ht)
    (LinkIntertwining.linkSame_nonneg R hA.1) he.1 hf hl x _
    (Real.exp_pos _).le ((MainIntertwinings.theorem11 R hA).2 n t ht x) (he.2 t ht)

def upRowLink (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) :
    Chamber R.lattice (n+1) → Chamber R.lattice n → ℝ := link (linkUp R) h

def sameRowLink (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) :
    Chamber R.lattice n → Chamber R.lattice n → ℝ := link (linkSame R) h

def upLink (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) :
    Chamber R.lattice (n+1) → UpState R n → ℝ :=
  normalizedPairLink UpState.x UpState.y (linkUp R) h

def sameLink (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) :
    Chamber R.lattice n → SameState R n → ℝ :=
  normalizedPairLink SameState.x SameState.y (linkSame R) h

def upKernelH (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) (c : ℝ) :
    ℝ → UpState R n → UpState R n → ℝ := BlockDoobProjectionAlgebra.kernel (upKernel R) (h ∘ UpState.y) c

def sameKernelH (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) (c : ℝ) :
    ℝ → SameState R n → SameState R n → ℝ := BlockDoobProjectionAlgebra.kernel (sameKernel R) (h ∘ SameState.y) c

abbrev upTopKernel (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) (c : ℝ) :
    ℝ → Chamber R.lattice (n+1) → Chamber R.lattice (n+1) → ℝ :=
  BlockDoobProjectionAlgebra.kernel (kmDet R false) (upLift R h) c

abbrev sameTopKernel (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ) (c : ℝ) :
    ℝ → Chamber R.lattice n → Chamber R.lattice n → ℝ :=
  BlockDoobProjectionAlgebra.kernel (kmDet R true) (sameLift R h) c

private def upFiberEquiv {R : Rates} {n : ℕ} (x : Chamber R.lattice (n+1)) :
    {a : UpState R n // a.x = x} ≃ UpFiber x where
  toFun a := ⟨a.val.y, (congrArg (InterlacesUp a.val.y) a.property).mp a.val.interlaces⟩
  invFun y := ⟨upPair x y, rfl⟩
  left_inv := by
    rintro ⟨⟨x', y, hy⟩, rfl⟩
    rfl
  right_inv _ := rfl

private def sameFiberEquiv {R : Rates} {n : ℕ} (x : Chamber R.lattice n) :
    {a : SameState R n // a.x = x} ≃ SameFiber x where
  toFun a := ⟨a.val.y, (congrArg (InterlacesSame a.val.y) a.property).mp a.val.interlaces⟩
  invFun y := ⟨samePair x y, rfl⟩
  left_inv := by
    rintro ⟨⟨x', y, hy⟩, rfl⟩
    rfl
  right_inv _ := rfl

theorem upRowLink_probability (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y) (x : Chamber R.lattice (n+1)) :
    CountingProbability (upRowLink R h x) :=
  link_countingProbability (linkUp R) h (UpIntertwining.linkUp_nonneg R hR)
    hh (upLift_summable R h) (upLift_pos R hR h hh) x

theorem sameRowLink_probability (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) :
    CountingProbability (sameRowLink R h x) :=
  link_countingProbability (linkSame R) h (LinkIntertwining.linkSame_nonneg R hR)
    hh hf (sameLift_pos R hR h hh hf) x

theorem upLink_probability (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y) (x : Chamber R.lattice (n+1)) :
    CountingProbability (upLink R h x) :=
  normalizedPairLink_countingProbability UpState.x UpState.y (linkUp R) h
    (UpIntertwining.linkUp_nonneg R hR) hh (upLift_pos R hR h hh) x
    (upRowLink_probability R hR h hh x) {y | InterlacesUp y x} (upFiberEquiv x)
    (fun _ => rfl) (fun y hn => by
      change ¬ InterlacesUp y x at hn
      rw [linkUp, ite_eq_right hn])

theorem sameLink_probability (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) :
    CountingProbability (sameLink R h x) :=
  normalizedPairLink_countingProbability SameState.x SameState.y (linkSame R) h
    (LinkIntertwining.linkSame_nonneg R hR) hh (sameLift_pos R hR h hh hf) x
    (sameRowLink_probability R hR h hh hf x) {y | InterlacesSame y x} (sameFiberEquiv x)
    (fun _ => rfl) (fun y hn => by
      change ¬ InterlacesSame y x at hn
      rw [linkSame, ite_eq_right hn])

theorem upKernelH_stochasticSemigroup (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) :
    StochasticSemigroup (upKernelH R h c) := by
  apply kernel_stochasticSemigroup (upKernel R) (h ∘ UpState.y) c
  · intro t ht
    exact upKernel_nonneg R hA (⟨t,ht⟩ : ℝ≥0)
  · exact fun a => he.1 a.y
  · intro t ht a
    exact pair_eigen UpState.y (upKernel R t) (kmDet R true t) h
      (upKernel_nonneg R hA (⟨t,ht⟩ : ℝ≥0))
      (BlockDoobProjectionKM.kmDet_nonneg R hA true t ht)
      he.1 a _ (mul_nonneg (Real.exp_pos _).le (he.1 a.y).le)
      (BlockFlowLiteralProjection.proposition211_up R hA ⟨t,ht⟩ a) (he.2 t ht a.y)
  · exact fun a b => upKernel_zero R hA a b
  · intro s t hs ht a b
    exact upKernel_add R hA ⟨s,hs⟩ ⟨t,ht⟩ a b

theorem sameKernelH_stochasticSemigroup (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) :
    StochasticSemigroup (sameKernelH R h c) := by
  apply kernel_stochasticSemigroup (sameKernel R) (h ∘ SameState.y) c
  · intro t ht
    exact sameKernel_nonneg R hA (⟨t,ht⟩ : ℝ≥0)
  · exact fun a => he.1 a.y
  · intro t ht a
    exact pair_eigen SameState.y (sameKernel R t) (kmDet R false t) h
      (sameKernel_nonneg R hA (⟨t,ht⟩ : ℝ≥0))
      (BlockDoobProjectionKM.kmDet_nonneg R hA false t ht)
      he.1 a _ (mul_nonneg (Real.exp_pos _).le (he.1 a.y).le)
      (BlockFlowLiteralProjection.proposition211_same R hA ⟨t,ht⟩ a) (he.2 t ht a.y)
  · exact fun a b => sameKernel_zero R hA a b
  · intro s t hs ht a b
    exact sameKernel_add R hA ⟨s,hs⟩ ⟨t,ht⟩ a b

theorem upTopKernel_stochasticSemigroup (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) :
    StochasticSemigroup (upTopKernel R h c) :=
  BlockDoobProjectionKM.stochasticSemigroup R hA false (upLift_eigenfunction R hA he)

theorem sameTopKernel_stochasticSemigroup (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) : StochasticSemigroup (sameTopKernel R h c) :=
  BlockDoobProjectionKM.stochasticSemigroup R hA true (sameLift_eigenfunction R hA he hf)

/-- The original backward row of the transformed joint upward process is
autonomous with the eigenfunction transform of the dual KM kernel. -/
theorem upKernelH_lower_projection (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (t : ℝ≥0) (a : UpState R n)
    (y : Chamber R.lattice n) :
    HasSum (fun b : {b : UpState R n // b.y = y} => upKernelH R h c t a b.val)
      (BlockDoobProjectionAlgebra.kernel (kmDet R true) h c t a.y y) :=
  lower_projection UpState.y (upKernel R) (kmDet R true) h c t a y
    (BlockFlowLiteralProjection.proposition211_up R hA t a y)

theorem sameKernelH_lower_projection (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (c : ℝ) (t : ℝ≥0) (a : SameState R n)
    (y : Chamber R.lattice n) :
    HasSum (fun b : {b : SameState R n // b.y = y} => sameKernelH R h c t a b.val)
      (BlockDoobProjectionAlgebra.kernel (kmDet R false) h c t a.y y) :=
  lower_projection SameState.y (sameKernel R) (kmDet R false) h c t a y
    (BlockFlowLiteralProjection.proposition211_same R hA t a y)

/-- Theorem 2.14, display (28), on both source lattices. -/
theorem theorem214_joint (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n+1)) (b : UpState R n) :
    HasSum (fun a => upLink R h x a * upKernelH R h c t a b)
      (upTopKernel R h c t x b.x * upLink R h b.x b) := by
  have hraw := pairLink_hasSum UpState.x UpState.y (linkUp R) (upKernel R t)
    (kmDet R false t) (UpIntertwining.linkUp_nonneg R hA.1)
    (upKernel_nonneg R hA (⟨t,ht⟩ : ℝ≥0))
    (BlockDoobProjectionKM.kmDet_nonneg R hA false t ht)
    x b {y | InterlacesUp y x} (upFiberEquiv x) (fun _ => rfl)
    (BlockFlowLiteralProjection.proposition213_up R hA ⟨t,ht⟩ x b)
  exact pair_intertwining UpState.x UpState.y (kmDet R false t) (upKernel R)
    (linkUp R) h c t he.1 (upLift_pos R hA.1 h he.1) x b hraw

/-- Theorem 2.16, display (30), with the paper's finite lift condition. -/
theorem theorem216_joint (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) (b : SameState R n) :
    HasSum (fun a => sameLink R h x a * sameKernelH R h c t a b)
      (sameTopKernel R h c t x b.x * sameLink R h b.x b) := by
  have hraw := pairLink_hasSum SameState.x SameState.y (linkSame R) (sameKernel R t)
    (kmDet R true t) (LinkIntertwining.linkSame_nonneg R hA.1)
    (sameKernel_nonneg R hA (⟨t,ht⟩ : ℝ≥0))
    (BlockDoobProjectionKM.kmDet_nonneg R hA true t ht)
    x b {y | InterlacesSame y x} (sameFiberEquiv x) (fun _ => rfl)
    (BlockFlowLiteralProjection.proposition213_same R hA ⟨t,ht⟩ x b)
  exact pair_intertwining SameState.x SameState.y (kmDet R true t) (sameKernel R)
    (linkSame R) h c t he.1 (sameLift_pos R hA.1 h he.1 hf) x b hraw

/-- Theorem 2.14, display (29), as a convergent kernel composition. -/
theorem theorem214_rows (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n+1)) (y : Chamber R.lattice n) :
    HasSum (fun z => upTopKernel R h c t x z * upRowLink R h z y)
      (∑' z, upRowLink R h x z * BlockDoobProjectionAlgebra.kernel (kmDet R true) h c t z y) := by
  have hu := upTopKernel_stochasticSemigroup R hA he
  have hl := BlockDoobProjectionKM.stochasticSemigroup R hA true he
  exact link_intertwining (kmDet R false) (kmDet R true) (linkUp R) h c t
    (BlockDoobProjectionKM.kmDet_nonneg R hA false t ht)
    (BlockDoobProjectionKM.kmDet_nonneg R hA true t ht)
    (UpIntertwining.linkUp_nonneg R hA.1) he.1 (upLift_pos R hA.1 h he.1)
    (fun z => ⟨hu.1 t ht z, hu.2.1 t ht z⟩) (fun z => ⟨hl.1 t ht z, hl.2.1 t ht z⟩)
    (upRowLink_probability R hA.1 h he.1) ((MainIntertwinings.theorem11 R hA).1 n t ht) x y

/-- Theorem 2.16, display (31), as a convergent kernel composition. -/
theorem theorem216_rows (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    HasSum (fun z => sameTopKernel R h c t x z * sameRowLink R h z y)
      (∑' z, sameRowLink R h x z * BlockDoobProjectionAlgebra.kernel (kmDet R false) h c t z y) := by
  have hu := sameTopKernel_stochasticSemigroup R hA he hf
  have hl := BlockDoobProjectionKM.stochasticSemigroup R hA false he
  exact link_intertwining (kmDet R true) (kmDet R false) (linkSame R) h c t
    (BlockDoobProjectionKM.kmDet_nonneg R hA true t ht)
    (BlockDoobProjectionKM.kmDet_nonneg R hA false t ht)
    (LinkIntertwining.linkSame_nonneg R hA.1) he.1 (sameLift_pos R hA.1 h he.1 hf)
    (fun z => ⟨hu.1 t ht z, hu.2.1 t ht z⟩) (fun z => ⟨hl.1 t ht z, hl.2.1 t ht z⟩)
    (sameRowLink_probability R hA.1 h he.1 hf) ((MainIntertwinings.theorem11 R hA).2 n t ht) x y

#print axioms theorem214_joint
#print axioms theorem214_rows
#print axioms theorem216_joint
#print axioms theorem216_rows
#print axioms upKernelH_stochasticSemigroup
#print axioms sameKernelH_stochasticSemigroup

end KM.Graphical.BlockDoobProjection
