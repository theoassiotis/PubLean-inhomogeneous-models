module

public import KM.Graphical.BlockFirstJump
public import KM.Graphical.SharedKMCoupling

/-! The killed Karlin–McGregor chamber generator and its Doob transform
as exact right derivatives of the source kernels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace KM.Graphical.ChamberFirstJump

open BlockFirstJump BlockFlowProbability SharedKilledGenerator
  FiniteGraphicalExpansion InfiniteFlow LocalJumpLaw

/-- A one-site change in the integer row, before the target is tested
for survival in the chamber. -/
def shiftRow {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (dir : Direction) : Fin n → ℤ :=
  Function.update x i (match dir with | .right => x i + 1 | .left => x i - 1)

/-- Each source clock contributes its diagonal loss even if its target
collides, hits the cemetery, or has left the live chamber. -/
def chamberRawGenerator (R : Rates) (dual : Bool) {n : ℕ}
    (x y : Chamber R.lattice n) : ℝ :=
  ∑ i : Fin n, ∑ dir : Direction,
    channelRate (activeRates R dual) (rowInt x i) dir *
      ((if shiftRow (rowInt x) i dir = rowInt y then 1 else 0) -
        DetStructures.delta x y)

theorem chamberRawGenerator_offdiag (R : Rates) (dual : Bool) {n : ℕ}
    (x y : Chamber R.lattice n) (h : x ≠ y) :
    chamberRawGenerator R dual x y =
      ∑ dir : Direction, ∑ i : Fin n, if shiftRow (rowInt x) i dir = rowInt y then
        channelRate (activeRates R dual) (rowInt x i) dir else 0 := by
  unfold chamberRawGenerator
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro dir _
  apply Finset.sum_congr rfl
  intro i _
  simp only [DetStructures.delta, h, ite_false, sub_zero]
  split_ifs <;> simp

theorem chamberRawGenerator_diag (R : Rates) (dual : Bool) {n : ℕ}
    (x : Chamber R.lattice n) :
    chamberRawGenerator R dual x x =
      -(∑ dir : Direction, ∑ i : Fin n, channelRate (activeRates R dual) (rowInt x i) dir) := by
  unfold chamberRawGenerator
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro dir _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases dir <;> simp [shiftRow, DetStructures.delta]

theorem chamberProfileGenerator_eq (R : Rates) (dual : Bool) (B : ℕ)
    {n : ℕ} (x y : Chamber R.lattice n)
    (hB : ∀ i, rowInt x i ∈ Ioo (-(B : ℤ)) (B : ℤ)) :
    profileGenerator (activeRates R dual) B (rowInt x) (· = rowInt y) =
      chamberRawGenerator R dual x y := by
  rw [profileGenerator_eq_channel_sum]
  let f (c : Channel) : ℝ :=
    channelRate (activeRates R dual) c.1 c.2 *
      ((if (fun i => FiniteArrows.update ⟨c.1, c.2⟩ (rowInt x i)) = rowInt y then 1 else 0) -
        (if rowInt x = rowInt y then 1 else 0))
  calc
    _ = ∑ c : {c : Channel // c ∈ channels (box B)}, f c.val := by
      apply Finset.sum_congr rfl
      intro c _
      dsimp only [f]
      split_ifs <;> rfl
    _ = _ := ?_
  rw [Finset.sum_coe_sort]
  have hm (i : Fin n) : rowInt x i ∈ box B :=
    Finset.mem_Icc.mpr ⟨(hB i).1.le,(hB i).2.le⟩
  rw [sum_occupied_channels _ (rowInt x) x.property hm f]
  · unfold chamberRawGenerator
    apply Finset.sum_congr rfl
    intro i _
    have hDirections : (Finset.univ : Finset Direction) = {.right, .left} := by decide
    simp only [hDirections, Finset.sum_insert (by decide : Direction.right ∉ ({Direction.left} : Finset Direction)),
      Finset.sum_singleton, f, shiftRow, rowInt_injective.eq_iff,
      DetStructures.delta]
    rw [arrow_on_row (rowInt x) x.property i .right, arrow_on_row (rowInt x) x.property i .left]
    split_ifs <;> rfl
  · intro c hc
    simp only [f, arrow_off_row (rowInt x) c hc, sub_self, mul_zero]

theorem kmDet_hasDerivWithinAt_zero (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) :
    HasDerivWithinAt (fun t => kmDet R dual t x y) (chamberRawGenerator R dual x y) (Ici 0) 0 := by
  have H := profileProbability_hasDerivWithinAt_zero (activeRates R dual)
    (active_channel_nonneg R hA.1 dual) (profileBox (rowInt x)) (rowInt x)
    (mem_profileBox (rowInt x)) (· = rowInt y)
  rw [chamberProfileGenerator_eq R dual _ x y (mem_profileBox _)] at H
  have he (t : ℝ) (ht : 0 ≤ t) :
      kmDet R dual t x y = (law (activeRates R dual)).real
        (profileEvent (activeRates R dual) (rowInt x) (· = rowInt y) t) := by
    change _ = (law (activeRates R dual)
      {ω | (fun i => flow (activeRates R dual) 0 t (UnboundedKilledPaths.chamberIntegers x i) ω)
        = UnboundedKilledPaths.chamberIntegers y}).toReal
    rw [SharedKMCoupling.endpoint_eq_kmDet R hA dual x y t ht,
      ENNReal.toReal_ofReal (BlockDoobProjectionKM.kmDet_nonneg R hA dual t ht x y)]
  exact H.congr he (he 0 le_rfl)

theorem chamberDoob_hasDerivWithinAt_zero (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) {n : ℕ} (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y)
    (c : ℝ) (x y : Chamber R.lattice n) :
    HasDerivWithinAt (fun t => BlockDoobProjectionAlgebra.kernel (kmDet R dual) h c t x y)
      (tiltGenerator (chamberRawGenerator R dual) h c x y) (Ici 0) 0 :=
  doobKernel_hasDerivWithinAt_zero (kmDet R dual) (chamberRawGenerator R dual) h c x y (hh x).ne'
    (BlockDoobProjectionKM.kmDet_zero R hA dual x y) (kmDet_hasDerivWithinAt_zero R hA dual x y)

end KM.Graphical.ChamberFirstJump
