module

public import InhomogeneousModels.ContinuousRows
public import InhomogeneousModels.RowGibbs
public import DetStructures.TwoLevel.Backward
public import DetStructures.TwoLevel.Marginals
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section
open scoped BigOperators Topology
open Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

/-- The literal independently killed row determinant, before its h transform. -/
def birthRawMinor (a : Rates) (t : ℝ) {n : ℕ} (x y : Fin n → ℕ) : ℝ :=
  (Matrix.of (fun i j : Fin n => birthMass a t (x i) (y j))).det

def birthKilledMinor (a : Rates) (t : ℝ) {n : ℕ} (x y : W n) : ℝ := birthRawMinor a t x.val y.val

/-- Literal killed pure-birth row generator. A lower-row collision kills its
jump term while retaining the complete original diagonal loss. -/
def birthKilledGenerator (a : Rates) {n : ℕ} (x y : W n) : ℝ :=
  ∑ i : Fin n, a.atSite (x.val i) *
    ((if StrictMono (DetStructures.KM.rowJump x.val i) then
      (delta (DetStructures.KM.rowJump x.val i) y.val : ℝ) else 0) - delta x.val y.val)

private theorem birthRawMinor_collision (a : Rates) (t : ℝ) {n : ℕ}
    (x y : Fin n → ℕ) (hx : Monotone x) (hn : ¬ StrictMono x) : birthRawMinor a t x y = 0 := by
  have hi : ¬Function.Injective x := fun hi => hn (hx.strictMono_of_injective hi)
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,he,hij⟩ := hi
  exact Matrix.det_zero_of_row_eq hij (by funext k; change birthMass a t (x i) (y k) = birthMass a t (x j) (y k); rw [he])

                                                                        
                                                                      
theorem birthKilledMinor_hasDerivAt (a : Rates) (t : ℝ) {n : ℕ} (x y : W n) :
    HasDerivAt (fun s => birthKilledMinor a s x y)
      (∑ i : Fin n, a.atSite (x.val i) *
        ((if StrictMono (DetStructures.KM.rowJump x.val i) then
          birthRawMinor a t (DetStructures.KM.rowJump x.val i) y.val else 0) - birthKilledMinor a t x y)) t := by
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s i j => birthMass a s (x.val i) (y.val j)
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => a.atSite (x.val i) *
    (birthMass a t (x.val i+1) (y.val j)-birthMass a t (x.val i) (y.val j))
  have hd : HasDerivAt A D t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact birthMass_hasDerivAt a t (x.val i) (y.val j)
  have h := DetStructures.KM.MinorSemigroup.det_hasDerivAt A D t hd
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun k j =>
    birthMass a t (DetStructures.KM.rowJump x.val i k) (y.val j))
  have hrow : D i = a.atSite (x.val i) • (M i-A t i) := by
    funext j
    simp [D,M,A,DetStructures.KM.rowJump]
  change ((A t).updateRow i (D i)).det = _
  rw [hrow,DetStructures.TwoDynamics.Backward.det_updateRow_smul_sub]
  have hm : (A t).updateRow i (M i) = M := by
    ext k j
    by_cases hk : k=i <;> simp [Matrix.updateRow,Function.update_apply,M,A,DetStructures.KM.rowJump,hk]
  rw [hm]
  by_cases hi : StrictMono (DetStructures.KM.rowJump x.val i)
  · simp only [ite_eq_left hi,birthKilledMinor,birthRawMinor,M,A]
    rfl
  · rw [ite_eq_right hi]
    have hz := birthRawMinor_collision a t (DetStructures.KM.rowJump x.val i) y.val
      (DetStructures.KM.rowJump_monotone x.val x.property i) hi
    change a.atSite (x.val i) * (birthRawMinor a t (DetStructures.KM.rowJump x.val i) y.val -
      birthKilledMinor a t x y) = _
    rw [hz]

@[simp] theorem birthKilledMinor_zero (a : Rates) {n : ℕ} (x y : W n) :
    birthKilledMinor a 0 x y = (delta x.val y.val : ℝ) := by
  have h := DetStructures.KM.det_delta x.val y.val x.property y.property
  simpa only [birthKilledMinor,birthRawMinor,birthMass_zero,delta,Matrix.of_apply] using h

                                                                        
theorem birthKilledMinor_hasDerivAt_zero (a : Rates) {n : ℕ} (x y : W n) :
    HasDerivAt (fun s => birthKilledMinor a s x y) (birthKilledGenerator a x y) 0 := by
  have h := birthKilledMinor_hasDerivAt a 0 x y
  apply h.congr_deriv
  unfold birthKilledGenerator
  apply Finset.sum_congr rfl
  intro i _
  rw [birthKilledMinor_zero]
  by_cases hi : StrictMono (DetStructures.KM.rowJump x.val i)
  · rw [ite_eq_left hi,ite_eq_left hi]
    have hzero := birthKilledMinor_zero a ⟨DetStructures.KM.rowJump x.val i,hi⟩ y
    exact congrArg (fun z => a.atSite (x.val i) * (z-delta x.val y.val)) hzero
  · rw [ite_eq_right hi,ite_eq_right hi]

theorem detKarlinMcGregor_eq_birthKilledMinor (a : Rates) (t : ℝ) (ht : 0 ≤ t)
    {n : ℕ} (x y : W n) :
    DetStructures.karlinMcGregor a.toDetEnvironment n t x.val y.val = birthKilledMinor a t x y := by
  unfold DetStructures.karlinMcGregor birthKilledMinor birthRawMinor
  congr 1
  ext i j
  exact detBirth_eq_birthMass a t ht (x.val i) (y.val j)

end InhomogeneousModels
