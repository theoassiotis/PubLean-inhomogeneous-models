module

public import KM.Graphical.BlockFlowDifferences
public import KM.Graphical.BlockFlowLinkIntertwining
public import KM.Graphical.BlockFlowProbabilityProjection

/-! The positive literal block kernels in (16) and (19) satisfy the two
source projection formulas and the sub-Markov row bounds. -/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace KM.Graphical.BlockFlowLiteralProjection
open BlockKernels BlockFlowDifferences BlockFlowProbability BlockFlowLinkIntertwining

theorem proposition211_up_mass (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) (y : Chamber R.lattice n) :
    (∑' b : {b : UpState R n // b.y = y}, ENNReal.ofReal (upKernel R t a b.val)) =
      ENNReal.ofReal (kmDet R true t a.y y) := by
  simpa only [ofReal_upKernel_eq_upJointMass R hA] using
    BlockFlowProbability.proposition211_up_mass R hA t a y

theorem proposition211_same_mass (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) (y : Chamber R.lattice n) :
    (∑' b : {b : SameState R n // b.y = y}, ENNReal.ofReal (sameKernel R t a b.val)) =
      ENNReal.ofReal (kmDet R false t a.y y) := by
  simpa only [ofReal_sameKernel_eq_sameJointMass R hA] using
    BlockFlowProbability.proposition211_same_mass R hA t a y

theorem proposition211_up (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) (y : Chamber R.lattice n) :
    HasSum (fun b : {b : UpState R n // b.y = y} => upKernel R t a b.val)
      (kmDet R true t a.y y) := by
  simpa only [upKernel_eq_upJointKernel R hA] using
    BlockFlowProbability.proposition211_up R hA t a y

theorem proposition211_same (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) (y : Chamber R.lattice n) :
    HasSum (fun b : {b : SameState R n // b.y = y} => sameKernel R t a b.val)
      (kmDet R false t a.y y) := by
  simpa only [sameKernel_eq_sameJointKernel R hA] using
    BlockFlowProbability.proposition211_same R hA t a y

theorem proposition213_up (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (x : Chamber R.lattice (n+1)) (b : UpState R n) :
    (∑' y : UpFiber x, ENNReal.ofReal (linkUp R x y.val) *
        ENNReal.ofReal (upKernel R t (upPair x y) b)) =
      ENNReal.ofReal (kmDet R false t x b.x) * ENNReal.ofReal (linkUp R b.x b.y) := by
  simpa only [ofReal_upKernel_eq_upJointMass R hA] using
    BlockFlowLinkIntertwining.proposition213_up R hA t x b

theorem proposition213_same (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (x : Chamber R.lattice n) (b : SameState R n) :
    (∑' y : SameFiber x, ENNReal.ofReal (linkSame R x y.val) *
        ENNReal.ofReal (sameKernel R t (samePair x y) b)) =
      ENNReal.ofReal (kmDet R true t x b.x) * ENNReal.ofReal (linkSame R b.x b.y) := by
  simpa only [ofReal_sameKernel_eq_sameJointMass R hA] using
    BlockFlowLinkIntertwining.proposition213_same R hA t x b

theorem upKernel_row_le_one (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : UpState R n) : (∑' b, ENNReal.ofReal (upKernel R t a b)) ≤ 1 := by
  simpa only [ofReal_upKernel_eq_upJointMass R hA] using upJointMass_row_le_one R hA t a

theorem sameKernel_row_le_one (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a : SameState R n) : (∑' b, ENNReal.ofReal (sameKernel R t a b)) ≤ 1 := by
  simpa only [ofReal_sameKernel_eq_sameJointMass R hA] using sameJointMass_row_le_one R hA t a

#print axioms proposition211_up
#print axioms proposition211_same
#print axioms proposition213_up
#print axioms proposition213_same
#print axioms upKernel_row_le_one
#print axioms sameKernel_row_le_one
end KM.Graphical.BlockFlowLiteralProjection
