module

public import InhomogeneousModels.ContinuousArrayAdapter
public import InhomogeneousModels.RowHarmonic
public import InhomogeneousModels.ScalarBirthContour
public import DetStructures.BirthContour
public import DetStructures.Harmonic
public import DetStructures.Multilevel.Fibre

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

                                                                    
                                                     
theorem detLink_eq_weightedLink (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) :
    DetStructures.link a.toDetEnvironment y.val x.val = weightedLink a y x := rfl

/-- The recursive harmonic functions agree, including the empty row and
the one-particle initial value. -/
theorem detH_eq_rowH (a : Rates) {n : ℕ} (x : W n) :
    DetStructures.h a.toDetEnvironment n x.val = rowH a n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DetStructures.h_eq_chamber_tsum,← (weightedLink_rowH_hasSum a x).tsum_eq]
    apply tsum_congr
    intro y
    rw [detLink_eq_weightedLink,ih]

theorem detDoobLink_eq_rowLink (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) :
    DetStructures.doobLink a.toDetEnvironment y.val x.val = rowLink a y x := by
  rw [DetStructures.doobLink,detH_eq_rowH a x,detH_eq_rowH a y,detLink_eq_weightedLink,rowLink]
  ring

/-- Identify the contour rate polynomials before comparing the two
independently specified scalar clock constructions. -/
theorem detRho_eq_p (a : Rates) (n : ℕ) (z : ℂ) :
    DetStructures.Contour.rho a.toDetEnvironment.rate n z = p a n z := rfl

                                                                        
                                                                       
                                                                       
theorem detBirth_eq_birthMass (a : Rates) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    DetStructures.birth a.toDetEnvironment t x y = birthMass a t x y := by
  apply Complex.ofReal_injective
  let D := DetStructures.birthRateCircle a.toDetEnvironment
  let C := circleContour D.center D.radius D.radius_pos
  have hradius : D.radius = a.upper + 1 := rfl
  have hcenter : D.center = 0 := rfl
  have hpos : 0 < a.upper + 1 := by
    linarith [(a.atSite_pos 0).trans_le (a.le_upper 0)]
  have hC : RateContour a (a.upper + 2) C := by
    change RateContour a (a.upper + 2)
      (circleContour (0 : ℂ) (a.upper + 1) D.radius_pos)
    apply circleContour_rateContour a (a.upper + 2) 0 (a.upper + 1) D.radius_pos
    · linarith
    · intro k
      rw [sub_zero,abs_of_pos (a.atSite_pos k)]
      linarith [a.le_upper k]
  rw [DetStructures.birth_eq_contourKernel a.toDetEnvironment D t ht x y]
  have hkernel : DetStructures.Contour.kernel a.toDetEnvironment.rate D (birthSymbol t) x y =
      toeplitz a C (birthSymbol t) x y := by
    rw [toeplitz,circleContour_integral]
    simp only [DetStructures.Contour.kernel,DetStructures.Contour.rho,p,div_eq_mul_inv,twoPiI,
      Rates.toDetEnvironment]
    ring
  change DetStructures.Contour.kernel a.toDetEnvironment.rate D (birthSymbol t) x y = _
  rw [hkernel]
  exact lemma314 a (a.upper + 2) C (by linarith) hC ⟨t,ht⟩ x y

theorem detBirth_eq_toeplitz {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) (x y : ℕ) :
    (DetStructures.birth a.toDetEnvironment t x y : ℂ) = toeplitz a C (birthSymbol t) x y := by
  rw [detBirth_eq_birthMass a t t.property]
  exact (lemma314 a R C hR hC t x y).symm

theorem detKarlinMcGregor_eq_rowMinor {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) {n : ℕ} (x y : W n) :
    (DetStructures.karlinMcGregor a.toDetEnvironment n t x.val y.val : ℂ) =
      rowMinor a C (birthSymbol t) x y := by
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    DetStructures.birth a.toDetEnvironment t (x.val i) (y.val j)
  calc
    _ = (Complex.ofRealHom.mapMatrix M).det := RingHom.map_det Complex.ofRealHom M
    _ = _ := by
      unfold rowMinor
      congr 1
      ext i j
      exact detBirth_eq_toeplitz hR hC t (x.val i) (y.val j)

                                                                         
                                     
theorem detChamberKM_eq_rowHKernel {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) {n : ℕ} (x y : W n) :
    (DetStructures.chamberKM a.toDetEnvironment n t x y : ℂ) =
      rowHKernel a C (birthSymbol t) x y := by
  unfold DetStructures.chamberKM DetStructures.doobKM rowHKernel
  rw [detH_eq_rowH a x,detH_eq_rowH a y]
  push_cast
  rw [detKarlinMcGregor_eq_rowMinor hR hC t x y]

end InhomogeneousModels
