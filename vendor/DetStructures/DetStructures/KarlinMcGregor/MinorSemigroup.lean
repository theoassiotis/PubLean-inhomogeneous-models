module

public import DetStructures.KarlinMcGregor.FiniteSemigroup
public import DetStructures.KarlinMcGregor.CauchyBinet
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod

                                                                                        
                                                                           
                                                              

/-! Compound matrices and their infinitesimal generators. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open scoped BigOperators
namespace DetStructures.KM.MinorSemigroup

abbrev Chamber (N B : ℕ) := FiniteCauchyBinet.Increasing N B

noncomputable def compound {B : ℕ} (N : ℕ) (A : Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Chamber N B) (Chamber N B) ℝ :=
  fun x y => (A.submatrix x.val y.val).det

theorem compound_mul {B : ℕ} (N : ℕ) (A D : Matrix (Fin B) (Fin B) ℝ) :
    compound N (A * D) = compound N A * compound N D := by
  ext x y
  exact FiniteCauchyBinet.determinant_comp
    (A.submatrix x.val id) (D.submatrix id y.val)

@[simp] theorem compound_one (N B : ℕ) :
    compound N (1 : Matrix (Fin B) (Fin B) ℝ) = 1 := by
  ext x y
  have h := DetStructures.KM.det_delta (fun i => (x.val i).val) (fun i => (y.val i).val)
    x.property y.property
  have he : (fun i => (x.val i).val) = (fun i => (y.val i).val) ↔ x = y := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      exact Fin.ext (congrFun h i)
    · rintro rfl
      rfl
  have hm : (1 : Matrix (Fin B) (Fin B) ℝ).submatrix x.val y.val =
      Matrix.of (fun i j => if (x.val i).val = (y.val j).val then (1 : ℝ) else 0) := by
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  change ((1 : Matrix (Fin B) (Fin B) ℝ).submatrix x.val y.val).det = _
  rw [hm]
  simpa only [he, Matrix.one_apply] using h

noncomputable def detRows (N : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin N => Fin N → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

/-- Derivative of a determinant, with no invertibility assumption. -/
theorem det_hasDerivAt {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (h : HasDerivAt A D t) :
    HasDerivAt (fun u => (A u).det)
      (∑ i, Matrix.det (Function.update (A t) i (D i))) t := by
  have hd := ((detRows N).hasFDerivAt (A t)).comp_hasDerivAt t h
  convert! hd using 1
  simp only [ContinuousMultilinearMap.linearDeriv_apply]
  rfl

/-- The generator induced on increasing configurations. -/
noncomputable def liftGenerator {B : ℕ} (N : ℕ) (Q : Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Chamber N B) (Chamber N B) ℝ := fun x y =>
  ∑ i, Matrix.det (Function.update ((1 : Matrix (Fin B) (Fin B) ℝ).submatrix x.val y.val)
    i (fun j => Q (x.val i) (y.val j)))

open scoped Matrix.Norms.Operator in
theorem compound_exp (N B : ℕ) (Q : Matrix (Fin B) (Fin B) ℝ) (t : ℝ) :
    compound N (NormedSpace.exp (t • Q)) = NormedSpace.exp (t • liftGenerator N Q) := by
  let F : ℝ → Matrix (Chamber N B) (Chamber N B) ℝ :=
    fun t => compound N (NormedSpace.exp (t • Q))
  apply FiniteSemigroup.eq_exp F (liftGenerator N Q) ?_ ?_ ?_ t
  · simp [F]
  · intro t u
    have hc := ((Commute.refl Q).smul_left t).smul_right u
    simp only [F, add_smul, NormedSpace.exp_add_of_commute hc, compound_mul]
  · apply hasDerivAt_pi.mpr
    intro x
    apply hasDerivAt_pi.mpr
    intro y
    have hQ : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Q)) Q 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const Q (0 : ℝ)
    have hrows : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • Q)).submatrix x.val y.val)
        (Q.submatrix x.val y.val) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hQ (x.val i)) (y.val j)
    convert! det_hasDerivAt _ _ 0 hrows using 1
    simp only [liftGenerator, zero_smul, NormedSpace.exp_zero]
    rfl

end DetStructures.KM.MinorSemigroup
