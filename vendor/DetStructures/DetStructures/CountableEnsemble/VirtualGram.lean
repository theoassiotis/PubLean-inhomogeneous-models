module
public import DetStructures.CountableEnsemble
public import DetStructures.VirtualBasisGauge
public import DetStructures.DeterminantalDensity.FiniteModel.Core
public import DetStructures.EynardMehta.BlockHistory

/-! The actual finite virtual Gram and the real model Gram converge to the
proved triangular time gauge, rather than assuming Gram convergence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter
namespace DetStructures.CountableEnsemble
open DeterminantalDensity

/-- The actual source virtual basis is in descending degree order. -/
def virtualGram (E : Environment) (t R : ℝ) (N B : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∑ x ∈ Finset.range B, (CV.virtualConvolution E (N - 1 - i.val) x : ℂ) *
    BO.Psi E t R (N - 1 - j.val) x

theorem virtualGram_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) :
    Tendsto (virtualGram E t R N) atTop (𝓝 (VBG.T N (-(t : ℂ)))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (VBG.virtualGram_hasSum E t ht R r hC N i j).tendsto_sum_nat

theorem virtualGram_det_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) :
    Tendsto (fun B => (virtualGram E t R N B).det) atTop (𝓝 1) := by
  have h := continuous_id.matrix_det.continuousAt.tendsto.comp
    (virtualGram_tendsto E t ht R r hC N)
  simpa only [Function.comp_def, id_eq, VBG.det_T] using h

theorem virtualGram_eventually_det_ne_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) :
    ∀ᶠ B in atTop, (virtualGram E t R N B).det ≠ 0 :=
  (virtualGram_det_tendsto E t ht R r hC N).eventually_ne one_ne_zero

theorem virtualGram_inv_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) :
    Tendsto (fun B => (virtualGram E t R N B)⁻¹) atTop (𝓝 (VBG.T N (t : ℂ))) := by
  have hi : ContinuousAt (Ring.inverse : ℂ → ℂ) (VBG.T N (-(t : ℂ))).det := by
    have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [he, VBG.det_T]
    exact continuousAt_inv₀ one_ne_zero
  have h := (continuousAt_matrix_inv (VBG.T N (-(t : ℂ))) hi).tendsto.comp
    (virtualGram_tendsto E t ht R r hC N)
  simpa only [Function.comp_def, VBG.inv_T, neg_neg] using h

theorem modelGram_eq_partial (E : Environment) (t R : ℝ) (N B : ℕ) :
    FiniteModel.gram E t R N B = FiniteModel.partialGram E t R N B :=
  EynardMehta.extendedGram_eq_virtualBasis (FiniteModel.phi E B) (FiniteModel.virtual E B)
    (FiniteModel.terminal E t R N B)

theorem modelGram_map (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : E.upper < R)
    (N B : ℕ) :
    (FiniteModel.gram E t R N B).map Complex.ofRealHom = virtualGram E t R N B := by
  rw [modelGram_eq_partial]
  ext i j
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, FiniteModel.partialGram_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]
  have hp (x : ℕ) : ((BO.Psi E t R j.rev.val x).re : ℂ) = BO.Psi E t R j.rev.val x := by
    apply Complex.ext <;> simp [Psi_im E t ht R hR]
  simp_rw [hp]
  have hi : i.rev.val = N - 1 - i.val := by simp only [Fin.val_rev]; omega
  have hj : j.rev.val = N - 1 - j.val := by simp only [Fin.val_rev]; omega
  rw [hi, hj]
  exact Fin.sum_univ_eq_sum_range
    (fun x => (CV.virtualConvolution E (N - 1 - i.val) x : ℂ) * BO.Psi E t R (N - 1 - j.val) x) B

/-- Inversion commutes with the real-to-complex map at every nonsingular
actual finite Gram matrix. -/
theorem real_matrix_inv_map {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.det ≠ 0) :
    A⁻¹.map Complex.ofRealHom = (A.map Complex.ofRealHom)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  have he := congrArg (Complex.ofRealHom.mapMatrix) (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA))
  change (A * A⁻¹).map Complex.ofRealHom = (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofRealHom at he
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at he
  exact he

theorem modelGram_eventually_det_ne_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) :
    ∀ᶠ B in atTop, (FiniteModel.gram E t R N B).det ≠ 0 := by
  filter_upwards [virtualGram_eventually_det_ne_zero E t ht R r hC N] with B hB
  intro he
  apply hB
  rw [← modelGram_map E t ht R hC.1 N B]
  have hm := RingHom.map_det Complex.ofRealHom (FiniteModel.gram E t R N B)
  change ((FiniteModel.gram E t R N B).det : ℂ) =
    ((FiniteModel.gram E t R N B).map Complex.ofRealHom).det at hm
  rw [← hm, he]
  rfl

theorem modelGram_inv_map_tendsto (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (N : ℕ) :
    Tendsto (fun B => ((FiniteModel.gram E t R N B)⁻¹).map Complex.ofRealHom)
      atTop (𝓝 (VBG.T N (t : ℂ))) := by
  apply (virtualGram_inv_tendsto E t ht R r hC N).congr'
  filter_upwards [modelGram_eventually_det_ne_zero E t ht R r hC N] with B hB
  rw [real_matrix_inv_map _ hB, modelGram_map E t ht R hC.1 N B]

end DetStructures.CountableEnsemble
