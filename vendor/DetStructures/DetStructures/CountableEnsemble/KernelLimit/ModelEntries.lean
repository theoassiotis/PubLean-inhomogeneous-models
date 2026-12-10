module
public import DetStructures.CountableEnsemble.KernelLimit.SpatialMatrix
public import DetStructures.CountableEnsemble.VirtualGram

/-! Exact coordinate dictionaries for the actual finite model resolvent,
virtual history and terminal propagation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.CountableEnsemble
open EynardMehta DeterminantalDensity

theorem model_resolvent_apply (E : Environment) (N B : ℕ) (p q : LevelSite N B) :
    ((1 - FiniteModel.transfer E N B)⁻¹) p q =
      if p.1.val ≤ q.1.val then CV.spatialConvolution E (q.1.val - p.1.val) p.2.val q.2.val else 0 :=
  spatial_resolvent_apply E N B p q

theorem model_resolvent_transfer (E : Environment) (N B : ℕ) (p q : LevelSite N B) :
    ((1 - FiniteModel.transfer E N B)⁻¹ * FiniteModel.transfer E N B) p q =
      if p.1.val < q.1.val then CV.spatialConvolution E (q.1.val - p.1.val) p.2.val q.2.val else 0 := by
  change (((1 - blockTransfer (fun _ => spatialMatrix E B))⁻¹ :
    Matrix (LevelSite N B) (LevelSite N B) ℝ) *
      (blockTransfer (fun _ => spatialMatrix E B) : Matrix (LevelSite N B) (LevelSite N B) ℝ)) p q = _
  rw [Matrix.inv_eq_left_inv (resolventCandidate_equation (N := N) (spatialMatrix E B)),
    resolventCandidate_mul_transfer]
  split_ifs <;> first | exact spatialMatrix_pow E B _ _ _ | rfl

theorem model_history_apply (E : Environment) (N B : ℕ) (i : Fin N) (p : LevelSite N B) :
    (FiniteModel.injection E N B * (1 - FiniteModel.transfer E N B)⁻¹) i p =
      if i.val ≤ p.1.val then (CV.virtualConvolution E (p.1.val - i.val) p.2.val) else 0 := by
  change ((blockInjection (FiniteModel.virtual E B) : Matrix (Fin N) (LevelSite N B) ℝ) *
    ((1 - blockTransfer (FiniteModel.phi E B))⁻¹ : Matrix (LevelSite N B) (LevelSite N B) ℝ)) i p = _
  rw [← blockHistory_eq_resolvent]
  by_cases hi : i.val ≤ p.1.val
  · simp only [blockHistory, hi, dite_true, ite_true]
    rw [FiniteModel.virtualBasis_apply]
    congr 1
    simp only [Fin.val_rev]
    omega
  · simp only [blockHistory, hi, dite_false, ite_false]

theorem model_terminal_apply (E : Environment) (t R : ℝ) (N B : ℕ)
    (p : LevelSite (N + 1) B) (i : Fin (N + 1)) :
    ((1 - FiniteModel.transfer E (N + 1) B)⁻¹ * FiniteModel.terminalBlock E t R (N + 1) B) p i =
      ∑ x : Fin B, CV.spatialConvolution E (N - p.1.val) p.2.val x.val *
        (BO.Psi E t R i.rev.val x.val).re :=
  spatial_resolvent_terminal E N B (FiniteModel.terminal E t R (N + 1) B) p i

theorem model_terminal_map (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : E.upper < R)
    (N B : ℕ) (p : LevelSite (N + 1) B) (i : Fin (N + 1)) :
    (((1 - FiniteModel.transfer E (N + 1) B)⁻¹ * FiniteModel.terminalBlock E t R (N + 1) B) p i : ℂ) =
      ∑ x : Fin B, (CV.spatialConvolution E (N - p.1.val) p.2.val x.val : ℂ) *
        BO.Psi E t R i.rev.val x.val := by
  rw [model_terminal_apply]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Complex.ext <;> simp [Psi_im E t ht R hR]

theorem model_kernel_expand (E : Environment) (t R : ℝ) (N B : ℕ) (p q : LevelSite N B) :
    FiniteModel.kernel E t R N B p q =
      -((1 - FiniteModel.transfer E N B)⁻¹ * FiniteModel.transfer E N B) p q +
      ∑ i : Fin N, ∑ j : Fin N,
        ((1 - FiniteModel.transfer E N B)⁻¹ * FiniteModel.terminalBlock E t R N B) p i *
          (FiniteModel.gram E t R N B)⁻¹ i j *
          (FiniteModel.injection E N B * (1 - FiniteModel.transfer E N B)⁻¹) j q := by
  unfold FiniteModel.kernel extendedKernel
  rw [Matrix.mul_add, Matrix.mul_neg]
  have he :
      (1 - FiniteModel.transfer E N B)⁻¹ *
        (FiniteModel.terminalBlock E t R N B * (FiniteModel.gram E t R N B)⁻¹ *
          FiniteModel.injection E N B * (1 - FiniteModel.transfer E N B)⁻¹) =
      ((1 - FiniteModel.transfer E N B)⁻¹ * FiniteModel.terminalBlock E t R N B) *
        (FiniteModel.gram E t R N B)⁻¹ *
        (FiniteModel.injection E N B * (1 - FiniteModel.transfer E N B)⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.add_apply, Matrix.neg_apply]
  rw [show extendedGram (FiniteModel.transfer E N B) (FiniteModel.injection E N B)
      (FiniteModel.terminalBlock E t R N B) = FiniteModel.gram E t R N B from rfl]
  rw [he, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end DetStructures.CountableEnsemble
