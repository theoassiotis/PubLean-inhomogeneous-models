module
public import DetStructures.TwoLevel.Dynamics.Geometry
public import DetStructures.BirthDuality

/-! Exact determinant boundary identities for Proposition 2.8, equation (14),
arXiv:1910.09500v3. They encode a blocked upper birth by adding a multiple
of a distinct lower-block row. No positivity or stochasticity of twoKernel
is assumed in this calculation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures.TwoDynamics

def twoMatrix (E : Environment) (n : ℕ) (t : ℝ)
    (y y' : Row n) (x x' : Row (n + 1)) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (fun i j => birth E t (x i) (x' j))
    (fun i j => (E.rate (y' j))⁻¹ *
      (cumulative E t (x i) (y' j) - if i.val ≤ j.val then 1 else 0))
    (fun i j => -E.rate (y i) * (birth E t (y i + 1) (x' j) - birth E t (y i) (x' j)))
    (fun i j => birth E t (y i) (y' j))

theorem twoKernel_eq_det (E : Environment) (n : ℕ) (t : ℝ)
    (y y' : Row n) (x x' : Row (n + 1)) :
    twoKernel E n t y y' x x' = (twoMatrix E n t y y' x x').det := rfl

theorem cumulative_birth_difference (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    (E.rate y)⁻¹ * (cumulative E t (x + 1) y - cumulative E t x y) =
      -(E.rate x)⁻¹ * birth E t x y := by
  rw [birth_duality E t ht x y]
  unfold cumulative
  field_simp

                                                                        
                                                                           
theorem twoKernel_upper_blocked (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y y' : Row n) (x x' : Row (n + 1)) (i : Fin n) (j : Fin (n + 1))
    (hxy : x j = y i) :
    twoKernel E n t y y' (KM.rowJump x j) x' = twoKernel E n t y y' x x' := by
  let M := twoMatrix E n t y y' x x'
  have hM : twoMatrix E n t y y' (KM.rowJump x j) x' =
      M.updateRow (Sum.inl j) (M (Sum.inl j) + (-(E.rate (y i))⁻¹) • M (Sum.inr i)) := by
    ext r c
    cases r with
    | inl k =>
      by_cases hk : k = j
      · subst k
        cases c with
        | inl l =>
          simp only [twoMatrix, M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
            Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            KM.rowJump, Function.update_self, hxy]
          field_simp
          ring
        | inr l =>
          simp only [twoMatrix, M, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
            Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            KM.rowJump, Function.update_self, hxy]
          have hh := cumulative_birth_difference E t ht (y i) (y' l)
          calc
            _ = (E.rate (y' l))⁻¹ *
                (cumulative E t (y i) (y' l) - if j.val ≤ l.val then 1 else 0) +
                (E.rate (y' l))⁻¹ *
                  (cumulative E t (y i + 1) (y' l) - cumulative E t (y i) (y' l)) := by ring
            _ = _ := by rw [hh]
      · cases c <;>
          simp [twoMatrix, M, Matrix.updateRow, Function.update_apply, KM.rowJump, hk]
    | inr k =>
      cases c <;> simp [twoMatrix, M, Matrix.updateRow]
  rw [twoKernel_eq_det, hM, Matrix.det_updateRow_add_smul_self M (by simp)]
  rfl

/-- After a lower move, a touching upper particle may be pushed; the determinant
at the pushed configuration equals the unpushed one by the same boundary identity. -/
theorem twoKernel_lower_push_boundary (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y y' : Row n) (x x' : Row (n + 1)) (i : Fin n) (hxy : x i.succ = y i + 1) :
    twoKernel E n t (KM.rowJump y i) y' (KM.rowJump x i.succ) x' =
      twoKernel E n t (KM.rowJump y i) y' x x' := by
  apply twoKernel_upper_blocked E n t ht _ _ _ _ i i.succ
  simpa only [KM.rowJump, Function.update_self] using hxy

/-- The determinant has the literal Dirichlet boundary at a lower-row collision. -/
theorem twoKernel_lower_collision (E : Environment) (n : ℕ) (t : ℝ)
    (y y' : Row n) (x x' : Row (n + 1)) (i j : Fin n) (hij : i ≠ j) (hy : y i = y j) :
    twoKernel E n t y y' x x' = 0 := by
  rw [twoKernel_eq_det]
  apply Matrix.det_zero_of_row_eq (show (Sum.inr i : Fin (n + 1) ⊕ Fin n) ≠ Sum.inr j from
    fun hh => hij (Sum.inr_injective hh))
  funext c
  cases c <;> simp [twoMatrix, hy]

end DetStructures.TwoDynamics
