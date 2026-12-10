module
public import DetStructures.Harmonic
public import DetStructures.KarlinMcGregor
                                                           
                                                                   
                                                                        
                                                                         
                                                                 
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.HS

def harmonicDet (E : Environment) {n : ℕ} (x : Row n) : ℝ :=
  Matrix.det (fun i j => iteratedSum E j.val (x i))

theorem harmonicDet_eq_h (E : Environment) {n : ℕ} (x : Row n) (hx : StrictMono x) :
    harmonicDet E x = h E n x := by
  rw [h_eq_determinant E x hx, harmonicDet, ← Matrix.det_transpose]
  rfl

noncomputable def harmonicLowerRow (E : Environment) (x : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else iteratedSum E (j - 1) x

theorem harmonic_shear_det (E : Environment) {N : ℕ} (x : Fin N → ℕ) (a : ℝ) :
    (Matrix.of fun i j : Fin N => iteratedSum E j.val (x i) +
      a * harmonicLowerRow E (x i) j.val).det = harmonicDet E x := by
  cases N with
  | zero => simp [harmonicDet]
  | succ n =>
    symm
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => -a)
    · intro i
      simp [harmonicLowerRow, iteratedSum]
    · intro i j
      change iteratedSum E (j.val + 1) (x i) =
        iteratedSum E (j.val + 1) (x i) + a * harmonicLowerRow E (x i) (j.val + 1) +
          -a * iteratedSum E j.val (x i)
      simp only [harmonicLowerRow, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      ring

theorem harmonic_row_shift_sum_zero (E : Environment) {N : ℕ} (x : Fin N → ℕ) :
    (∑ i : Fin N, ((Matrix.of fun k j : Fin N => iteratedSum E j.val (x k)).updateRow i
      (fun j => harmonicLowerRow E (x i) j.val)).det) = 0 := by
  let A : ℝ → Matrix (Fin N) (Fin N) ℝ := fun a i j =>
    iteratedSum E j.val (x i) + a * harmonicLowerRow E (x i) j.val
  let D : Matrix (Fin N) (Fin N) ℝ := fun i j => harmonicLowerRow E (x i) j.val
  have hd : HasDerivAt A D 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [A, D, Pi.add_apply, id_eq, one_mul, zero_add] using! (hasDerivAt_const (0 : ℝ)
      (iteratedSum E j.val (x i))).add ((hasDerivAt_id (0 : ℝ)).mul_const
        (harmonicLowerRow E (x i) j.val))
  have hdet := KM.MinorSemigroup.det_hasDerivAt A D 0 hd
  have he : (fun a => (A a).det) = fun _ => harmonicDet E x := by
    funext a
    exact harmonic_shear_det E x a
  rw [he] at hdet
  have hz := hdet.unique (hasDerivAt_const (0 : ℝ) (harmonicDet E x))
  simpa only [A, D, zero_mul, add_zero, Matrix.updateRow, Matrix.of] using! hz

theorem iteratedSum_birth (E : Environment) (j x : ℕ) :
    iteratedSum E j (x + 1) = iteratedSum E j x +
      (E.rate x)⁻¹ * harmonicLowerRow E x j := by
  cases j with
  | zero => simp [iteratedSum, harmonicLowerRow]
  | succ j =>
    simp only [iteratedSum, harmonicLowerRow, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ite_false, Nat.add_sub_cancel, Finset.sum_range_succ]

theorem h_birth_difference (E : Environment) {N : ℕ}
    (x : Fin N → ℕ) (i : Fin N) :
    E.rate (x i) * (harmonicDet E (KM.rowJump x i) - harmonicDet E x) =
      ((Matrix.of fun k j : Fin N => iteratedSum E j.val (x k)).updateRow i
        (fun j => harmonicLowerRow E (x i) j.val)).det := by
  let A : Matrix (Fin N) (Fin N) ℝ := fun k j => iteratedSum E j.val (x k)
  let v : Fin N → ℝ := fun j => harmonicLowerRow E (x i) j.val
  have he : (Matrix.of fun k j : Fin N => iteratedSum E j.val (KM.rowJump x i k)) =
      A.updateRow i (A i + (E.rate (x i))⁻¹ • v) := by
    ext k j
    by_cases hk : k = i
    · subst k
      simp only [Matrix.of_apply, KM.rowJump, Function.update_self, Matrix.updateRow_self,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, v]
      exact iteratedSum_birth E j.val (x i)
    · simp [A, Matrix.updateRow, KM.rowJump, Function.update_apply, hk]
  change E.rate (x i) * ((Matrix.of fun k j : Fin N =>
    iteratedSum E j.val (KM.rowJump x i k)).det - A.det) = _
  rw [he, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  change E.rate (x i) * (A.det + (E.rate (x i))⁻¹ * (A.updateRow i v).det - A.det) = (A.updateRow i v).det
  field_simp [(E.rate_pos (x i)).ne']
  ring

/-- The actual independent pure-birth generator kills h_N. -/
theorem h_birth_generator_zero (E : Environment) {N : ℕ}
    (x : Fin N → ℕ) :
    (∑ i : Fin N, E.rate (x i) * (harmonicDet E (KM.rowJump x i) - harmonicDet E x)) = 0 := by
  simp_rw [h_birth_difference E]
  exact harmonic_row_shift_sum_zero E x


end DetStructures.HS
