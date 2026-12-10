module

public import InhomogeneousModels.EdgeLinkInverseDeterminant

/-! Proposition9.4, arXiv:2310.18055v2 pp77–78. The left-inverse determinant
contractions are actual absolutely convergent sums on the strict intermediate
chamber. The forward determinant hats' edge-fibre interpretation is the
separate Proposition9.2, not an input of this calculation. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels
namespace EdgeLinkInverse

/-- Countable Cauchy–Binet with finite inverse-power rows. This is the
orientation singled out by the source's footnote21; no reversed contraction
or extra identity on the forward hats is assumed. -/
theorem determinant_contraction {n : ℕ} (D F : ℕ → ℕ → ℂ)
    (hD : ∀ p x y, x+p<y → kernelPower D p x y = 0)
    (x y p q : Fin n → ℕ) :
    HasSum (fun v : W n =>
      Matrix.det (fun i j : Fin n => kernelPower D (p i) (x i) (v.val j)) *
      Matrix.det (fun i j : Fin n => kernelPower F (q j) (v.val i) (y j)))
      (Matrix.det (fun i j : Fin n => compose (kernelPower D (p i)) (kernelPower F (q j)) (x i) (y j))) := by
  let A : Matrix (Fin n) ℕ ℂ := fun i z => kernelPower D (p i) (x i) z
  let B : Matrix ℕ (Fin n) ℂ := fun z j => kernelPower F (q j) z (y j)
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => ∑' z, A i z * B z j
  have hzero (i : Fin n) (z : ℕ) (hz : z ∉ Finset.range (x i+p i+1)) : A i z = 0 :=
    hD (p i) (x i) z (by have := Finset.mem_range.not.mp hz; omega)
  have hs (i j : Fin n) : Summable (fun z => A i z * B z j) :=
    summable_of_ne_finset_zero (s := Finset.range (x i+p i+1)) (by
      intro z hz; rw [hzero i z hz,zero_mul])
  have hn (i j : Fin n) : Summable (fun z => ‖A i z * B z j‖) :=
    summable_of_ne_finset_zero (s := Finset.range (x i+p i+1)) (by
      intro z hz; rw [hzero i z hz,zero_mul,norm_zero])
  exact ComplexCauchyBinet.determinant_comp A B M (fun i j => (hs i j).hasSum) hn

end EdgeLinkInverse

/-- Proposition9.4 for the right strict chamber, as a genuine `HasSum`. -/
theorem proposition94_right (a : Rates) {N : ℕ} (x y : W (N+1)) :
    HasSum (fun v : W (N+1) => inverseRightHat a x v * forwardRightHat a v y) (delta x y : ℂ) := by
  have h := EdgeLinkInverse.determinant_contraction (psiRightInv a) (psiRight a)
    (EdgeLinkInverse.rightInvPower_zero_of_large a) x.val y.val
    (fun i => N-i.val) (fun j => N-j.val)
  rw [show (Matrix.det (fun i j : Fin (N+1) =>
      compose (kernelPower (psiRightInv a) (N-i.val)) (kernelPower (psiRight a) (N-j.val))
        (x.val i) (y.val j))) = delta x y from EdgeLinkInverse.rightMatrix_det a x y] at h
  exact h

/-- Proposition9.4 for the left weak chamber, including boundary zero and
repeated weak coordinates. The intermediate top row remains strict. -/
theorem proposition94_left (a : Rates) {N : ℕ} (x y : WeakW (N+1)) :
    HasSum (fun v : W (N+1) => inverseLeftHat a x v * forwardLeftHat a v y) (delta x y : ℂ) := by
  have h := EdgeLinkInverse.determinant_contraction (psiLeftInv a) (psiLeft a)
    (EdgeLinkInverse.leftInvPower_zero_of_large a) x.val y.val
    (fun i => i.val) (fun j => j.val)
  rw [show (Matrix.det (fun i j : Fin (N+1) =>
      compose (kernelPower (psiLeftInv a) i.val) (kernelPower (psiLeft a) j.val)
        (x.val i) (y.val j))) = delta x y from EdgeLinkInverse.leftMatrix_det a x y] at h
  exact h

theorem inverseRightHat_forwardRightHat (a : Rates) {N : ℕ} (x y : W (N+1)) :
    (∑' v : W (N+1), inverseRightHat a x v * forwardRightHat a v y) = (delta x y : ℂ) :=
  (proposition94_right a x y).tsum_eq

theorem inverseLeftHat_forwardLeftHat (a : Rates) {N : ℕ} (x y : WeakW (N+1)) :
    (∑' v : W (N+1), inverseLeftHat a x v * forwardLeftHat a v y) = (delta x y : ℂ) :=
  (proposition94_left a x y).tsum_eq

end InhomogeneousModels
