module

public import InhomogeneousModels.FiniteRowEynardMehta

@[expose] public section

open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.FiniteRowEynardMehta

open DetStructures.EynardMehta

variable {R : Type*} [CommRing R] {n M m : ℕ}

/-- Ordered finite-window transition product over k elementary steps. -/
def advance (T : ℕ → Matrix (Fin M) (Fin M) R) (s : ℕ) : ℕ → Matrix (Fin M) (Fin M) R
  | 0 => 1
  | k + 1 => advance T s k * T (s + k + 1)

def transition (T : ℕ → Matrix (Fin M) (Fin M) R) (s t : ℕ) :
    Matrix (Fin M) (Fin M) R :=
  advance T s (t - s)

@[simp]
theorem transition_same (T : ℕ → Matrix (Fin M) (Fin M) R) (s : ℕ) :
    transition T s s = 1 := by simp [transition, advance]

theorem transition_step (T : ℕ → Matrix (Fin M) (Fin M) R) {s t : ℕ} (h : s < t) :
    transition T s t = transition T s (t - 1) * T t := by
  unfold transition
  have he : t - s = (t - 1 - s) + 1 := by omega
  rw [he, advance, show s + (t - 1 - s) + 1 = t by omega]

private theorem mul_blockTransfer {ι : Type*}
    (A : Matrix ι (LevelSite (m + 1) M) R) (T : ℕ → Matrix (Fin M) (Fin M) R)
    (i : ι) (j : LevelSite (m + 1) M) :
    (A * blockTransfer (N := m + 1) T) i j =
      if j.1.val = 0 then 0 else
        ∑ z : Fin M, A i (⟨j.1.val - 1, by have := j.1.isLt; omega⟩, z) * T j.1.val z j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : j.1.val = 0
  · rw [ite_eq_left hj]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro z _
    have hn : k.val + 1 ≠ j.1.val := by omega
    simp [blockTransfer, hn]
  · let k : Fin (m + 1) := ⟨j.1.val - 1, by have := j.1.isLt; omega⟩
    have hk : k.val + 1 = j.1.val := by dsimp [k]; omega
    rw [Finset.sum_eq_single k, ite_eq_right hj]
    · simp only [blockTransfer, hk, ↓reduceIte, k]
    · intro l _ hl
      have hn : l.val + 1 ≠ j.1.val := by
        intro he
        apply hl
        apply Fin.ext
        dsimp [k]
        omega
      simp [blockTransfer, hn]
    · simp

/-- Entrywise forward transition operator including time-diagonal identity. -/
def blockPropagator (T : ℕ → Matrix (Fin M) (Fin M) R) :
    Matrix (LevelSite (m + 1) M) (LevelSite (m + 1) M) R :=
  fun i j => if i.1.val ≤ j.1.val then transition T i.1.val j.1.val i.2 j.2 else 0

private theorem blockPropagator_nonfuture (T : ℕ → Matrix (Fin M) (Fin M) R)
    (i j : LevelSite (m + 1) M) (h : ¬i.1.val < j.1.val) :
    blockPropagator T i j = (1 : Matrix (LevelSite (m + 1) M) _ R) i j := by
  rcases i with ⟨s,x⟩
  rcases j with ⟨t,y⟩
  change ¬ s.val < t.val at h
  by_cases ht : s = t
  · subst t
    simp [blockPropagator, Matrix.one_apply, Prod.ext_iff]
  · have hge : ¬ s.val ≤ t.val := by
      intro hle
      exact ht (Fin.ext (by omega))
    have hp : (s,x) ≠ (t,y) := fun he => ht (congrArg Prod.fst he)
    simp [blockPropagator, hge, hp]

private theorem blockPropagator_equation (T : ℕ → Matrix (Fin M) (Fin M) R) :
    (blockPropagator (m := m) T) * (1 - blockTransfer T) = 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext i j
  rw [Matrix.sub_apply, mul_blockTransfer]
  by_cases h : i.1.val < j.1.val
  · have hj : j.1.val ≠ 0 := by omega
    have hprev : i.1.val ≤ j.1.val - 1 := by omega
    have hne : i ≠ j := fun he => (lt_irrefl _ (he ▸ h))
    rw [ite_eq_right hj, Matrix.one_apply_ne hne]
    simp only [blockPropagator, h.le, hprev, ↓reduceIte]
    rw [transition_step T h]
    rw [Matrix.mul_apply, sub_self]
  · rw [blockPropagator_nonfuture T i j h]
    have hprev (hj : j.1.val ≠ 0) : ¬i.1.val ≤ j.1.val - 1 := by omega
    by_cases hj : j.1.val = 0
    · simp [hj]
    · simp [hj, blockPropagator, hprev hj]

/-- The strict time-block resolvent equals the ordered transition product. -/
theorem blockPropagator_eq_resolvent (T : ℕ → Matrix (Fin M) (Fin M) R) :
    blockPropagator (m := m) T = (1 - blockTransfer (N := m + 1) T)⁻¹ := by
  have hU : IsUnit (1 - (blockTransfer (N := m + 1) T)).det :=
    blockTransfer_unperturbed_det T ▸ isUnit_one
  have he := congrArg (fun X => X * (1 - blockTransfer (N := m + 1) T)⁻¹)
    (blockPropagator_equation (m := m) T)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one, Matrix.one_mul] at he
  exact he

/-- Exact backward endpoint propagation through the same finite window. -/
def blockBackward (T : ℕ → Matrix (Fin M) (Fin M) R) (B : Matrix (Fin M) (Fin n) R) :
    Matrix (LevelSite (m + 1) M) (Fin n) R :=
  fun i j => (transition T i.1.val m * B) i.2 j

theorem blockPropagator_terminal (T : ℕ → Matrix (Fin M) (Fin M) R)
    (B : Matrix (Fin M) (Fin n) R) :
    blockPropagator (m := m) T * terminalInjection B = blockBackward T B := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last m)]
  · have hi : i.1.val ≤ m := Nat.le_of_lt_succ i.1.isLt
    simp only [blockPropagator, Fin.val_last, hi, ite_true, terminalInjection, blockBackward,
      Matrix.mul_apply]
  · intro l _ hl
    have hn : l.val ≠ m := fun he => hl (Fin.ext he)
    simp [terminalInjection, hn]
  · simp

/-- The extended kernel is the negative strict-time propagation term plus
the pair of endpoint bases contracted with the inverse Gram matrix. -/
theorem kernel_apply (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (B : Matrix (Fin M) (Fin n) R)
    (i j : LevelSite (m + 1) M) :
    kernel m A T B i j =
      (if i.1.val < j.1.val then -transition T i.1.val j.1.val i.2 j.2 else 0) +
        (blockBackward T B * (forward A T m * B)⁻¹ * blockForward A T) i j := by
  let W : Matrix (LevelSite (m + 1) M) _ R := blockTransfer T
  let Q : Matrix (LevelSite (m + 1) M) _ R := (1 - W)⁻¹
  let U : Matrix (Fin n) (LevelSite (m + 1) M) R := initialInjection A
  let V : Matrix (LevelSite (m + 1) M) (Fin n) R := terminalInjection B
  let G := extendedGram W U V
  have hW : IsUnit (1 - W).det := blockTransfer_unperturbed_det T ▸ isUnit_one
  have hneg : Q * (-W) = 1 - Q := by
    calc
      Q * (-W) = Q * ((1 - W) - 1) := by congr 1; abel
      _ = 1 - Q := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hW]
  have hH : U * Q = blockForward (m := m) A T := by
    exact (blockForward_eq_resolvent A T).symm
  have hB : Q * V = blockBackward (m := m) T B := by
    change (1 - blockTransfer T)⁻¹ * terminalInjection B = _
    rw [← blockPropagator_eq_resolvent, blockPropagator_terminal]
  have hG : G = forward A T m * B := extendedGram_eq_forward A T B
  have hAssoc : Q * (V * G⁻¹ * U * Q) = (Q * V) * G⁻¹ * (U * Q) := by
    simp only [Matrix.mul_assoc]
  change (Q * (-W + V * G⁻¹ * U * Q)) i j = _
  rw [Matrix.mul_add, hneg, hAssoc, hB, hH, hG, Matrix.add_apply, Matrix.sub_apply]
  congr 1
  change (1 : Matrix (LevelSite (m + 1) M) _ R) i j -
    ((1 - blockTransfer T)⁻¹ : Matrix (LevelSite (m + 1) M) _ R) i j = _
  rw [← blockPropagator_eq_resolvent]
  by_cases h : i.1.val < j.1.val
  · have hne : i ≠ j := fun he => (lt_irrefl _ (he ▸ h))
    simp [Matrix.one_apply_ne hne, blockPropagator, h, h.le]
  · simp [blockPropagator_nonfuture T i j h, h]

end InhomogeneousModels.FiniteRowEynardMehta
