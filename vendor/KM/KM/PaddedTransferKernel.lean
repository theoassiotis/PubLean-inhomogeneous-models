module

public import KM.BlockResolventProduct
public import KM.ActualGramLimit
public import KM.CountableBackwardPropagation

/-! Real-site entries of the actual padded transfer resolvent and terminal
propagation. Dummy sites remain distinct identity coordinates; none is an
observed particle. All matrices and products retain their actual bodies. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
namespace KM.PaddedTransferKernel
open FiniteAlternatingEnsemble FiniteTransferPropagation
open DetStructures.EynardMehta SpectralCoefficients

@[simp] theorem paddedTransfer_real {B Q : ℕ} (A : Matrix (Fin B) (Fin B) ℝ)
    (a b : Fin B) : paddedTransfer (Q := Q) A (Fin.castAdd Q a) (Fin.castAdd Q b) = A a b := by
  simp [paddedTransfer, a.isLt, b.isLt]

@[simp] theorem paddedTransfer_real_dummy {B Q : ℕ} (A : Matrix (Fin B) (Fin B) ℝ)
    (a : Fin B) (b : Fin Q) : paddedTransfer A (Fin.castAdd Q a) (Fin.natAdd B b) = 0 := by
  simp [paddedTransfer, a.isLt]

@[simp] theorem paddedTransfer_dummy_real {B Q : ℕ} (A : Matrix (Fin B) (Fin B) ℝ)
    (a : Fin Q) (b : Fin B) : paddedTransfer A (Fin.natAdd B a) (Fin.castAdd Q b) = 0 := by
  have hn : Fin.natAdd B a ≠ Fin.castAdd Q b := by
    intro h
    have he := congrArg Fin.val h
    have hb := b.isLt
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he
    omega
  simp [paddedTransfer, hn]

@[simp] theorem paddedTransfer_dummy {B Q : ℕ} (A : Matrix (Fin B) (Fin B) ℝ)
    (a b : Fin Q) : paddedTransfer A (Fin.natAdd B a) (Fin.natAdd B b) =
      if a = b then 1 else 0 := by
  simp [paddedTransfer, Fin.ext_iff]

theorem paddedTransfer_mul {B Q : ℕ} (A C : Matrix (Fin B) (Fin B) ℝ) :
    paddedTransfer (Q := Q) A * paddedTransfer C = paddedTransfer (A * C) := by
  ext a b
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => simp [Matrix.mul_apply, Fin.sum_univ_add]
    | right b => simp [Matrix.mul_apply, Fin.sum_univ_add]
  | right a =>
    induction b using Fin.addCases with
    | left b => simp [Matrix.mul_apply, Fin.sum_univ_add]
    | right b => simp [Matrix.mul_apply, Fin.sum_univ_add]

@[simp] theorem paddedTransfer_one (B Q : ℕ) :
    paddedTransfer (Q := Q) (1 : Matrix (Fin B) (Fin B) ℝ) = 1 := by
  ext a b
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => simp [Matrix.one_apply, Fin.ext_iff]
    | right b => simp [Matrix.one_apply, Fin.ext_iff]; omega
  | right a =>
    induction b using Fin.addCases with
    | left b => simp [Matrix.one_apply, Fin.ext_iff]; omega
    | right b => simp [Matrix.one_apply, Fin.ext_iff]

theorem phi_product (R : Rates) (B Q l m : ℕ) :
    matrixProduct (fun k => phi R B Q (k + 1)) l m =
      paddedTransfer (Q := Q) (product R B l m) := by
  induction m generalizing l with
  | zero => simp [matrixProduct, product]
  | succ m ih =>
    rw [matrixProduct, ih, product_succ, ← paddedTransfer_mul]
    rfl

theorem resolvent_real (R : Rates) (B Q d : ℕ) (l k : Fin d) (x y : Fin B) :
    ((1 - blockTransfer (N := d) (phi R B Q))⁻¹ :
      Matrix (LevelSite d (B + Q)) (LevelSite d (B + Q)) ℝ)
      (l, Fin.castAdd Q x) (k, Fin.castAdd Q y) =
        if l.val ≤ k.val then product R B l.val (k.val - l.val) x y else 0 := by
  rw [resolvent_apply]
  split_ifs <;> simp only [phi_product, paddedTransfer_real]

theorem resolvent_real_dummy (R : Rates) (B Q d : ℕ) (l k : Fin d) (x : Fin B) (y : Fin Q) :
    ((1 - blockTransfer (N := d) (phi R B Q))⁻¹ :
      Matrix (LevelSite d (B + Q)) (LevelSite d (B + Q)) ℝ)
      (l, Fin.castAdd Q x) (k, Fin.natAdd B y) = 0 := by
  rw [resolvent_apply]
  split_ifs <;> simp only [phi_product, paddedTransfer_real_dummy]

/-- The actual terminal propagation at a real observation is precisely a
finite real-site transfer/moment sum. Dummy terminal columns contribute zero. -/
theorem resolvent_terminal (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (B Q n d : ℕ) (hd : 0 < d) (l : Fin d) (x : Fin B) (j : Fin d) :
    (((1 - blockTransfer (N := d) (phi E.rates B Q))⁻¹) *
      blockTerminal (fun (a : Fin (B + Q)) (k : Fin d) => ActualGramLimit.terminalEntry E dual t B n a k.val))
      (l, Fin.castAdd Q x) j =
        if j.val < n + 1 then
          ∑ b : Fin B, product E.rates B l.val (d - 1 - l.val) x b *
            moment E dual t (Polynomial.X ^ j.val) b.val
        else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  let k : Fin d := ⟨d - 1, by omega⟩
  have hk : k.val + 1 = d := by dsimp [k]; omega
  rw [Finset.sum_eq_single k]
  · simp only [blockTerminal, hk, ite_true]
    rw [Fin.sum_univ_add]
    simp_rw [resolvent_real, resolvent_real_dummy]
    have hl : l.val ≤ k.val := by have := l.isLt; dsimp [k]; omega
    simp only [hl, ite_true, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases hj : j.val < n + 1
    · simp [ActualGramLimit.terminalEntry, hj, k]
    · have hn (b : Fin B) : b.val ≠ B + (j.val - (n + 1)) := by have := b.isLt; omega
      simp [ActualGramLimit.terminalEntry, hj, hn]
  · intro a _ ha
    have hn : a.val + 1 ≠ d := by
      intro he
      apply ha
      apply Fin.ext
      dsimp [k]
      omega
    simp [blockTerminal, hn]
  · intro hn
    exact (hn (Finset.mem_univ k)).elim

theorem resolvent_terminal_backward (E : BoundedPaths.Environment) (t : ℝ)
    (B Q n d : ℕ) (hd : 0 < d) (l : Fin d) (x : Fin B) (j : Fin d) :
    (((1 - blockTransfer (N := d) (phi E.rates B Q))⁻¹) *
      blockTerminal (fun (a : Fin (B + Q)) (k : Fin d) =>
        ActualGramLimit.terminalEntry E (WeightedTransferBounds.parity (d - 1)) t B n a k.val))
      (l, Fin.castAdd Q x) j =
        if j.val < n + 1 then
          CountableBackwardPropagation.finiteBackward E B l.val (d - 1 - l.val) t
            (Polynomial.X ^ j.val) x.val
        else 0 := by
  rw [resolvent_terminal E _ t B Q n d hd]
  have he : l.val + (d - 1 - l.val) = d - 1 := by have := l.isLt; omega
  simp only [CountableBackwardPropagation.finiteBackward, dite_eq_left x.isLt, he]

theorem original_resolvent_terminal (E : BoundedPaths.Environment) (t : ℝ)
    (B Q n : ℕ) (l : Fin (2 * n + 1)) (x : Fin B) (j : Fin (2 * n + 1)) :
    (((1 - blockTransfer (N := 2 * n + 1) (phi E.rates B Q))⁻¹) *
      blockTerminal (originalTerminal E t B Q n)) (l, Fin.castAdd Q x) j =
        if j.val < n + 1 then
          CountableBackwardPropagation.finiteBackward E B l.val (2 * n - l.val) t
            (Polynomial.X ^ j.val) x.val
        else 0 := by
  have hp : WeightedTransferBounds.parity (2 * n + 1 - 1) = false := by
    simp only [WeightedTransferBounds.parity]
    have hn : (2 * n + 1 - 1) % 2 ≠ 1 := by omega
    simp only [hn, decide_false]
  have hT : originalTerminal E t B Q n = fun a j =>
      ActualGramLimit.terminalEntry E (WeightedTransferBounds.parity (2 * n + 1 - 1)) t B n a j.val := by
    ext a j
    rw [hp]
    exact ActualGramLimit.originalTerminal_entry E t B Q n a j
  rw [hT, resolvent_terminal_backward E t B Q n (2 * n + 1) (by omega)]
  simp only [Nat.add_sub_cancel]

theorem dual_resolvent_terminal (E : BoundedPaths.Environment) (t : ℝ)
    (B Q n : ℕ) (l : Fin (2 * n + 2)) (x : Fin B) (j : Fin (2 * n + 2)) :
    (((1 - blockTransfer (N := 2 * n + 2) (phi E.rates B Q))⁻¹) *
      blockTerminal (dualTerminal E t B Q n)) (l, Fin.castAdd Q x) j =
        if j.val < n + 1 then
          CountableBackwardPropagation.finiteBackward E B l.val (2 * n + 1 - l.val) t
            (Polynomial.X ^ j.val) x.val
        else 0 := by
  have hp : WeightedTransferBounds.parity (2 * n + 2 - 1) = true := by
    simp only [WeightedTransferBounds.parity]
    have hn : (2 * n + 2 - 1) % 2 = 1 := by omega
    simp only [hn, decide_true]
  have hT : dualTerminal E t B Q n = fun a j =>
      ActualGramLimit.terminalEntry E (WeightedTransferBounds.parity (2 * n + 2 - 1)) t B n a j.val := by
    ext a j
    rw [hp]
    exact ActualGramLimit.dualTerminal_entry E t B Q n a j
  rw [hT, resolvent_terminal_backward E t B Q n (2 * n + 2) (by omega)]
  have hn : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  rw [hn]

end KM.PaddedTransferKernel
