module

public import KM.VirtualPolynomialBasis

/-! Explicit coefficient rows of the actual finite propagated virtual
basis, with the source Up signs and the distinct permanent dummy IDs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
namespace KM.PropagatedPolynomialBasis
open FiniteAlternatingEnsemble VirtualPolynomialBasis DetStructures.EynardMehta

def basis (R : Rates) (B Q d : ℕ) : Matrix (Fin d) (Fin (B + Q)) ℝ :=
  virtualBasis (phi R B Q) (injection B Q) d

theorem basis_step (R : Rates) (B Q d : ℕ) (i : Fin d) :
    basis R B Q (d + 1) i.castSucc = (basis R B Q d i) ᵥ* phi R B Q d := by
  funext a
  simp [basis, virtualBasis, Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem basis_last (R : Rates) (B Q d : ℕ) :
    basis R B Q (d + 1) (Fin.last d) = injection B Q d := by
  funext a
  simp [basis, virtualBasis]

def realBasisRow (R : Rates) (dual : Bool) (B Q n a : ℕ) : Fin (B + Q) → ℝ :=
  fun x => ((-1 : ℝ) ^ a * R.birth 0 ^ (n - a)) *
    realRow Q (coefficientRow R dual B (n - a)) x

theorem const_vecMul {B : ℕ} (c : ℝ) (v : Fin B → ℝ) (A : Matrix (Fin B) (Fin B) ℝ) :
    (fun x => c * v x) ᵥ* A = fun x => c * (v ᵥ* A) x := by
  funext x
  simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

theorem realRow_const_mul {B Q : ℕ} (c : ℝ) (v : Fin B → ℝ) :
    realRow Q (fun x => c * v x) = fun x => c * realRow Q v x := by
  funext x
  by_cases h : x.val < B <;> simp [realRow, h]

theorem realBasisRow_same {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n a : ℕ) :
    realBasisRow R false B Q n a ᵥ* paddedTransfer (sameReal R B) =
      realBasisRow R true B Q n a := by
  unfold realBasisRow
  rw [const_vecMul, padded_coefficientRow_same hR hL]

theorem realBasisRow_up {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n a : ℕ) (ha : a ≤ n) :
    realBasisRow R true B Q n a ᵥ* paddedTransfer (upReal R B) =
      realBasisRow R false B Q (n + 1) a := by
  unfold realBasisRow
  rw [const_vecMul, padded_coefficientRow_up hR hL, realRow_const_mul]
  have he : n + 1 - a = (n - a) + 1 := by omega
  funext x
  simp only [he, pow_succ]
  ring

@[simp] theorem phi_odd (R : Rates) (B Q n : ℕ) :
    phi R B Q (2 * n + 1) = paddedTransfer (sameReal R B) := by
  simp [phi, show (2 * n + 1) % 2 = 1 by omega]

@[simp] theorem phi_even_next (R : Rates) (B Q n : ℕ) :
    phi R B Q (2 * n + 2) = paddedTransfer (upReal R B) := by
  simp [phi, show (2 * n + 2) % 2 = 0 by omega]

@[simp] theorem injection_same (B Q n : ℕ) :
    injection B Q (2 * n + 1) = sameInjection B Q n := by
  simp [injection,
    show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

@[simp] theorem injection_up (B Q n : ℕ) :
    injection B Q (2 * n + 2) = upInjection B Q (n + 1) := by
  simp [injection,
    show (2 * n + 2) % 2 = 0 by omega, show (2 * n + 2) / 2 = n + 1 by omega]

/-- Actual even-index real rows and odd-index distinct dummy rows at both
alternating terminal depths. The dummy hypothesis only says that its ID is
present in the chosen finite alphabet. -/
theorem basis_rows {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n : ℕ) :
    (∀ a (ha : a ≤ n), basis R B Q (2 * n + 1) ⟨2 * a, by omega⟩ =
      realBasisRow R false B Q n a) ∧
    (∀ a (ha : a < n) (hq : a < Q), basis R B Q (2 * n + 1) ⟨2 * a + 1, by omega⟩ =
      dummyRow B ⟨a, hq⟩) ∧
    (∀ a (ha : a ≤ n), basis R B Q (2 * n + 2) ⟨2 * a, by omega⟩ =
      realBasisRow R true B Q n a) ∧
    (∀ a (ha : a ≤ n) (hq : a < Q), basis R B Q (2 * n + 2) ⟨2 * a + 1, by omega⟩ =
      dummyRow B ⟨a, hq⟩) := by
  have same (n : ℕ)
      (hoE : ∀ a (ha : a ≤ n), basis R B Q (2 * n + 1) ⟨2 * a, by omega⟩ =
        realBasisRow R false B Q n a)
      (hoO : ∀ a (ha : a < n) (hq : a < Q), basis R B Q (2 * n + 1) ⟨2 * a + 1, by omega⟩ =
        dummyRow B ⟨a, hq⟩) :
      (∀ a (ha : a ≤ n), basis R B Q (2 * n + 2) ⟨2 * a, by omega⟩ =
        realBasisRow R true B Q n a) ∧
      (∀ a (ha : a ≤ n) (hq : a < Q), basis R B Q (2 * n + 2) ⟨2 * a + 1, by omega⟩ =
        dummyRow B ⟨a, hq⟩) := by
    constructor
    · intro a ha
      change basis R B Q ((2 * n + 1) + 1) (⟨2 * a, by omega⟩ : Fin (2 * n + 1)).castSucc = _
      rw [basis_step, hoE a ha, phi_odd]
      exact realBasisRow_same hR hL B Q n a
    · intro a ha hq
      by_cases he : a = n
      · subst a
        change basis R B Q ((2 * n + 1) + 1) (Fin.last (2 * n + 1)) = _
        rw [basis_last, injection_same]
        exact sameInjection_eq hq
      · have ha' : a < n := by omega
        change basis R B Q ((2 * n + 1) + 1) (⟨2 * a + 1, by omega⟩ : Fin (2 * n + 1)).castSucc = _
        rw [basis_step, hoO a ha' hq, phi_odd, dummyRow_vecMul_padded]
  induction n with
  | zero =>
    have hoE : ∀ a (ha : a ≤ 0), basis R B Q 1 ⟨2 * a, by omega⟩ =
        realBasisRow R false B Q 0 a := by
      intro a ha
      have he : a = 0 := by omega
      subst a
      change basis R B Q (0 + 1) (Fin.last 0) = _
      rw [basis_last]
      change initialInjection B Q = _
      rw [initialInjection_eq hR hL]
      funext x
      simp [realBasisRow]
    have hoO : ∀ a (ha : a < 0) (hq : a < Q), basis R B Q 1 ⟨2 * a + 1, by omega⟩ =
        dummyRow B ⟨a, hq⟩ := by intros; omega
    exact ⟨hoE, hoO, (same 0 hoE hoO).1, (same 0 hoE hoO).2⟩
  | succ n ih =>
    have hoE : ∀ a (ha : a ≤ n + 1), basis R B Q (2 * (n + 1) + 1) ⟨2 * a, by omega⟩ =
        realBasisRow R false B Q (n + 1) a := by
      intro a ha
      by_cases he : a = n + 1
      · subst a
        change basis R B Q ((2 * n + 2) + 1) (Fin.last (2 * n + 2)) = _
        rw [basis_last, injection_up, upInjection_eq hR hL]
        funext x
        simp [realBasisRow]
      · have ha' : a ≤ n := by omega
        change basis R B Q ((2 * n + 2) + 1) (⟨2 * a, by omega⟩ : Fin (2 * n + 2)).castSucc = _
        rw [basis_step, ih.2.2.1 a ha', phi_even_next]
        exact realBasisRow_up hR hL B Q n a ha'
    have hoO : ∀ a (ha : a < n + 1) (hq : a < Q),
        basis R B Q (2 * (n + 1) + 1) ⟨2 * a + 1, by omega⟩ = dummyRow B ⟨a, hq⟩ := by
      intro a ha hq
      have ha' : a ≤ n := by omega
      change basis R B Q ((2 * n + 2) + 1) (⟨2 * a + 1, by omega⟩ : Fin (2 * n + 2)).castSucc = _
      rw [basis_step, ih.2.2.2 a ha' hq, phi_even_next, dummyRow_vecMul_padded]
    exact ⟨hoE, hoO, (same (n + 1) hoE hoO).1, (same (n + 1) hoE hoO).2⟩

theorem original_even {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n a : ℕ) (ha : a ≤ n) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 1) ⟨2 * a, by omega⟩ =
      realBasisRow R false B Q n a := (basis_rows hR hL B Q n).1 a ha

theorem original_odd {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n a : ℕ) (ha : a < n) (hq : a < Q) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 1) ⟨2 * a + 1, by omega⟩ =
      dummyRow B ⟨a, hq⟩ := (basis_rows hR hL B Q n).2.1 a ha hq

theorem dual_even {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n a : ℕ) (ha : a ≤ n) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 2) ⟨2 * a, by omega⟩ =
      realBasisRow R true B Q n a := (basis_rows hR hL B Q n).2.2.1 a ha

theorem dual_odd {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n a : ℕ) (ha : a ≤ n) (hq : a < Q) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 2) ⟨2 * a + 1, by omega⟩ =
      dummyRow B ⟨a, hq⟩ := (basis_rows hR hL B Q n).2.2.2 a ha hq

/-- Source-facing even-row formula, indexed by the actual virtual row. -/
theorem original_row_even {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n : ℕ) (i : Fin (2 * n + 1)) (hi : i.val % 2 = 0) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 1) i =
      fun x => ((-1 : ℝ) ^ (i.val / 2) * R.birth 0 ^ (n - i.val / 2)) *
        realRow Q (coefficientRow R false B (n - i.val / 2)) x := by
  have ha : i.val / 2 ≤ n := by have := i.isLt; omega
  have he : i = (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * n + 1)) :=
    Fin.ext (by change i.val = 2 * (i.val / 2); omega)
  exact (congrArg (basis R B Q (2 * n + 1)) he).trans
    ((basis_rows hR hL B Q n).1 (i.val / 2) ha)

theorem dual_row_even {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n : ℕ) (i : Fin (2 * n + 2)) (hi : i.val % 2 = 0) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 2) i =
      fun x => ((-1 : ℝ) ^ (i.val / 2) * R.birth 0 ^ (n - i.val / 2)) *
        realRow Q (coefficientRow R true B (n - i.val / 2)) x := by
  have ha : i.val / 2 ≤ n := by have := i.isLt; omega
  have he : i = (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * n + 2)) :=
    Fin.ext (by change i.val = 2 * (i.val / 2); omega)
  exact (congrArg (basis R B Q (2 * n + 2)) he).trans
    ((basis_rows hR hL B Q n).2.2.1 (i.val / 2) ha)

/-- Source-facing odd-row formula; all entries are the literal delta at
the distinct site `B + i/2`. -/
theorem original_row_odd {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n : ℕ) (hQ : n ≤ Q)
    (i : Fin (2 * n + 1)) (hi : i.val % 2 = 1) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 1) i =
      dummyRow B (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin Q) := by
  have ha : i.val / 2 < n := by have := i.isLt; omega
  have hq : i.val / 2 < Q := by omega
  have he : i = (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * n + 1)) :=
    Fin.ext (by change i.val = 2 * (i.val / 2) + 1; omega)
  exact (congrArg (basis R B Q (2 * n + 1)) he).trans
    ((basis_rows hR hL B Q n).2.1 (i.val / 2) ha hq)

theorem dual_row_odd {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B Q n : ℕ) (hQ : n + 1 ≤ Q)
    (i : Fin (2 * n + 2)) (hi : i.val % 2 = 1) :
    virtualBasis (phi R B Q) (injection B Q) (2 * n + 2) i =
      dummyRow B (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin Q) := by
  have ha : i.val / 2 ≤ n := by have := i.isLt; omega
  have hq : i.val / 2 < Q := by omega
  have he : i = (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * n + 2)) :=
    Fin.ext (by change i.val = 2 * (i.val / 2) + 1; omega)
  exact (congrArg (basis R B Q (2 * n + 2)) he).trans
    ((basis_rows hR hL B Q n).2.2.2 (i.val / 2) ha hq)

#print axioms basis_rows
#print axioms original_row_even
#print axioms original_row_odd
#print axioms dual_row_even
#print axioms dual_row_odd

end KM.PropagatedPolynomialBasis
