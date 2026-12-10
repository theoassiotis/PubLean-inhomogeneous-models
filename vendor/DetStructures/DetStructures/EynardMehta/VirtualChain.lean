module
public import DetStructures.EynardMehta.Bordered

/-! Actual finite chains with increasing particle counts and virtual rows.
The partition reduction is proved by the bordered Cauchy--Binet identity;
this module does not claim the multilevel correlation kernel. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

abbrev FiniteConfiguration (n M : ℕ) := KM.FiniteCauchyBinet.Increasing n M

def VirtualChain (M : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => VirtualChain M n × FiniteConfiguration (n+1) M

instance virtualChain_fintype (M : ℕ) : (n : ℕ) → Fintype (VirtualChain M n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ (virtualChain_fintype M n) inferInstance

def emptyConfiguration (M : ℕ) : FiniteConfiguration 0 M :=
  ⟨Fin.elim0, fun i => Fin.elim0 i⟩

def chainTop (M : ℕ) : (n : ℕ) → VirtualChain M n → FiniteConfiguration n M
  | 0, _ => emptyConfiguration M
  | _+1, q => q.2

variable {R : Type*} [CommRing R]

/-- Actual transition determinant with the virtual row last. -/
def virtualTransition {n M : ℕ} (φ : Matrix (Fin M) (Fin M) R) (v : Fin M → R)
    (y : FiniteConfiguration n M) (x : FiniteConfiguration (n+1) M) : R :=
  (borderRow (φ.submatrix y.val x.val) (fun j => v (x.val j))).det

/-- The literal product of transition determinants, including the initial
virtual-to-one-particle row. Taking `v 0 = 1` gives the source convention. -/
def chainWeight {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R) (v : ℕ → Fin M → R) :
    (n : ℕ) → VirtualChain M n → R
  | 0, _ => 1
  | n+1, q => chainWeight φ v n q.1 * virtualTransition (φ n) (v n) (chainTop M n q.1) q.2

/-- Actual propagated virtual-row basis; the new virtual row is appended last. -/
def virtualBasis {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R) (v : ℕ → Fin M → R) :
    (n : ℕ) → Matrix (Fin n) (Fin M) R
  | 0 => fun i => Fin.elim0 i
  | n+1 => Fin.lastCases (v n) (fun i => (virtualBasis φ v n * φ n) i)

theorem virtualBasis_minor {M n : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (x : FiniteConfiguration (n+1) M) :
    (virtualBasis φ v (n+1)).submatrix id x.val =
      borderRow (virtualBasis φ v n * (φ n).submatrix id x.val) (fun j => v n (x.val j)) := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [virtualBasis]
  | cast i => simp [virtualBasis, Matrix.mul_apply]

/-- Integrating the actual finite virtual-row chain produces the determinant
of the propagated virtual basis, for every terminal test function. -/
theorem sum_chain_test {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (n : ℕ) (F : FiniteConfiguration n M → R) :
    (∑ q : VirtualChain M n, chainWeight φ v n q * F (chainTop M n q)) =
      ∑ x : FiniteConfiguration n M, ((virtualBasis φ v n).submatrix id x.val).det * F x := by
  induction n with
  | zero =>
    have hx (x : FiniteConfiguration 0 M) : x = emptyConfiguration M := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    rw [Finset.sum_eq_single (emptyConfiguration M)]
    · simp [chainWeight, chainTop, virtualBasis, VirtualChain, Matrix.det_isEmpty]
    · intro x _ hn
      exact (hn (hx x)).elim
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  | succ n ih =>
    change (∑ q : VirtualChain M n × FiniteConfiguration (n+1) M,
      (chainWeight φ v n q.1 * virtualTransition (φ n) (v n) (chainTop M n q.1) q.2) * F q.2) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have hi := ih (fun y => virtualTransition (φ n) (v n) y x * F x)
    have hre : (∑ q : VirtualChain M n,
        (chainWeight φ v n q * virtualTransition (φ n) (v n) (chainTop M n q) x) * F x) =
        ∑ y : FiniteConfiguration n M,
          ((virtualBasis φ v n).submatrix id y.val).det *
            (virtualTransition (φ n) (v n) y x * F x) := by
      simpa only [mul_assoc] using hi
    rw [hre]
    trans (∑ y : FiniteConfiguration n M,
      ((virtualBasis φ v n).submatrix id y.val).det * virtualTransition (φ n) (v n) y x) * F x
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    · have hcb := bordered_cauchyBinet (virtualBasis φ v n) ((φ n).submatrix id x.val)
        (fun j => v n (x.val j))
      have ht (y : FiniteConfiguration n M) : virtualTransition (φ n) (v n) y x =
          (borderRow (((φ n).submatrix id x.val).submatrix y.val id) (fun j => v n (x.val j))).det := by
        rfl
      simp only [ht] at *
      rw [hcb, ← virtualBasis_minor]

/-- The actual full finite-chain partition function is the terminal pairing
of propagated virtual basis with the terminal determinant. -/
theorem virtual_chain_partition {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v : ℕ → Fin M → R) (n : ℕ) (Ψ : Matrix (Fin M) (Fin n) R) :
    (∑ q : VirtualChain M n,
      chainWeight φ v n q * (Ψ.submatrix (chainTop M n q).val id).det) =
      (virtualBasis φ v n * Ψ).det := by
  have h := sum_chain_test φ v n (fun x => (Ψ.submatrix x.val id).det)
  exact h.trans (FiniteCauchyBinet.determinant_comp (virtualBasis φ v n) Ψ).symm

end DetStructures.EynardMehta
