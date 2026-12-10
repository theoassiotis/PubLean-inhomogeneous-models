module
public import DetStructures.EynardMehta.VirtualChain
public import DetStructures.Uniformization

/-! The exact generating partition function for the finite increasing-count
virtual-row ensemble. Identifying its multilevel Fredholm kernel remains a
separate obligation; this file does not assume that conclusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta
variable {R : Type*} [CommRing R]

/-- Multiply every observed site factor over the actual increasing chain. -/
def chainObservable {M : ℕ} (g : ℕ → Fin M → R) : (n : ℕ) → VirtualChain M n → R
  | 0, _ => 1
  | n+1, q => chainObservable g n q.1 * ∏ j, (1 + g (n+1) (q.2.val j))

/-- Perturb each real transition at its observed target site. -/
def perturbTransition {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (g : ℕ → Fin M → R) (n : ℕ) : Matrix (Fin M) (Fin M) R :=
  fun x y => φ n x y * (1 + g (n+1) y)

/-- The virtual row receives the same target-site perturbation. -/
def perturbVirtual {M : ℕ} (v g : ℕ → Fin M → R) (n : ℕ) (y : Fin M) : R :=
  v n y * (1 + g (n+1) y)

theorem virtualTransition_perturb {M n : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v g : ℕ → Fin M → R) (y : FiniteConfiguration n M) (x : FiniteConfiguration (n+1) M) :
    virtualTransition (perturbTransition φ g n) (perturbVirtual v g n) y x =
      virtualTransition (φ n) (v n) y x * ∏ j, (1 + g (n+1) (x.val j)) := by
  unfold virtualTransition
  have hm : borderRow ((perturbTransition φ g n).submatrix y.val x.val)
      (fun j => perturbVirtual v g n (x.val j)) =
      Matrix.of (fun i j => (1 + g (n+1) (x.val j)) *
        borderRow ((φ n).submatrix y.val x.val) (fun j => v n (x.val j)) i j) := by
    ext i j
    induction i using Fin.lastCases with
    | last => simp [perturbVirtual, mul_comm]
    | cast i => simp [perturbTransition, mul_comm]
  rw [hm, Matrix.det_mul_row, mul_comm]

theorem chainWeight_perturb {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v g : ℕ → Fin M → R) (n : ℕ) (q : VirtualChain M n) :
    chainWeight (perturbTransition φ g) (perturbVirtual v g) n q =
      chainWeight φ v n q * chainObservable g n q := by
  induction n with
  | zero => simp [chainWeight, chainObservable]
  | succ n ih =>
    change chainWeight (perturbTransition φ g) (perturbVirtual v g) n q.1 *
      virtualTransition (perturbTransition φ g n) (perturbVirtual v g n) (chainTop M n q.1) q.2 = _
    rw [ih, virtualTransition_perturb]
    simp only [chainWeight, chainObservable]
    ring

/-- The full finite virtual-row multiplicative generating function is a
single terminal pairing determinant with genuinely perturbed transitions. -/
theorem virtual_chain_generating {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) R)
    (v g : ℕ → Fin M → R) (n : ℕ) (Ψ : Matrix (Fin M) (Fin n) R) :
    (∑ q : VirtualChain M n,
      (chainWeight φ v n q * (Ψ.submatrix (chainTop M n q).val id).det) * chainObservable g n q) =
      (virtualBasis (perturbTransition φ g) (perturbVirtual v g) n * Ψ).det := by
  have h := virtual_chain_partition (perturbTransition φ g) (perturbVirtual v g) n Ψ
  rw [← h]
  apply Finset.sum_congr rfl
  intro q _
  rw [chainWeight_perturb]
  ring

/-- The actual normalized finite virtual-row ensemble. -/
def virtualEnsemble {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (v : ℕ → Fin M → ℝ) (n : ℕ) (Ψ : Matrix (Fin M) (Fin n) ℝ)
    (q : VirtualChain M n) : ℝ :=
  (chainWeight φ v n q * (Ψ.submatrix (chainTop M n q).val id).det) /
    (virtualBasis φ v n * Ψ).det

theorem virtualEnsemble_countingProbability {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (v : ℕ → Fin M → ℝ) (n : ℕ) (Ψ : Matrix (Fin M) (Fin n) ℝ)
    (hZ : (virtualBasis φ v n * Ψ).det ≠ 0)
    (hnonneg : ∀ q, 0 ≤ virtualEnsemble φ v n Ψ q) :
    CountingProbability (virtualEnsemble φ v n Ψ) := by
  refine ⟨hnonneg, (hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype]
  unfold virtualEnsemble
  rw [← Finset.sum_div, virtual_chain_partition, div_self hZ]

/-- The expectation generating function of the honest positive finite
virtual-row ensemble, with its actual nonzero partition normalization. -/
theorem virtualEnsemble_generating {M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (v g : ℕ → Fin M → ℝ) (n : ℕ) (Ψ : Matrix (Fin M) (Fin n) ℝ) :
    (∑ q : VirtualChain M n, virtualEnsemble φ v n Ψ q * chainObservable g n q) =
      (virtualBasis (perturbTransition φ g) (perturbVirtual v g) n * Ψ).det /
        (virtualBasis φ v n * Ψ).det := by
  unfold virtualEnsemble
  have he (q : VirtualChain M n) :
      ((chainWeight φ v n q * (Ψ.submatrix (chainTop M n q).val id).det) /
        (virtualBasis φ v n * Ψ).det) * chainObservable g n q =
      ((chainWeight φ v n q * (Ψ.submatrix (chainTop M n q).val id).det) * chainObservable g n q) /
        (virtualBasis φ v n * Ψ).det := by ring
  simp_rw [he]
  rw [← Finset.sum_div, virtual_chain_generating]

end DetStructures.EynardMehta
