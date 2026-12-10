module

public import InhomogeneousModels.BlockToeplitz
public import InhomogeneousModels.FiniteRowEynardMehta
public import InhomogeneousModels.RowDeterminant

/-! Section 13, equations (129),(136). We write L=m+2, so there are exactly
m+1 FREE intermediate rows, each of cardinality pN. Endpoints are κ and pM+κ.
No virtual rows, Gibbs links, or scalar c=0 interpretation are introduced. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzBridge
open BlockToeplitz

abbrev History (n m : ℕ) := Fin (m+1) → W n

/-- The fixed terminal row in (129), indexed from zero. -/
def terminalRow (n shift : ℕ) : W n :=
  ⟨fun i => shift+i.val,fun _ _ hij => Nat.add_lt_add_left hij shift⟩

/-- A fixed-cardinality determinant of the flattened block operator. -/
def rowMinor {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : Symbol d)
    {n : ℕ} (x y : W n) : ℂ :=
  Matrix.det (Matrix.of (fun i j => flat a C f (x.val i) (y.val j)))

/-- The first determinant and the chronological interior determinants in
(129). The final fixed endpoint determinant is added by weight. -/
def prefixWeight {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    {n : ℕ} (start : W n) : (m : ℕ) → History n m → ℂ
  | 0,h => rowMinor a C (f 0) start (h 0)
  | m+1,h => prefixWeight a C f start m (h ∘ Fin.castSucc) *
      rowMinor a C (f (m+1)) (h (Fin.last m).castSucc) (h (Fin.last (m+1)))

/-- Exact unnormalized bridge weight (129): pN particles, free times
1,…,m+1, and the final fixed row pM+κ at time L=m+2. -/
def weight {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    (N M m : ℕ) (h : History (d*N) m) : ℂ :=
  prefixWeight a C f (packedRow (d*N)) m h *
    rowMinor a C (f (m+1)) (h (Fin.last m)) (terminalRow (d*N) (d*M))

/-- Chronological symbol product f₀⋯f_k. Matrix factors are never reordered. -/
def symbolPrefix {d : ℕ} (f : ℕ → Symbol d) : ℕ → Symbol d
  | 0 => f 0
  | k+1 => fun z => symbolPrefix f k z * f (k+1) z

/-- Literal chronological operator composition T_f₀⋯T_fₖ in (136). -/
def kernelPrefix {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) :
    ℕ → ℕ → ℕ → ℂ
  | 0 => flat a C (f 0)
  | k+1 => compose (kernelPrefix a C f k) (flat a C (f (k+1)))

/-- Exactly the finite holomorphy window of the source, with no condition
on unused future symbols. -/
def HolomorphicPrefix {d : ℕ} (R : ℝ) (f : ℕ → Symbol d) (last : ℕ) : Prop :=
  ∀ r, r≤last → Holomorphic R (f r)

/-- Definition13.12, equation (136), in the literal flattened coordinates. -/
def gram {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    (N M m : ℕ) : Matrix (Fin (d*N)) (Fin (d*N)) ℂ :=
  Matrix.of (fun κ μ => flat a C (symbolPrefix f (m+1)) κ.val (d*M+μ.val))

/-- The exact finite spatial cutoff: the final endpoint occupies the first
M+N blocks, each with d residue coordinates. -/
def cutoff (d N M : ℕ) : ℕ := d*(M+N)

theorem terminal_lt_cutoff (d N M : ℕ) (i : Fin (d*N)) :
    (terminalRow (d*N) (d*M)).val i<cutoff d N M := by
  change d*M+i.val<d*(M+N)
  rw [Nat.mul_add]
  exact Nat.add_lt_add_left i.isLt _

theorem holomorphic_mul {d : ℕ} {R : ℝ} {f g : Symbol d}
    (hf : Holomorphic R f) (hg : Holomorphic R g) : Holomorphic R (fun z => f z*g z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum (fun k _ => (hf i k).mul (hg k j))

theorem holomorphic_symbolPrefix {d : ℕ} {R : ℝ} {f : ℕ → Symbol d} {k : ℕ}
    (hf : HolomorphicPrefix R f k) : Holomorphic R (symbolPrefix f k) := by
  induction k with
  | zero => exact hf 0 le_rfl
  | succ k ih =>
    exact holomorphic_mul (ih (fun r hr => hf r hr.step)) (hf (k+1) le_rfl)

/-- The literal product form of the prefix in (129). -/
theorem prefixWeight_eq_product {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → Symbol d) {n : ℕ} (start : W n) (m : ℕ) (h : History n m) :
    prefixWeight a C f start m h=rowMinor a C (f 0) start (h 0) *
      ∏ r : Fin m, rowMinor a C (f (r.val+1)) (h r.castSucc) (h r.succ) := by
  induction m with
  | zero => simp [prefixWeight]
  | succ m ih =>
    rw [prefixWeight,ih,Fin.prod_univ_castSucc]
    simp only [Function.comp_apply,Fin.castSucc_zero,Fin.val_castSucc,Fin.val_last]
    rw [mul_assoc]
    congr 1

/-- Equation (129), with every free intermediate row and fixed boundary
factor displayed explicitly. L=m+2 and the source free times are r+1. -/
theorem weight_eq_product {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → Symbol d) (N M m : ℕ) (h : History (d*N) m) :
    weight a C f N M m h=
      (rowMinor a C (f 0) (packedRow (d*N)) (h 0) *
        ∏ r : Fin m, rowMinor a C (f (r.val+1)) (h r.castSucc) (h r.succ)) *
      rowMinor a C (f (m+1)) (h (Fin.last m)) (terminalRow (d*N) (d*M)) := by
  rw [weight,prefixWeight_eq_product]

end InhomogeneousModels.BlockToeplitzBridge
