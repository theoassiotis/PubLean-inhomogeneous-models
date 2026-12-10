module

public import InhomogeneousModels.RowDerivative
public import KM.MultivariatePolynomial

                                                                        
                                              
@[expose] public section

open scoped BigOperators NNReal Polynomial

noncomputable section

namespace InhomogeneousModels

/-- The three level-dependent models in Definition 2.23. -/
inductive LevelTiltKind where
  | pureBirth
  | bernoulli
  | geometric
  deriving DecidableEq

/-- Equation (14). -/
def LevelTiltKind.admissible : LevelTiltKind → ℝ → Prop
  | .pureBirth, γ => 0 ≤ γ
  | .bernoulli, γ => 0 < γ ∧ γ ≤ 1
  | .geometric, γ => 1 ≤ γ

/-- The additional spatial bounds in Theorem 2.24. -/
def LevelTiltKind.spatialAdmissible : LevelTiltKind → Rates → Prop
  | .pureBirth, _ => True
  | .bernoulli, a => a.upper ≤ 1
  | .geometric, a => a.spread < 1

/-- The arguments of `p_x` in the source's three eigenfunctions. -/
def LevelTiltKind.node : LevelTiltKind → ℝ → ℝ
  | .pureBirth, γ => -γ
  | .bernoulli, γ => 1 - γ⁻¹
  | .geometric, γ => γ⁻¹ - 1

/-- The base rates for a single tilted level, in Definition 2.23. -/
def LevelTiltKind.rate : LevelTiltKind → Rates → ℝ → ℕ → ℝ
  | .pureBirth, a, γ, x => a.atSite x + γ
  | .bernoulli, a, γ, x => γ * a.atSite x + 1 - γ
  | .geometric, a, γ, x => γ * (1 + a.atSite x) - 1

/-- The rate multiplier in (85), after writing the rate as a multiple
of `a_x - λ`. -/
def LevelTiltKind.rateScale : LevelTiltKind → ℝ → ℝ
  | .pureBirth, _ => 1
  | .bernoulli, γ => γ
  | .geometric, γ => γ

abbrev LevelTiltKind.Time : LevelTiltKind → Type
  | .pureBirth => ℝ≥0
  | .bernoulli | .geometric => ℕ

/-- Unshifted scalar symbol in (15). -/
def LevelTiltKind.symbol : (kind : LevelTiltKind) → kind.Time → ℂ → ℂ
  | .pureBirth, t => birthSymbol t
  | .bernoulli, t => fun z => (bernoulliSymbol 1 z) ^ t
  | .geometric, t => fun z => (geometricSymbol 1 z) ^ t

/-- The source's `c^•_{t,γ}` from Lemma 6.2. -/
def LevelTiltKind.eigenvalue : (kind : LevelTiltKind) → kind.Time → ℝ → ℝ
  | .pureBirth, t, γ => Real.exp (t * γ)
  | .bernoulli, t, γ => (γ ^ t)⁻¹
  | .geometric, t, γ => γ ^ t

/-- A positive-variable version of Definition 2.1. -/
def positiveRatePolynomial (a : Rates) (x : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range x, (1 + Polynomial.C (a.atSite k : ℂ)⁻¹ * Polynomial.X)

theorem eval_positiveRatePolynomial (a : Rates) (x : ℕ) (u : ℂ) :
    (positiveRatePolynomial a x).eval u = p a x (-u) := by
  unfold positiveRatePolynomial p
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, div_eq_mul_inv]
  ring

/-- The polynomial quotient of the evaluation determinant by its
Vandermonde. The ordered variables are `u_i = -λ_i`, so the same fixed
sign multiplies both normalized determinants in (15). -/
def levelAlternantPolynomial (a : Rates) {n : ℕ} (x : W n) : MvPolynomial (Fin n) ℂ :=
  KM.MultivariatePolynomial.extension (fun j => positiveRatePolynomial a (x.val j))

/-- Evaluation of the normalized polynomial, including at repeated nodes. -/
def levelAlternant (a : Rates) {n : ℕ} (x : W n) (u : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval u (levelAlternantPolynomial a x)

/-- The literal corrected determinant ratio in (15). -/
def levelRowKernel (a : Rates) (C : Contour) (kind : LevelTiltKind) (t : kind.Time)
    {n : ℕ} (γ : Fin n → ℝ) (x y : W n) : ℂ :=
  let u : Fin n → ℂ := fun i => -(kind.node (γ i) : ℂ)
  (∏ i : Fin n, (kind.eigenvalue t (γ i) : ℂ)⁻¹) *
    (levelAlternant a y u / levelAlternant a x u) * rowMinor a C (kind.symbol t) x y

/-- The exact factorization is valid even at coincident spectral parameters. -/
theorem levelAlternant_factorization (a : Rates) {n : ℕ} (x : W n) (u : Fin n → ℂ) :
    (Matrix.of (fun i j : Fin n => p a (x.val j) (-u i))).det =
      (Matrix.vandermonde u).det * levelAlternant a x u := by
  have h := KM.MultivariatePolynomial.eval_extension_spec
    (fun j => positiveRatePolynomial a (x.val j)) u
  simp only [eval_positiveRatePolynomial] at h
  have he : (Matrix.of (fun i j : Fin n => p a (x.val j) (-u i))).transpose =
      Matrix.of (fun i j : Fin n => p a (x.val i) (-u j)) := by
    ext i j
    rfl
  rw [← Matrix.det_transpose, he]
  exact h

theorem levelAlternant_agrees (a : Rates) {n : ℕ} (x : W n) (u : Fin n → ℂ)
    (hu : Function.Injective u) :
    levelAlternant a x u = (Matrix.of (fun i j : Fin n => p a (x.val j) (-u i))).det /
      (Matrix.vandermonde u).det := by
  rw [levelAlternant_factorization, mul_div_cancel_left₀]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hu

end InhomogeneousModels
