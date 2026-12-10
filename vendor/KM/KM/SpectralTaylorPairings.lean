module

public import KM.SpectralEvolutionNormalization
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Nat.Choose.Cast

                                                                        
                                                                         
                                                                      
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial MeasureTheory
open scoped BigOperators
namespace KM.SpectralEvolution
open CoherentSpectralMass HalfLineChambers

/-- The ordinary real Taylor coefficient at zero. -/
def taylorCoeffZero (f : ℝ → ℝ) (r : ℕ) : ℝ :=
  iteratedDeriv r f 0 / (r.factorial : ℝ)

@[simp] theorem taylorCoeffZero_zero (f : ℝ → ℝ) : taylorCoeffZero f 0 = f 0 := by
  simp [taylorCoeffZero]

private theorem iteratedDeriv_polynomial (p : ℝ[X]) (r : ℕ) :
    iteratedDeriv r (fun x => p.eval x) = fun x => ((Polynomial.derivative^[r]) p).eval x := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ', _root_.funext (fun x : ℝ => p.deriv (x := x)), ih, Function.iterate_succ_apply]

theorem taylorCoeffZero_polynomial (p : ℝ[X]) (r : ℕ) :
    taylorCoeffZero (fun x => p.eval x) r = p.coeff r := by
  rw [taylorCoeffZero, iteratedDeriv_polynomial]
  change ((Polynomial.derivative^[r]) p).eval 0 / (r.factorial : ℝ) = p.coeff r
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero r)

theorem taylorCoeffZero_mul {f g : ℝ → ℝ} {r : ℕ}
    (hf : ContDiffAt ℝ r f 0) (hg : ContDiffAt ℝ r g 0) :
    taylorCoeffZero (fun x => f x * g x) r =
      ∑ u ∈ Finset.range (r+1), taylorCoeffZero f u * taylorCoeffZero g (r-u) := by
  simp only [taylorCoeffZero, iteratedDeriv_fun_mul hf hg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Nat.cast_choose ℝ (show u ≤ r from Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]
  field_simp

private theorem polynomial_contDiffAt_zero (p : ℝ[X]) (r : ℕ) :
    ContDiffAt ℝ r (fun x => p.eval x) 0 := by
  exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p) 0 (Set.mem_univ _)).contDiffAt

/-- The truncation matrix expresses the actual Taylor coefficients of a
polynomial times a finitely smooth scalar function. -/
theorem polynomialJet_mul_taylorCoeffZero {n : ℕ} (f : Fin (n+1) → ℝ[X])
    (ψ : ℝ → ℝ) (hψ : ContDiffAt ℝ n ψ 0) (i j : Fin (n+1)) :
    (polynomialJet f * jetMultiplier (n+1) (taylorCoeffZero ψ)) i j =
      taylorCoeffZero (fun x => (f i).eval x * ψ x) j.val := by
  rw [polynomialJet_mul_apply, taylorCoeffZero_mul (polynomial_contDiffAt_zero (f i) j.val)
    (hψ.of_le (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt))]
  simp only [taylorCoeffZero_polynomial]

/-- Lemma 9.1 in terms of the actual Taylor coefficients of the
multiplier times each source polynomial in the initial chamber. -/
theorem lemma91_of_taylorPairings (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (n : ℕ) (x : Chamber R.lattice (n+1))
    (hψ : ContDiffAt ℝ n ψ 0)
    (hentry : ∀ i j : Fin (n+1), HasSum (fun u =>
      spectralEntry R dual w ψ ((toNatOrdered R hL x).val i) u *
        (Q R dual u).coeff j.val)
      (taylorCoeffZero (fun z => (Q R dual ((toNatOrdered R hL x).val i)).eval z * ψ z) j.val)) :
    HasSum (evolution R hL dual w ψ n x) ((ψ 0)^(n+1)) := by
  apply lemma91_mass R hR hL dual w ψ n x (taylorCoeffZero ψ) (taylorCoeffZero_zero ψ)
  intro i j
  rw [polynomialJet_mul_taylorCoeffZero _ ψ hψ]
  exact hentry i j

theorem taylorCoeffZero_monomial_mul {n : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffAt ℝ n ψ 0) (i j : Fin (n+1)) :
    taylorCoeffZero (fun x => x^i.val * ψ x) j.val =
      jetMultiplier (n+1) (taylorCoeffZero ψ) i j := by
  let f (i : Fin (n+1)) : ℝ[X] := X^i.val
  have hId : polynomialJet f = (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := by
    ext u v
    simp only [polynomialJet, f, Matrix.of_apply, coeff_X_pow, Matrix.one_apply,
      Fin.val_inj, eq_comm (a := v) (b := u)]
  have h := polynomialJet_mul_taylorCoeffZero f ψ hψ i j
  simpa only [hId, Matrix.one_mul, f, eval_pow, eval_X] using h.symm

/-- Lemma 8.3's mass as a true chamber sum, under the actual
Taylor-coefficient pairing hypothesis on each ascending monomial
multiple. The literal negative descending convention is equivalent by
the determinant calculation in CoherentSpectralMass. -/
theorem lemma83_of_taylorPairings (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (n : ℕ) (hψ : ContDiffAt ℝ n ψ 0)
    (hentry : ∀ i j : Fin (n+1), HasSum (fun u =>
      generatingCoefficient R dual w ψ (n+1) i u * (Q R dual u).coeff j.val)
      (taylorCoeffZero (fun x => x^i.val * ψ x) j.val)) :
    HasSum (mass R hL dual w ψ n) ((ψ 0)^(n+1)) := by
  apply lemma83_mass R hR hL dual w ψ n (taylorCoeffZero ψ) (taylorCoeffZero_zero ψ)
  intro i j
  rw [← taylorCoeffZero_monomial_mul hψ i j]
  exact hentry i j

#print axioms lemma83_of_taylorPairings
#print axioms lemma91_of_taylorPairings
end KM.SpectralEvolution
