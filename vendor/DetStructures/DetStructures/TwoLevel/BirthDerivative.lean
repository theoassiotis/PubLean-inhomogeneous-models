module

public import DetStructures.Uniformization.BoundsIndependence
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Arbitrary-time backward differentiation of the actual birth kernel.
An endpoint-containing finite matrix exponential gives the derivative;
no backward equation or semigroup identity is supplied as an assumption.
This is an analytic prerequisite for the remaining two-level determinant
identification, not a proof of that identification. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures

/-- The pure-birth backward equation at every real time, derived from the
literal Poisson kernel through its exact finite matrix restriction. -/
theorem birth_hasDerivAt (E : Environment) (t : ℝ) (x y : ℕ) :
    HasDerivAt (fun s => birth E s x y)
      (E.rate x * (birth E t (x + 1) y - birth E t x y)) t := by
  let B := max (x + 1) y + 1
  let i : Fin B := ⟨x, by dsimp only [B]; omega⟩
  let k : Fin B := ⟨x + 1, by dsimp only [B]; omega⟩
  let j : Fin B := ⟨y, by dsimp only [B]; omega⟩
  let Q : Matrix (Fin B) (Fin B) ℝ := (E.upper + 1) • (birthStepMatrix E B - 1)
  let F (s : ℝ) : Matrix (Fin B) (Fin B) ℝ := NormedSpace.exp (s • Q)
  have he (s : ℝ) (a b : Fin B) : F s a b = birth E s a.val b.val := by
    rw [birth_eq_finitePoissonFlow, finitePoissonFlow_eq_exp_generator]
  have hQ (a b : Fin B) : Q a b = E.rate a.val *
      (delta (a.val + 1) b.val - delta a.val b.val) := by
    change (E.upper + 1) * (birthStep E a.val b.val - (if a = b then 1 else 0)) = _
    have hd : (if a = b then (1 : ℝ) else 0) = delta a.val b.val := by
      simp only [delta, Fin.val_injective.eq_iff]
    rw [hd, birth_generator_eq]
  have hd₁ (b : Fin B) : delta (i.val + 1) b.val = delta k b := by
    change delta k.val b.val = delta k b
    by_cases hkb : k = b <;> simp [delta, Fin.val_injective.eq_iff, hkb]
  have hd₀ (b : Fin B) : delta i.val b.val = delta i b := by
    by_cases hib : i = b <;> simp [delta, Fin.val_injective.eq_iff, hib]
  have hD : (Q * F t) i j = E.rate x * (birth E t (x + 1) y - birth E t x y) := by
    calc
      _ = E.rate x * ((∑ b : Fin B, delta k b * F t b j) -
          (∑ b : Fin B, delta i b * F t b j)) := by
        rw [Matrix.mul_apply, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro b _
        rw [hQ, hd₁, hd₀]
        change E.rate x * (delta k b - delta i b) * F t b j = _
        ring
      _ = E.rate x * (F t k j - F t i j) := by simp [delta, eq_comm]
      _ = _ := by rw [he, he]
  have hmat := hasDerivAt_exp_smul_const' Q t
  have hentry := hasDerivAt_pi.mp (hasDerivAt_pi.mp hmat i) j
  change HasDerivAt (fun s => F s i j) ((Q * F t) i j) t at hentry
  have hfun : (fun s => F s i j) = (fun s => birth E s x y) := by
    funext s
    exact he s i j
  rw [hfun, hD] at hentry
  exact hentry

end DetStructures
