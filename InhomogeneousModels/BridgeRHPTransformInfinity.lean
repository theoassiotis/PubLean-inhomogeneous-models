module

public import InhomogeneousModels.BridgeRHPTransformAlgebra
public import InhomogeneousModels.BridgeScalarParametersMonic

/-! Normalization at infinity for the scalar transformations of Proposition
13.16. The rate-product normalization is a monic polynomial evaluation. -/
@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Bornology
open scoped Topology BigOperators Matrix.Norms.Operator

namespace InhomogeneousModels.BridgeRHP

/-- The normalized shifted product `A_n p_n(1-z)` is monic of degree `n`. -/
def shiftedMonic (a : Rates) (n : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range n, (Polynomial.X + Polynomial.C ((a.atSite k : ℂ)-1))

theorem shiftedMonic_eval (a : Rates) (n : ℕ) (z : ℂ) :
    (shiftedMonic a n).eval z = (rateProduct a n : ℂ) * p a n (1-z) := by
  simp only [shiftedMonic, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, p_shifted_eq]
  have hA : (rateProduct a n : ℂ) ≠ 0 := by exact_mod_cast (rateProduct_pos a n).ne'
  have hP : (∏ k ∈ Finset.range n, (z + ((a.atSite k : ℂ)-1))) =
      shiftedProduct a (Finset.range n) z := by
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hP]
  field_simp

theorem shiftedMonic_monic (a : Rates) (n : ℕ) : (shiftedMonic a n).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _i _ => Polynomial.monic_X_add_C _)

theorem shiftedMonic_natDegree (a : Rates) (n : ℕ) : (shiftedMonic a n).natDegree = n := by
  rw [shiftedMonic, Polynomial.natDegree_prod_of_monic _ _ (fun _i _ => Polynomial.monic_X_add_C _)]
  calc
    _ = ∑ _k ∈ Finset.range n, (1 : ℕ) :=
      Finset.sum_congr rfl (fun k _ => Polynomial.natDegree_X_add_C ((a.atSite k : ℂ)-1))
    _ = n := by simp

theorem shiftedMonic_tendsto (a : Rates) (n : ℕ) :
    Tendsto (fun z : ℂ => (rateProduct a n : ℂ)*p a n (1-z)/z^n)
      (cobounded ℂ) (𝓝 1) := by
  have h := Polynomial.isEquivalent_cobounded_leading_monomial (P := shiftedMonic a n)
  have he : Asymptotics.IsEquivalent (cobounded ℂ)
      (fun z : ℂ => (rateProduct a n : ℂ)*p a n (1-z)) (fun z : ℂ => z^n) := by
    simpa only [shiftedMonic_eval, (shiftedMonic_monic a n).leadingCoeff,
      shiftedMonic_natDegree, one_mul] using h
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_ne_cobounded (0 : ℂ)).mono (fun z hz => pow_ne_zero n hz))).mp he

theorem minusFactor_tendsto {A : ℕ} (α : Fin A → ℝ) (H : Finset (Fin A)) :
    Tendsto (fun z : ℂ => BridgeScalar.minusFactor α H z / z^H.card) (cobounded ℂ) (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_ne_cobounded (0 : ℂ)).mono (fun z hz => pow_ne_zero H.card hz))).mp
      (BridgeScalar.minusFactor_asymptotic α H)

/-- Usual normalized exterior matrix at infinity. -/
def infinityNormalization (N : ℕ) (z : ℂ) : ScalarMatrix := mat2 (z^N)⁻¹ 0 0 (z^N)

private theorem mat2_tendsto {ι : Type*} {l : Filter ι} {a b c d : ι → ℂ} {A B C D : ℂ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hd : Tendsto d l (𝓝 D)) :
    Tendsto (fun z => mat2 (a z) (b z) (c z) (d z)) l (𝓝 (mat2 A B C D)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- The outer error tends to the identity. The two diagonal scales from
`p_(M+N)` and the Wiener–Hopf factor cancel after division by their monomials. -/
theorem transformedExterior_tendsto (a : Rates) (M N : ℕ) (S : ℂ → ℂ) (Y : ℂ → ScalarMatrix)
    (hS : Tendsto (fun z => S z / z^M) (cobounded ℂ) (𝓝 1))
    (hY : Tendsto (fun z => Y z * infinityNormalization N z) (cobounded ℂ) (𝓝 1)) :
    Tendsto (fun z => Y z * (modelOuter (rateProduct a (M+N)) (p a (M+N) (1-z)) (S z))⁻¹)
      (cobounded ℂ) (𝓝 1) := by
  let A : ℂ := rateProduct a (M+N)
  let q (z : ℂ) := p a (M+N) (1-z)
  let U (z : ℂ) := (S z / z^M) / (A*q z / z^(M+N))
  have hU : Tendsto U (cobounded ℂ) (𝓝 1) := by
    have he : U = ((fun z : ℂ => S z / z^M) / (fun z : ℂ => A * q z / z^(M+N))) := by
      funext z
      rfl
    rw [he]
    simpa only [div_one] using hS.div (shiftedMonic_tendsto a (M+N)) (one_ne_zero : (1:ℂ) ≠ 0)
  have hUi : Tendsto (fun z => (U z)⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa only [inv_one] using hU.inv₀ (one_ne_zero : (1:ℂ) ≠ 0)
  have hD : Tendsto (fun z => mat2 (U z) 0 0 (U z)⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa only [mat2_one] using mat2_tendsto hU (tendsto_const_nhds (x := (0:ℂ)))
      (tendsto_const_nhds (x := (0:ℂ))) hUi
  have ht : Tendsto (fun z => Y z * infinityNormalization N z * mat2 (U z) 0 0 (U z)⁻¹)
      (cobounded ℂ) (𝓝 1) := by simpa only [one_mul] using hY.mul hD
  have hopen : {w : ℂ | w ≠ 0} ∈ 𝓝 (1:ℂ) :=
    isOpen_compl_singleton.mem_nhds one_ne_zero
  have hnQ := (shiftedMonic_tendsto a (M+N)).eventually hopen
  have hnS := hS.eventually hopen
  apply ht.congr'
  filter_upwards [eventually_ne_cobounded (0 : ℂ), hnQ, hnS] with z hz hq hs
  have hA : A ≠ 0 := by
    change ((rateProduct a (M+N) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (rateProduct_pos a (M+N)).ne'
  have hq' : q z ≠ 0 := by
    intro h
    apply hq
    change A * q z / z^(M+N) = 0
    simp [h]
  have hs' : S z ≠ 0 := by intro h; exact hs (by simp [h])
  have hzn : z^N ≠ 0 := pow_ne_zero N hz
  have hzm : z^M ≠ 0 := pow_ne_zero M hz
  rw [mul_assoc, modelOuter_inv hA hq' hs']
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [infinityNormalization, Matrix.mul_apply, Fin.sum_univ_two, U, pow_add] <;> field_simp

end InhomogeneousModels.BridgeRHP
