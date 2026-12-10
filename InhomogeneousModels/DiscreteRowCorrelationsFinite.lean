module

public import InhomogeneousModels.FiniteRowPropagator
public import InhomogeneousModels.DiscreteRowHistory
public import InhomogeneousModels.ContinuousFiniteSpectralLimit

/-! Finite spatial truncations for the discrete form of Theorem 2.14.
The exact finite propagators follow Lemma 3.4 and the symbol product law;
the limit uses the checked discrete endpoint identities from Section 7. -/
@[expose] public section

open Filter
open scoped BigOperators Topology NNReal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace FiniteRowEynardMehta

def discreteObservationTime {m : ℕ} (times : Fin (m + 1) → ℕ) (k : ℕ) : ℕ :=
  times ⟨min k m, by omega⟩

@[simp] theorem discreteObservationTime_fin {m : ℕ} (times : Fin (m + 1) → ℕ)
    (k : Fin (m + 1)) : discreteObservationTime times k.val = times k := by
  simp only [discreteObservationTime, Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)]

theorem discreteObservationTime_monotone {m : ℕ} (times : Fin (m + 1) → ℕ)
    (htimes : Monotone times) : Monotone (discreteObservationTime times) := by
  intro i j hij
  exact htimes (min_le_min hij le_rfl)

def discreteInitial (a : Rates) (C : Contour) (steps : ℕ → DiscreteStep)
    (τ : ℕ → ℕ) (n B : ℕ) : Matrix (Fin n) (Fin B) ℂ :=
  fun i y => discreteRowPhi a C steps (τ 0) i.val y.val

def discreteTransfer (a : Rates) (C : Contour) (steps : ℕ → DiscreteStep)
    (τ : ℕ → ℕ) (B k : ℕ) : Matrix (Fin B) (Fin B) ℂ :=
  fun x y => toeplitz a C (discreteSymbol steps (τ (k-1)) (τ k)) x.val y.val

def discreteFinal (a : Rates) (I : Contour) (steps : ℕ → DiscreteStep)
    (τ : ℕ → ℕ) (n m B : ℕ) : Matrix (Fin B) (Fin n) ℂ :=
  fun x j => discreteRowPsi a I steps (τ m) j.val x.val

private theorem discreteToeplitz_same {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (t x y : ℕ) : toeplitz a C (discreteSymbol steps t t) x y = delta x y := by
  have he : discreteSymbol steps t t = fun _ => 1 := by
    funext z
    simp [discreteSymbol]
  rw [he]
  have h := lemma314 a R C (a.spread_nonneg.trans_lt hR) hC (0 : ℝ≥0) x y
  have hb : birthSymbol 0 = fun _ => 1 := by funext z; simp [birthSymbol]
  simp only [NNReal.coe_zero, birthMass_zero, hb] at h
  rw [h]
  by_cases he : x = y <;> simp [delta, he]

private theorem sum_fin_eq_tsum_of_triangular_support {B : ℕ} {f : ℕ → ℂ}
    (h : ∀ k, B ≤ k → f k = 0) : (∑ k : Fin B, f k.val) = ∑' k : ℕ, f k := by
  rw [Fin.sum_univ_eq_sum_range, tsum_eq_sum (s := Finset.range B)]
  intro k hk
  exact h k (Nat.le_of_not_gt (fun hl => hk (Finset.mem_range.mpr hl)))

/-- No boundary term appears in scalar propagation because all transitions
are upper triangular in the spatial coordinate. -/
theorem discreteFinite_advance_eq {a : Rates} {R : ℝ} {C : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (τ : ℕ → ℕ) (hτ : Monotone τ) (hτbound : ∀ k, τ k ≤ h)
    (B s k : ℕ) (x y : Fin B) :
    advance (discreteTransfer a C steps τ B) s k x y =
      toeplitz a C (discreteSymbol steps (τ s) (τ (s+k))) x.val y.val := by
  induction k generalizing y with
  | zero =>
    simp only [advance, Nat.add_zero, discreteToeplitz_same hR hC, Matrix.one_apply, delta,
      Fin.val_inj]
  | succ k ih =>
    simp only [advance, Matrix.mul_apply, ih, discreteTransfer]
    rw [show s+k+1-1 = s+k by omega]
    have hf := discreteSymbol_differentiable_of_prefix hsteps (s := τ s) hgeom (hτbound (s+k))
    have hg := discreteSymbol_differentiable_of_prefix hsteps (s := τ (s+k)) hgeom (hτbound (s+k+1))
    rw [sum_fin_eq_tsum_of_triangular_support (f := fun z =>
      toeplitz a C (discreteSymbol steps (τ s) (τ (s+k))) x.val z *
        toeplitz a C (discreteSymbol steps (τ (s+k)) (τ (s+k+1))) z y.val)]
    · have hc := lemma34 a R C hR hC _ _ hf hg x.val y.val
      have he : (fun z => discreteSymbol steps (τ s) (τ (s+k)) z *
          discreteSymbol steps (τ (s+k)) (τ (s+k+1)) z) =
          discreteSymbol steps (τ s) (τ (s+(k+1))) := by
        funext z
        exact discreteSymbol_mul steps (hτ (by omega)) (hτ (by omega)) z
      simpa only [compose, he] using hc
    · intro z hz
      rw [toeplitz_eq_zero_of_lt hC hg (y.isLt.trans_le hz), mul_zero]

theorem discreteFinite_transition_eq {a : Rates} {R : ℝ} {C : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (τ : ℕ → ℕ) (hτ : Monotone τ) (hτbound : ∀ k, τ k ≤ h)
    (B s t : ℕ) (hst : s ≤ t) (x y : Fin B) :
    transition (discreteTransfer a C steps τ B) s t x y =
      toeplitz a C (discreteSymbol steps (τ s) (τ t)) x.val y.val := by
  rw [transition, discreteFinite_advance_eq hR hC hsteps hgeom τ hτ hτbound,
    Nat.add_sub_of_le hst]

theorem discreteFinite_forward_eq {a : Rates} {R : ℝ} {C : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (τ : ℕ → ℕ) (hτ : Monotone τ) (hτbound : ∀ k, τ k ≤ h)
    (n B k : ℕ) (i : Fin n) (y : Fin B) :
    forward (discreteInitial a C steps τ n B) (discreteTransfer a C steps τ B) k i y =
      discreteRowPhi a C steps (τ k) i.val y.val := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [forward, Matrix.mul_apply, ih, discreteTransfer, Nat.add_sub_cancel]
    have hg := discreteSymbol_differentiable_of_prefix hsteps (s := τ k) hgeom (hτbound (k+1))
    rw [sum_fin_eq_tsum_of_triangular_support (f := fun z =>
      discreteRowPhi a C steps (τ k) i.val z *
        toeplitz a C (discreteSymbol steps (τ k) (τ (k+1))) z y.val)]
    · exact (discreteRowPhi_forward_hasSum hR hC hsteps hgeom
        (hτ (Nat.le_succ k)) (hτbound (k+1)) i.val y.val).tsum_eq
    · intro z hz
      rw [toeplitz_eq_zero_of_lt hC hg (y.isLt.trans_le hz), mul_zero]

/-- The analytic input gives the literal identity Gram in the infinite box. -/
theorem discreteFinite_gram_tendsto {a : Rates} {R : ℝ} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (τ : ℕ → ℕ) (hτ : Monotone τ) (hτbound : ∀ k, τ k ≤ h) (n m : ℕ) :
    Tendsto (fun B => forward (discreteInitial a C steps τ n B)
      (discreteTransfer a C steps τ B) m * discreteFinal a I steps τ n m B)
      atTop (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he (B : ℕ) : (forward (discreteInitial a C steps τ n B)
      (discreteTransfer a C steps τ B) m * discreteFinal a I steps τ n m B) i j =
      ∑ x ∈ Finset.range B, discreteRowPhi a C steps (τ m) i.val x *
        discreteRowPsi a I steps (τ m) j.val x := by
    rw [Matrix.mul_apply]
    simp only [discreteFinite_forward_eq hR hC hsteps hgeom τ hτ hτbound, discreteFinal]
    exact Fin.sum_univ_eq_sum_range (fun x : ℕ =>
      discreteRowPhi a C steps (τ m) i.val x * discreteRowPsi a I steps (τ m) j.val x) B
  simp only [he]
  have hd : (delta i.val j.val : ℂ) = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    simp only [delta, Matrix.one_apply, Fin.val_inj]
  rw [← hd]
  exact (discrete_row_biorthogonal_hasSum hsteps hCI (hτbound m) i.val j.val).2.tendsto_sum_nat


/-- A reusable finite Eynard–Mehta limit step. Only the actual Gram matrix,
propagated endpoints and finite scalar propagator enter its hypotheses. -/
theorem kernel_tendsto_of_gram_and_endpoints {n m b : ℕ}
    (A : (B : ℕ) → Matrix (Fin n) (Fin (B+b)) ℂ)
    (T : (B : ℕ) → ℕ → Matrix (Fin (B+b)) (Fin (B+b)) ℂ)
    (F : (B : ℕ) → Matrix (Fin (B+b)) (Fin n) ℂ)
    (x y : Fin (m+1) × ℕ) (hx : x.2 < b) (hy : y.2 < b)
    (P : ℂ) (Ψ Φ : Fin n → ℂ)
    (hgram : Tendsto (fun B => forward (A B) (T B) m * F B) atTop (𝓝 1))
    (hprop : ∀ B, (if x.1.val < y.1.val then
      -transition (T B) x.1.val y.1.val (siteInBox b B x hx).2 (siteInBox b B y hy).2 else 0) = P)
    (hback : ∀ i, Tendsto (fun B => blockBackward (T B) (F B) (siteInBox b B x hx) i)
      atTop (𝓝 (Ψ i)))
    (hforward : ∀ B j, blockForward (A B) (T B) j (siteInBox b B y hy) = Φ j) :
    Tendsto (fun B => kernel m (A B) (T B) (F B) (siteInBox b B x hx) (siteInBox b B y hy))
      atTop (𝓝 (P + ∑ j, Ψ j * Φ j)) := by
  have hc : ContinuousAt Ring.inverse (1 : Matrix (Fin n) (Fin n) ℂ).det := by
    simpa only [Matrix.det_one, Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (show (1 : ℂ) ≠ 0 from one_ne_zero))
  have hginv : Tendsto (fun B => (forward (A B) (T B) m * F B)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using
      (continuousAt_matrix_inv _ hc).tendsto.comp hgram
  have he (B : ℕ) : kernel m (A B) (T B) (F B) (siteInBox b B x hx) (siteInBox b B y hy) =
      P + ∑ j : Fin n, (∑ i : Fin n, blockBackward (T B) (F B) (siteInBox b B x hx) i *
        (forward (A B) (T B) m * F B)⁻¹ i j) * Φ j := by
    rw [kernel_apply]
    change (if x.1.val < y.1.val then -transition (T B) x.1.val y.1.val
      (siteInBox b B x hx).2 (siteInBox b B y hy).2 else 0) + _ = _
    rw [hprop]
    simp only [Matrix.mul_apply, hforward]
  simp_rw [he]
  apply Tendsto.const_add
  apply tendsto_finsetSum
  intro j _
  apply Tendsto.mul_const
  have hs : (∑ i : Fin n, Ψ i * (1 : Matrix (Fin n) (Fin n) ℂ) i j) = Ψ j := by
    simp [Matrix.one_apply, mul_ite]
  rw [← hs]
  apply tendsto_finsetSum
  intro i _
  exact (hback i).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hginv i) j)

private theorem discreteFinite_backward_tendsto {a : Rates} {R : ℝ} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (τ : ℕ → ℕ) (hτ : Monotone τ) (hτbound : ∀ k, τ k ≤ h)
    (n m b : ℕ) (x : Fin (m+1) × ℕ) (hx : x.2 < b) (j : Fin n) :
    Tendsto (fun B => blockBackward (discreteTransfer a C steps τ (B+b))
      (discreteFinal a I steps τ n m (B+b)) (siteInBox b B x hx) j)
      atTop (𝓝 (discreteRowPsi a I steps (τ x.1.val) j.val x.2)) := by
  have he (B : ℕ) : blockBackward (discreteTransfer a C steps τ (B+b))
      (discreteFinal a I steps τ n m (B+b)) (siteInBox b B x hx) j =
      ∑ z ∈ Finset.range (B+b), toeplitz a C (discreteSymbol steps (τ x.1.val) (τ m)) x.2 z *
        discreteRowPsi a I steps (τ m) j.val z := by
    unfold blockBackward
    rw [Matrix.mul_apply]
    simp only [siteInBox, discreteFinite_transition_eq hR hC hsteps hgeom τ hτ hτbound
      (B+b) x.1.val m (Nat.le_of_lt_succ x.1.isLt), discreteFinal]
    exact Fin.sum_univ_eq_sum_range (fun z : ℕ =>
      toeplitz a C (discreteSymbol steps (τ x.1.val) (τ m)) x.2 z *
        discreteRowPsi a I steps (τ m) j.val z) (B+b)
  simp only [he]
  exact (discreteRowPsi_backward_hasSum hsteps hCI
    (hτ (Nat.le_of_lt_succ x.1.isLt)) (hτbound m) j.val x.2).2.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat b)

/-- The finite kernel converges to the extended discrete endpoint sum,
with a strict observation-layer subtraction. -/
theorem discreteFinite_kernel_tendsto {a : Rates} {R : ℝ} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (τ : ℕ → ℕ) (hτ : Monotone τ) (hτbound : ∀ k, τ k ≤ h)
    (n m b : ℕ) (x y : Fin (m+1) × ℕ) (hx : x.2 < b) (hy : y.2 < b) :
    Tendsto (fun B => kernel m (discreteInitial a C steps τ n (B+b))
      (discreteTransfer a C steps τ (B+b)) (discreteFinal a I steps τ n m (B+b))
      (siteInBox b B x hx) (siteInBox b B y hy)) atTop
      (𝓝 ((if x.1 < y.1 then -toeplitz a C (discreteSymbol steps (τ x.1.val) (τ y.1.val)) x.2 y.2 else 0) +
        ∑ j : Fin n, discreteRowPsi a I steps (τ x.1.val) j.val x.2 *
          discreteRowPhi a C steps (τ y.1.val) j.val y.2)) := by
  apply kernel_tendsto_of_gram_and_endpoints
  · exact (discreteFinite_gram_tendsto hR hC hsteps hgeom hCI τ hτ hτbound n m).comp
      (tendsto_add_atTop_nat b)
  · intro B
    by_cases hxy : x.1 < y.1
    · have hv : x.1.val < y.1.val := hxy
      simp only [hv, hxy, ite_true]
      rw [discreteFinite_transition_eq hR hC hsteps hgeom τ hτ hτbound _ _ _ hxy.le]
      rfl
    · have hv : ¬x.1.val < y.1.val := hxy
      simp only [hv, hxy, ite_false]
  · exact discreteFinite_backward_tendsto hR hC hsteps hgeom hCI τ hτ hτbound n m b x hx
  · intro B j
    exact discreteFinite_forward_eq hR hC hsteps hgeom τ hτ hτbound n (B+b) y.1.val j _


theorem discreteFinite_gram_det_tendsto_one {a : Rates} {R : ℝ} {C I : Contour}
    {steps : ℕ → DiscreteStep} {h : ℕ}
    (hR : a.spread < R) (hC : RateContour a R C)
    (hsteps : ∀ i, (steps i).admissible a)
    (hgeom : KilledDiscrete.HolomorphicWindow R steps 0 h)
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (τ : ℕ → ℕ) (hτ : Monotone τ) (hτbound : ∀ k, τ k ≤ h) (n m : ℕ) :
    Tendsto (fun B => (forward (discreteInitial a C steps τ n B)
      (discreteTransfer a C steps τ B) m * discreteFinal a I steps τ n m B).det)
      atTop (𝓝 1) := by
  simpa only [Function.comp_def, id_eq, Matrix.det_one] using continuous_id.matrix_det.continuousAt.tendsto.comp
    (discreteFinite_gram_tendsto hR hC hsteps hgeom hCI τ hτ hτbound n m)

end FiniteRowEynardMehta
end InhomogeneousModels
