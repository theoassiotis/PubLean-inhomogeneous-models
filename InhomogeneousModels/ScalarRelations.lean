module

public import InhomogeneousModels.ScalarComposition
public import InhomogeneousModels.Edges

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

private theorem toeplitz_prefix_remainder {a : Rates} {R : ℝ} {C D : Contour}
    (hC : RateContour a R C) (hD : RateContour a R D) (hzero : 0 ∈ D.inside)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R)) (x y : ℕ) :
    f 0 - (∑ m ∈ Finset.range (y + 1), toeplitz a C f x m) =
      D.integral (fun z => p a x z * f z * z⁻¹ * (p a (y + 1) z)⁻¹) := by
  have hF : DifferentiableOn ℂ (fun z => p a x z * f z) (halfPlane R) :=
    (differentiable_p a x).differentiableOn.mul hf
  have h := newton_remainder_integral hD hF hzero (y + 1)
  have hp (n : ℕ) : p a n 0 = 1 := by simp [p]
  simpa only [newtonPartial, hp, one_mul, sub_zero, one_div, toeplitz_mul_p_left,
    toeplitz_contour_eq hD hC hf] using h

/-- Lemma 3.6, equation (41). The prefix sum includes its endpoint. -/
theorem lemma36 {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R)) (x y : ℕ) :
    -(a.atSite x : ℂ) / (a.atSite y : ℂ) *
      ((∑ m ∈ Finset.range (y + 1), toeplitz a C f (x + 1) m) -
        (∑ m ∈ Finset.range (y + 1), toeplitz a C f x m)) = toeplitz a C f x y := by
  obtain ⟨D, r, hD, hzero, hr, hr', _⟩ := exists_newtonContour_at_zero a R hR
  let J : ℕ → ℂ → ℂ := fun n z => p a n z * f z * z⁻¹ * (p a (y + 1) z)⁻¹
  have hJ (n : ℕ) : ContinuousOn (J n) D.trace := by
    have hfD : ContinuousOn f D.trace := hf.continuousOn.mono (fun _ hz => hD.1 (Or.inl hz))
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) D.trace :=
      continuousOn_id.inv₀ (fun z hz he => hzero.1 (he ▸ hz))
    exact (((differentiable_p a n).continuous.continuousOn.mul hfD).mul hi).mul
      ((differentiable_p a (y + 1)).continuous.continuousOn.inv₀
        (fun z hz => p_ne_zero_on_trace hD (y + 1) hz))
  have hprefix (n : ℕ) :
      (∑ m ∈ Finset.range (y + 1), toeplitz a C f n m) =
        f 0 - D.integral (J n) := by
    have h := toeplitz_prefix_remainder hC hD hzero hf n y
    change _ = D.integral (J n) at h
    rw [← h]
    abel
  rw [hprefix (x + 1), hprefix x, show f 0 - D.integral (J (x + 1)) - (f 0 - D.integral (J x)) =
    D.integral (J x) - D.integral (J (x + 1)) by abel, ← D.integral_sub (hJ x) (hJ (x + 1))]
  have heq : Set.EqOn (fun z => J x z - J (x + 1) z)
      (fun z => (a.atSite x : ℂ)⁻¹ * (p a x z / p a (y + 1) z * f z)) D.trace := by
    intro z hz
    have hz0 : z ≠ 0 := fun he => hzero.1 (he ▸ hz)
    simp only [J, p_succ a x z, div_eq_mul_inv]
    field_simp [hz0, a.atSite_ne_zero x]
    ring
  rw [D.integral_congr heq, D.integral_const_mul, toeplitz_contour_eq hC hD hf, toeplitz]
  field_simp [a.atSite_ne_zero x, a.atSite_ne_zero y]

private theorem tsum_toeplitz_phi {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (x y : ℕ) :
    (∑' m, toeplitz a C f x m * phi a (some y) m) =
      -(a.atSite y : ℂ)⁻¹ * (f 0 - ∑ m ∈ Finset.range (y + 1), toeplitz a C f x m) := by
  classical
  let P : ℕ → ℂ := fun m => if m ∈ Finset.range (y + 1) then toeplitz a C f x m else 0
  have hPzero : ∀ m ∉ Finset.range (y + 1), P m = 0 := by
    intro m hm
    simp only [P, ite_eq_right hm]
  have hPs : Summable P := summable_of_ne_finset_zero hPzero
  have hPt : ∑' m, P m = ∑ m ∈ Finset.range (y + 1), toeplitz a C f x m := by
    rw [tsum_eq_sum hPzero]
    exact Finset.sum_congr rfl (fun m hm => by simp only [P, ite_eq_left hm])
  have heq (m : ℕ) : toeplitz a C f x m * phi a (some y) m =
      -(a.atSite y : ℂ)⁻¹ * (toeplitz a C f x m - P m) := by
    by_cases hm : m < y + 1
    · have hny : ¬ y < m := by omega
      simp only [phi, ite_eq_right hny, mul_zero, P, ite_eq_left (Finset.mem_range.mpr hm), sub_self]
    · have hy : y < m := by omega
      simp only [phi, ite_eq_left hy, P, ite_eq_right (fun hm' => hm (Finset.mem_range.mp hm')), sub_zero, mul_comm]
  simp_rw [heq]
  have hrow := (lemma35 hR hC hf x).2
  rw [tsum_mul_left, hrow.summable.tsum_sub hPs, hrow.tsum_eq, hPt]

/-- Equation (55), obtained by summing the weighted scalar difference in
(41) and telescoping the initial spatial coordinate. -/
theorem toeplitz_phi_commutator {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (x y : ℕ) :
    (∑' z, phi a (some z) y * toeplitz a C f z x) =
      (∑' z, toeplitz a C f y z * phi a (some x) z) -
        (∑' z, toeplitz a C f 0 z * phi a (some x) z) := by
  let S : ℕ → ℂ := fun n => ∑ m ∈ Finset.range (x + 1), toeplitz a C f n m
  have hsum : (∑' z, phi a (some z) y * toeplitz a C f z x) =
      ∑ z ∈ Finset.range y, (a.atSite x : ℂ)⁻¹ * (S (z + 1) - S z) := by
    rw [tsum_eq_sum (s := Finset.range y)]
    · refine Finset.sum_congr rfl (fun z hz => ?_)
      simp only [phi, Finset.mem_range.mp hz, ite_true]
      rw [← lemma36 hR hC hf z x]
      unfold S
      field_simp [a.atSite_ne_zero z, a.atSite_ne_zero x]
    · intro z hz
      simp only [Finset.mem_range] at hz
      simp [phi, hz]
  have htel (n : ℕ) : ∑ z ∈ Finset.range n, (S (z + 1) - S z) = S n - S 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; abel
  rw [hsum, ← Finset.mul_sum, htel, tsum_toeplitz_phi hR hC hf,
    tsum_toeplitz_phi hR hC hf]
  show (a.atSite x : ℂ)⁻¹ * (S y - S 0) =
    -(a.atSite x : ℂ)⁻¹ * (f 0 - S y) - -(a.atSite x : ℂ)⁻¹ * (f 0 - S 0)
  ring

end InhomogeneousModels
