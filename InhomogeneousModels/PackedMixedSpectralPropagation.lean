module

public import InhomogeneousModels.PackedMixedSpectralPairing
public import DetStructures.Convolutions.Core

/-! Lemma 7.3 for all integer Ψ degrees of the actual finite mixed symbol.
The proof uses finite rational telescoping on a ratio-controlled contour;
its geometric norm estimate justifies the infinite spatial tail. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Filter Metric
open scoped BigOperators Topology
namespace InhomogeneousModels

private theorem inverse_p_integral_summable_norm {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ w ∈ C.trace, ∀ k,
      ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    {g : ℂ → ℂ} (hg : ContinuousOn g C.trace) :
    Summable (fun n => ‖C.integral (fun w => g w / p a n w)‖) := by
  obtain ⟨B, hB⟩ := C.isCompact_trace.exists_bound_of_continuousOn hg
  let M := max B 0
  let L := (∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := div_nonneg
    (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => norm_nonneg _))
    (norm_nonneg _)
  have hb (n : ℕ) : ‖C.integral (fun w => g w / p a n w)‖ ≤ (L * M) * r ^ n := by
    rw [mul_assoc]
    apply C.norm_integral_le
    intro w hw
    have hp := norm_p_div_le_pow_gap a hr (hdist w hw)
      (fun k he => (hC.2 k).1 (he ▸ hw)) 0 n
    simp only [p_zero, Nat.zero_add, one_div] at hp
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul ((hB w hw).trans (le_max_left _ _)) hp (norm_nonneg _) hM
  exact ((summable_geometric_of_lt_one hr hr').mul_left (L * M)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hb

private theorem packedMixedPsi_numerator_continuous {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (h0 : (0 : ℂ) ∈ C.inside) {α β : List ℝ}
    (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1) (t : ℝ) (j : ℤ) :
    ContinuousOn (fun w => w ^ j * packedSymbol α β t w) C.trace :=
  (continuousOn_id.zpow₀ j (fun _w hw => Or.inl (fun he => h0.1 (he ▸ hw)))).mul
    ((packedSymbol_differentiableOn α β t hβ hβR).continuousOn.mono
      (fun _ hw => hC.1 (Or.inl hw)))

/-- Absolute summability of every integer-degree Ψ on a ratio-controlled outer contour. -/
theorem packedMixedPsi_summable_norm_of_ratio {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (h0 : (0 : ℂ) ∈ C.inside) {α β : List ℝ}
    (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ w ∈ C.trace, ∀ k,
      ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) (t : ℝ) (j : ℤ) :
    Summable (fun x => ‖packedMixedPsi a C α β t j x‖) := by
  have hg := packedMixedPsi_numerator_continuous (α := α) hC h0 hβ hβR t j
  have hs := inverse_p_integral_summable_norm hC hr hr' hdist hg
  have hs' := (summable_nat_add_iff 1).mpr hs
  apply (hs'.mul_left a.lower⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  rw [packedMixedPsi, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (a.atSite_pos x)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact inv_anti₀ a.lowerPositive (a.lower_le x)

/-- The elementary finite rational telescoping step for Ψ, valid at negative
indices because zero is off the integration curve. -/
private theorem packedMixedPsi_telescope_step {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (h0 : (0 : ℂ) ∈ C.inside) {α β : List ℝ}
    (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1)
    (t : ℝ) (j : ℤ) (n : ℕ) :
    packedMixedPsi a C α β t j (n + 1) =
      C.integral (fun w => w ^ (j - 1) * packedSymbol α β t w / p a (n + 1) w) -
        C.integral (fun w => w ^ (j - 1) * packedSymbol α β t w / p a (n + 2) w) := by
  have hg := packedMixedPsi_numerator_continuous (α := α) hC h0 hβ hβR t (j - 1)
  have hcont (k : ℕ) : ContinuousOn
      (fun w => w ^ (j - 1) * packedSymbol α β t w / p a k w) C.trace :=
    hg.div (differentiable_p a k).continuous.continuousOn (fun w hw => p_ne_zero_on_trace hC k hw)
  rw [← C.integral_sub (hcont (n + 1)) (hcont (n + 2)), packedMixedPsi,
    ← C.integral_const_mul]
  apply C.integral_congr
  intro w hw
  have hw0 : w ≠ 0 := fun he => h0.1 (he ▸ hw)
  have hpn := p_ne_zero_on_trace hC (n + 1) hw
  have ha := a.atSite_ne_zero (n + 1)
  have hwr : 1 - w / (a.atSite (n + 1) : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun he => (hC.2 (n + 1)).1
      (((div_eq_iff ha).mp he.symm |>.trans (one_mul _)) ▸ hw))
  dsimp only
  rw [show n + 2 = (n + 1) + 1 by omega, p_succ]
  have hpow : w ^ j = w ^ (j - 1) * w := by
    calc
      w ^ j = w ^ ((j - 1) + 1) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ hw0, zpow_one]
  rw [hpow]
  have haw : (a.atSite (n + 1) : ℂ) - w ≠ 0 :=
    sub_ne_zero.mpr (fun he => (hC.2 (n + 1)).1 (he.symm ▸ hw))
  field_simp [ha, hpn, hwr, haw]
  ring

/-- The spatial tail in Lemma 7.3, on a contour with a geometric ratio bound. -/
theorem packedMixedPsi_tail_hasSum_of_ratio {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (h0 : (0 : ℂ) ∈ C.inside) {α β : List ℝ}
    (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ w ∈ C.trace, ∀ k,
      ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) (t : ℝ) (j : ℤ) (x : ℕ) :
    HasSum (fun k => -(a.atSite x : ℂ)⁻¹ * packedMixedPsi a C α β t j (x + k + 1))
      (packedMixedPsi a C α β t (j - 1) x) := by
  let A (k : ℕ) := C.integral
    (fun w => w ^ (j - 1) * packedSymbol α β t w / p a (x + k + 1) w)
  have hnorm := packedMixedPsi_summable_norm_of_ratio (α := α) hC h0 hβ hβR hr hr' hdist t j
  have hnormtail : Summable (fun k => ‖packedMixedPsi a C α β t j (x + k + 1)‖) := by
    simpa only [Nat.add_assoc, Nat.add_comm x] using (summable_nat_add_iff (x + 1)).mpr hnorm
  have ht (k : ℕ) : packedMixedPsi a C α β t j (x + k + 1) = A k - A (k + 1) := by
    simpa only [A, Nat.add_assoc] using packedMixedPsi_telescope_step hC h0 hβ hβR t j (x + k)
  have hA := inverse_p_integral_summable_norm hC hr hr' hdist
    (packedMixedPsi_numerator_continuous (α := α) hC h0 hβ hβR t (j - 1))
  have hAtail : Summable A := by
    apply summable_norm_iff.mp
    simpa only [A, Nat.add_assoc, Nat.add_comm x] using (summable_nat_add_iff (x + 1)).mpr hA
  have hs : HasSum (fun k => packedMixedPsi a C α β t j (x + k + 1)) (A 0) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm hnormtail).mpr
    simp_rw [ht, Finset.sum_range_sub']
    simpa only [sub_zero] using tendsto_const_nhds.sub hAtail.tendsto_atTop_zero
  exact hs.mul_left (-(a.atSite x : ℂ)⁻¹)

/-- One φ propagation step in Lemma 7.3, with absolute convergence. -/
theorem packedMixedPsi_phi_hasSum_of_ratio {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (h0 : (0 : ℂ) ∈ C.inside) {α β : List ℝ}
    (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ w ∈ C.trace, ∀ k,
      ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) (t : ℝ) (j : ℤ) (x : ℕ) :
    HasSum (fun y => (DetStructures.CV.phi a.toDetEnvironment x y : ℂ) *
      packedMixedPsi a C α β t j y) (packedMixedPsi a C α β t (j - 1) x) := by
  let e (k : ℕ) := x + k + 1
  have he : Function.Injective e := by intro b c h; dsimp [e] at h; omega
  have hz (y : ℕ) (hy : y ∉ Set.range e) :
      (DetStructures.CV.phi a.toDetEnvironment x y : ℂ) * packedMixedPsi a C α β t j y = 0 := by
    have hxy : ¬ x < y := by
      intro h
      apply hy
      exact ⟨y - (x + 1), by dsimp [e]; omega⟩
    simp [DetStructures.CV.phi, hxy]
  apply (he.hasSum_iff hz).mp
  simpa only [Function.comp_def, e, DetStructures.CV.phi,
    show ∀ k : ℕ, x < x + k + 1 by omega, ite_true, Complex.ofReal_neg,
    Complex.ofReal_inv, Rates.toDetEnvironment] using
      packedMixedPsi_tail_hasSum_of_ratio hC h0 hβ hβR hr hr' hdist t j x

/-- Lemma 7.3 on every Figure 4 contour pair, for the full finite mixed
symbol and all integer degrees. Absolute convergence is included. -/
theorem packedMixedPsi_phi_hasSum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (j : ℤ) (x : ℕ) :
    Summable (fun y => ‖(DetStructures.CV.phi a.toDetEnvironment x y : ℂ) *
      packedMixedPsi a C α β t j y‖) ∧
    HasSum (fun y => (DetStructures.CV.phi a.toDetEnvironment x y : ℂ) *
      packedMixedPsi a C α β t j y) (packedMixedPsi a C α β t (j - 1) x) := by
  obtain ⟨R, D, J, r, hR, hD, hβR, hDJ, hr, hr', hdist, hzero⟩ :=
    exists_packedMixed_spectral_contours_with_zero a α β hα hβ
  have h := packedMixedPsi_phi_hasSum_of_ratio (α := α) hD hDJ.2.1
    (fun b hb => (hβ b hb).1) hβR hr hr' hzero t j x
  simp_rw [packedMixedPsi_contour_eq hCI hDJ]
  exact ⟨h.summable.norm, h⟩

end InhomogeneousModels
