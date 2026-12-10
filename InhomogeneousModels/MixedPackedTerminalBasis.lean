module

public import InhomogeneousModels.MixedPackedGibbs
public import InhomogeneousModels.PackedMixedSpectralSpan
public import InhomogeneousModels.ScalarRealMoments
public import InhomogeneousModels.VirtualArrayCorrelationsSummability

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

private theorem realScalarKernel_packed_on_rateContour {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    (α β : List ℝ) (t : ℝ≥0) (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1) :
    RealScalarKernel a C (packedSymbol α β t) := by
  have hpos := a.spread_nonneg.trans_lt hR
  have hprod (l : List (ℂ → ℂ)) (hl : ∀ f ∈ l, RealScalarKernel a C f ∧
      DifferentiableOn ℂ f (halfPlane R)) :
      RealScalarKernel a C (fun z => (l.map (fun f => f z)).prod) ∧
        DifferentiableOn ℂ (fun z => (l.map (fun f => f z)).prod) (halfPlane R) := by
    induction l with
    | nil =>
      have he : (fun z : ℂ => (([] : List (ℂ → ℂ)).map (fun f => f z)).prod) = birthSymbol 0 := by
        funext z; simp [birthSymbol]
      rw [he]
      exact ⟨by simpa using realScalarKernel_birth hpos hC 0,
        (differentiable_birthSymbol 0).differentiableOn⟩
    | cons f l ih =>
      obtain ⟨hf, hf'⟩ := hl f List.mem_cons_self
      obtain ⟨hg, hg'⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      exact ⟨hf.mul hg hR hC hf' hg', hf'.mul hg'⟩
  obtain ⟨ha, ha'⟩ := hprod (α.map bernoulliSymbol) (by
    intro f hf
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨realScalarKernel_bernoulli hpos hC b, (differentiable_bernoulliSymbol b).differentiableOn⟩)
  obtain ⟨hg, hg'⟩ := hprod (β.map geometricSymbol) (by
    intro f hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    exact ⟨realScalarKernel_geometric hpos hC (hβ b hb) (hβR b hb),
      differentiableOn_geometricSymbol (hβ b hb) (hβR b hb)⟩)
  unfold packedSymbol
  simpa only [List.map_map, Function.comp_def] using
    (ha.mul hg hR hC ha' hg').mul (realScalarKernel_birth hpos hC t) hR hC
      (ha'.mul hg') (differentiable_birthSymbol t).differentiableOn

/-- Nonnegative-degree Ψ in (98) is real on every Figure 4 contour.
The proof uses scalar composition and multiplication by the spectral variable. -/
theorem packedMixedPsi_nat_real {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ≥0) (j x : ℕ) :
    packedMixedPsi a C α β t (j : ℤ) x = (packedMixedPsi a C α β t (j : ℤ) x).re := by
  obtain ⟨R, D, J, r, hR, hD, hβR, hDJ, _, _, _⟩ := exists_packedMixed_spectral_contours a α β hα hβ
  simp only [packedMixedPsi_contour_eq hCI hDJ, packedMixedPsi_nat_eq_toeplitz]
  have hd := packedSymbol_differentiableOn α β t (fun b hb => (hβ b hb).1) hβR
  exact ((realScalarKernel_packed_on_rateContour hR hD α β t (fun b hb => (hβ b hb).1) hβR).pow_mul
    hD (hd.continuousOn.mono (fun _ hw => hD.1 (Or.inl hw))) j) 0 x

/-- Proposition 3.8 gives every polynomial moment of the terminal modes
used in the finite-depth Eynard–Mehta limit. -/
theorem packedMixedPsi_nat_moment_summable {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ≥0) (j d : ℕ) :
    Summable (fun x : ℕ => |(packedMixedPsi a C α β t (j : ℤ) x).re| * (x + 1 : ℝ) ^ d) := by
  obtain ⟨R, D, J, r, hR, hD, hβR, hDJ, _, _, _⟩ := exists_packedMixed_spectral_contours a α β hα hβ
  simp_rw [packedMixedPsi_contour_eq hCI hDJ, packedMixedPsi_nat_eq_toeplitz]
  exact toeplitz_re_moment_summable (a.spread_nonneg.trans_lt hR) hD
    ((differentiable_id.pow j).differentiableOn.mul
      (packedSymbol_differentiableOn α β t (fun b hb => (hβ b hb).1) hβR)) 0 d

/-- Terminal determinant rows in the descending virtual-basis order. -/
def packedMixedTerminal (a : Rates) (C : Contour) (α β : List ℝ) (t : ℝ) {n : ℕ}
    (i : Fin (n + 1)) (x : ℕ) : ℝ :=
  (packedMixedPsi a C α β t (i.rev.val : ℤ) x).re

theorem packedMixedTerminal_weight_summable {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ≥0) (n : ℕ) :
    Summable (fun z : Array (n + 1) =>
      |VirtualArrayCorrelations.weight a (packedMixedTerminal a C α β t) z|) :=
  VirtualArrayCorrelations.weight_abs_summable_of_moments a _
    (fun i => packedMixedPsi_nat_moment_summable hCI hα hβ t i.rev.val (rowDegree (n + 1)))

/-- The actual mixed mass agrees pointwise with the normalized virtual-chain
weight. The constant basis determinant in (83) is absorbed by the proved
probability normalization, with the reversal sign tracked before normalization. -/
theorem packedTerminalMass_eq_normalizedWeight {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, BernoulliBound a b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ≥0) {n : ℕ} (z : Array (n + 1)) :
    (packedTerminalMass a α β t z : ℂ) =
      VirtualArrayCorrelations.normalizedWeight a (packedMixedTerminal a C α β t) z := by
  let Ψ : Fin (n + 1) → ℕ → ℝ := packedMixedTerminal a C α β t
  let c : ℂ := packedBasisFactor a (n + 1) * (Equiv.Perm.sign (Fin.revPerm (n := n + 1)) : ℤ) /
    (rowH a (n + 1) (packedRow (n + 1)) : ℂ)
  have hf : ContinuousOn (packedSymbol α β t) C.trace := by
    obtain ⟨F, _, hF, _, hfac, _⟩ := packedSymbol_finite_poles α β t
    rw [show packedSymbol α β (t : ℝ) = fun w => F w * inverseProduct (geometricPoles β) w
      from funext hfac]
    exact hF.continuous.continuousOn.mul
      (inverseProduct_continuousOn C _ (fun b hb => (geometricPoles_outside hCI b hb).1))
  have he (q : Array (n + 1)) : (packedTerminalMass a α β t q : ℂ) =
      c * (VirtualArrayCorrelations.weight a Ψ q : ℂ) := by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun i j => Ψ i ((topRow q).val j)
    have hM : Matrix.of (fun i j : Fin (n + 1) =>
        toeplitz a C (fun w => w ^ i.val * packedSymbol α β t w) 0 ((topRow q).val j)) =
        M.submatrix Fin.revPerm id := by
      ext i j
      change toeplitz a C (fun w => w ^ i.val * packedSymbol α β t w) 0 ((topRow q).val j) =
        ((packedMixedPsi a C α β t ((Fin.rev i).rev.val : ℤ) ((topRow q).val j)).re : ℂ)
      simp only [Fin.rev_rev]
      rw [← packedMixedPsi_nat_eq_toeplitz]
      exact packedMixedPsi_nat_real hCI (fun b hb => (hα b hb).1) hβ t _ _
    have hdet : (VirtualArrayCorrelations.topDet Ψ (topRow q) : ℂ) = M.det :=
      Complex.ofRealHom.map_det (Matrix.of (fun i j : Fin (n + 1) => Ψ i ((topRow q).val j)))
    rw [packedTerminalMass_eq_gibbs α β t hα hβ hCI, rowMinor_packed_monomial_det hCI.1 hf,
      hM, Matrix.det_permute]
    unfold VirtualArrayCorrelations.weight
    rw [Complex.ofReal_mul]
    change _ = c * ((VirtualArrayCorrelations.topDet Ψ (topRow q) : ℂ) * ((gibbsWeight a q).re : ℂ))
    have hg : gibbsWeight a q = ((gibbsWeight a q).re : ℂ) := by
      rw [gibbsWeight_eq_real, Complex.ofReal_re]
    rw [hdet, ← hg]
    unfold c
    ring
  have her (q : Array (n + 1)) : packedTerminalMass a α β t q =
      c.re * VirtualArrayCorrelations.weight a Ψ q := by
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
      using congrArg Complex.re (he q)
  have hZ : c.re * (∑' q, VirtualArrayCorrelations.weight a Ψ q) = 1 := by
    rw [← tsum_mul_left]
    simp_rw [← her]
    exact (MixedPackedLaw.packedTerminalMass_countingProbability a α β t hα hβ (n + 1)).2.2
  have hZne : (∑' q, VirtualArrayCorrelations.weight a Ψ q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hZ
    exact zero_ne_one hZ
  change _ = Complex.ofReal (VirtualArrayCorrelations.weight a Ψ z /
    (∑' q, VirtualArrayCorrelations.weight a Ψ q))
  congr 1
  rw [her, eq_div_iff hZne, mul_right_comm, hZ, one_mul]

end InhomogeneousModels
