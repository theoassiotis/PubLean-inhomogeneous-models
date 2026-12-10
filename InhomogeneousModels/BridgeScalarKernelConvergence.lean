module

public import InhomogeneousModels.BridgeRHPTransformEstimate
public import InhomogeneousModels.BridgeScalarProbabilitySourceAnalytic
public import InhomogeneousModels.BridgeCircleDeformationScalar
public import InhomogeneousModels.BlockToeplitzBridgeKernelLimitProjection

/-! Fixed-contour convergence in the proof of Theorem 13.7, specialized
 to scalar symbols. The inputs are the finite scalar Riemann–Hilbert
 solution and its exact mixed-side reproducing identity. -/
@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar
open BlockToeplitzBridge BridgeRHP

/-- The chronological suffix or prefix is holomorphic throughout the
shifted common half-plane wherever the shifted arguments stay in it. -/
theorem shiftedInterval_differentiableOn {steps : ℕ → DiscreteStep} {m : ℕ} {R : ℝ}
    (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1)) {U : Set ℂ}
    (hU : ∀ z∈U, 1-z∈halfPlane R) (s t : ℕ) (ht : t ≤ m+2) :
    DifferentiableOn ℂ (fun z => discreteSymbol steps s t (1-z)) U := by
  unfold discreteSymbol
  apply differentiableOn_finset_prod
  intro i hi
  have hm : i ≤ m+1 := by have := (Finset.mem_Ico.mp hi).2; omega
  have hd := hf i hm (0 : Fin 1) 0
  change DifferentiableOn ℂ ((steps i).symbol) (halfPlane R) at hd
  exact hd.comp (by fun_prop) hU

/-- Scalar kernel convergence on the fixed inner and outer evaluation
circles, using the exact relative error rather than separate estimates
on the growing factors of the finite RHP solution. -/
theorem scalar_sourceKernel_tendsto_of_shiftedSolution {a : Rates} {c η r ρ σ R : ℝ}
    {M m : ℕ} {steps : ℕ → DiscreteStep} {Sp Sm : ℂ → ℂ}
    {Yi Yo : ℕ → ℂ → ScalarMatrix}
    (hc : 0≤c) (hc3 : c<1/3) (ha : CoreBounds a c) (hcη : c<η)
    (hηρ : η<ρ) (hρr : ρ<r) (hrc : r<1-2*c) (hRσ : r⁻¹<σ) (hση : σ<η⁻¹)
    (hσ0 : 0<σ)
    (hC : RateContour a R sourceContour) (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (hZ : ∀ z : ℂ, ‖z‖<η⁻¹ → 1-z∈halfPlane R)
    (hFac : Factorization (fun z => discreteSymbol steps 0 (m+2) (1-z)) Sp Sm η M)
    (hY : ∀ n, ShiftedSolution a c η M (n+1)
      (fun z => discreteSymbol steps 0 (m+2) (1-z)) (Yi n) (Yo n))
    (hCD : ∀ n (w z : ℂ), 1<‖w‖ → ‖z‖<1 →
      scalarReproducingKernel a sourceContour steps (n+1) M m (1-w) (1-z) =
        ((Yo n w)⁻¹ * Yi n z) 1 0 / (w-z))
    (q u : Fin (m+1) × ℕ) :
    Tendsto (fun N => sourceKernel a sourceContour (bridgeSymbols steps) N M m q u) atTop
      (𝓝 (shiftedLimitKernel a steps Sp Sm
        (circleContour 0 σ hσ0) (circleContour 0 ρ (hc.trans_lt (hcη.trans hηρ))) q u)) := by
  have hηr := hηρ.trans hρr
  have hcr := hcη.trans hηr
  have hrad := radius_bounds hc hc3 hcr hrc
  have hρ1 := hρr.trans hrad.2.1
  have hR1 : 1<r⁻¹ := (one_lt_inv₀ hrad.1).mpr hrad.2.1
  have hrR := hrad.2.1.trans hR1
  have hσ1 := hR1.trans hRσ
  have hρ : 0<ρ := hc.trans_lt (hcη.trans hηρ)
  let I := circleContour 0 ρ hρ
  let C := circleContour 0 σ hσ0
  have hinNorm {z : ℂ} (hz : z ∈ I.trace) : ‖z‖=ρ := by
    simpa [I, circleContour_trace, mem_sphere, dist_zero_right] using hz
  have houtNorm {w : ℂ} (hw : w ∈ C.trace) : ‖w‖=σ := by
    simpa [C, circleContour_trace, mem_sphere, dist_zero_right] using hw
  have hinAnn {z : ℂ} (hz : z ∈ I.trace) : z ∈ annulus η := by
    have he := hinNorm hz
    exact ⟨he.symm ▸ hηρ, he.symm ▸ hρ1.trans (hσ1.trans hση)⟩
  have houtAnn {w : ℂ} (hw : w ∈ C.trace) : w ∈ annulus η := by
    have he := houtNorm hw
    exact ⟨he.symm ▸ hηρ.trans (hρ1.trans hσ1), he.symm ▸ hση⟩
  let JI (n : ℕ) := errorInside (rateProduct a (M+(n+1))) Sp (Yi n)
  let JO (n : ℕ) := errorOutside (rateProduct a (M+(n+1)))
    (fun w => p a (M+(n+1)) (1-w)) Sm (Yo n)
  obtain ⟨B, hB, hErr⟩ := scalar_error_uniform hc hc3 ha hcη hηρ hρr hrc hRσ hση hFac
    (fun n => n+1) (fun _ => Nat.le_succ _) hY
  have hIn : ∀ᶠ n in atTop, ∀ z∈I.trace, ‖JI n z-1‖ ≤ B*(contraction c r)^n :=
    hErr.mono (fun _ h z hz => h.1 z (hinNorm hz))
  have hOut : ∀ᶠ n in atTop, ∀ w∈C.trace, ‖JO n w-1‖ ≤ B*(contraction c r)^n :=
    hErr.mono (fun _ h w hw => h.2 w (houtNorm hw))
  let S (n : ℕ) := sections hc hcη hηr hrR (hRσ.trans hση) hFac (hY n) ha
  have hCI : ∀ᶠ n in atTop, ContinuousOn (JI n) I.trace := Filter.Eventually.of_forall (fun n => by
    change ContinuousOn (S n).inner I.trace
    apply (S n).continuous_inner.mono
    intro z hz
    simpa only [mem_closedBall, dist_zero_right, hinNorm hz] using hρr.le)
  have hCO : ∀ᶠ n in atTop, ContinuousOn (JO n) C.trace := Filter.Eventually.of_forall (fun n => by
    change ContinuousOn (S n).outer C.trace
    apply (S n).continuous_outer.mono
    intro w hw
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, houtNorm hw, not_lt] using hRσ.le)
  have hDisj : Disjoint C.trace I.trace := by
    apply Set.disjoint_left.mpr
    intro z hCz hIz
    exact (hρ1.trans hσ1).ne ((hinNorm hIz).symm.trans (houtNorm hCz))
  have hPolyPrefix (s t : ℕ) (ht : t≤m+2) :
      DifferentiableOn ℂ (fun z => discreteSymbol steps s t (1-z)) (annulus η) :=
    shiftedInterval_differentiableOn hf (fun _ hz => hZ _ hz.2) s t ht
  have hcont : ContinuousOn (shiftedLimitDensity a steps Sp Sm q u) (C.trace ×ˢ I.trace) := by
    apply continuousOn_shiftedLimitDensity a steps Sp Sm q u hDisj
    · exact (hPolyPrefix (u.1.val+1) (m+2) le_rfl).continuousOn.mono (fun _ hw => houtAnn hw)
    · exact (hPolyPrefix 0 (q.1.val+1) (by have := q.1.isLt; omega)).continuousOn.mono
        (fun _ hz => hinAnn hz)
    · intro w hw
      exact (hFac.minus_holomorphic w (houtAnn hw).1).continuousAt.continuousWithinAt
    · intro z hz
      exact (hFac.plus_holomorphic z (hinAnn hz).2).continuousAt.continuousWithinAt
    · exact fun w hw => hFac.minus_nonzero w (houtAnn hw).1
    · exact fun z hz => hFac.plus_nonzero z (hinAnn hz).2
    · exact fun z hz => p_ne_zero hc ha _ _ (hcη.trans (hinAnn hz).1)
  have ht := shiftedRelativeKernel_tendsto a steps Sp Sm C I q u
    hrad.2.2.2.2.1.le hrad.2.2.2.2.2 hOut hIn hCO hCI hcont
  apply (tendsto_add_atTop_iff_nat 1).mp
  change Tendsto (fun n => sourceKernel a sourceContour (bridgeSymbols steps) (n+1) M m q u)
    atTop (𝓝 (shiftedLimitKernel a steps Sp Sm C I q u))
  apply ht.congr'
  filter_upwards with n
  have hOpen : IsOpen (annulus η) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hShell (z : ℂ) (h₁ : ρ ≤ ‖z‖) (h₂ : ‖z‖ ≤ σ) : z ∈ annulus η :=
    ⟨hηρ.trans_le h₁, h₂.trans_lt hση⟩
  have hStep (i : ℕ) (hi : i < m+2) :
      DifferentiableOn ℂ (fun w => (steps i).symbol (1-w)) (annulus η) := by
    have hd := hf i (by omega) (0 : Fin 1) 0
    change DifferentiableOn ℂ ((steps i).symbol) (halfPlane R) at hd
    exact hd.comp (by fun_prop) (fun _ hz => hZ _ hz.2)
  have hDef := scalarIntegralKernel_eq_deformed hc ha (hcη.trans hηρ) hρ1.le hσ1.le hOpen
    hShell steps (n+1) M m q u hStep
  rw [sourceKernel_eq_scalarIntegralKernel hC (n+1) M m hf]
  symm
  apply shiftedRelativeKernel_eq_of_density a sourceContour steps (n+1) M m Sp Sm C I q u
    (JO n) (JI n) hDef
  rintro ⟨w,z⟩ ⟨hw,hz⟩
  have hw1 : 1 < ‖w‖ := (houtNorm hw).symm ▸ hσ1
  have hz1 : ‖z‖ < 1 := (hinNorm hz).symm ▸ hρ1
  have hP := p_ne_zero hc ha (M+(n+1)) w (hcη.trans (houtAnn hw).1)
  have hSm := hFac.minus_nonzero w (houtAnn hw).1
  have hSp := hFac.plus_nonzero z (hinAnn hz).2
  have heOut : Yo n w = JO n w * modelOuter (rateProduct a (M+(n+1)))
      (p a (M+(n+1)) (1-w)) (Sm w) := by
    dsimp only [JO, errorOutside]
    rw [mul_assoc,
      mul_eq_one_comm.mp (modelOuter_mul_inv (rateProduct_complex_ne_zero a _) hP hSm), mul_one]
  have heIn : Yi n z = JI n z * modelInner (rateProduct a (M+(n+1))) (Sp z) := by
    dsimp only [JI, errorInside]
    rw [mul_assoc,
      mul_eq_one_comm.mp (modelInner_mul_inv (rateProduct_complex_ne_zero a _) hSp), mul_one]
  exact shiftedPolynomialDensity_eq_shiftedRelativeDensity a sourceContour steps (n+1) M m Sp Sm
    q u (hCD n w z hw1 hz1) heOut heIn hP hSm hSp

end InhomogeneousModels.BridgeScalar
