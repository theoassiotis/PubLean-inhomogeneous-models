module

public import InhomogeneousModels.GraphDualityInversionFunctional
public import InhomogeneousModels.RowDerivative

                                                                 
                                                                       
                                                                     
@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Filter
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDualityInversion

/-- A finite box of strict rows, used only as an exhaustion of the
coefficient series; it does not change the original row carrier. -/
def rowBox (n B : ℕ) : Finset (W n) :=
  Finset.univ.image (@liftFiniteRow n B)

theorem mem_rowBox_iff {n B : ℕ} (x : W n) :
    x ∈ rowBox n B ↔ ∀ i, x.val i < B := by
  constructor
  · intro hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact fun i => (z.val i).isLt
  · intro hx
    let z : DetStructures.KM.FiniteCauchyBinet.Increasing n B :=
      ⟨fun i => ⟨x.val i, hx i⟩, fun _ _ hij => x.property hij⟩
    exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, Subtype.ext rfl⟩

theorem rowBox_mono {n B D : ℕ} (hBD : B ≤ D) : rowBox n B ⊆ rowBox n D := by
  intro x hx
  exact (mem_rowBox_iff x).mpr (fun i => ((mem_rowBox_iff x).mp hx i).trans_le hBD)

theorem eventually_mem_rowBox {n : ℕ} (x : W n) :
    ∀ᶠ B : ℕ in atTop, x ∈ rowBox n B := by
  refine eventually_atTop.mpr ⟨(∑ i, x.val i) + 1, fun B hB => ?_⟩
  apply (mem_rowBox_iff x).mpr
  intro i
  exact (Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))).trans_le hB

/-- The scalar finite determinant calculation, before taking any limit. -/
theorem coefficient_finset_sum {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (c : W n → ℂ) (S : Finset (W n)) (y : W n) :
    coefficient hC y (∑ x ∈ S, c x • determinantBasis a C x) =
      if y ∈ S then c y else 0 := by
  simp [map_sum, map_smul, coefficient_determinantBasis hR hC,
    smul_eq_mul, delta, mul_ite]

/-- Unconditional Banach-series convergence is one sufficient recovery
premise. It is not asserted for arbitrary probability measures. -/
theorem coefficient_recovery_of_hasSum {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (c : W n → ℂ) (G : C(Fin n → C.trace, ℂ))
    (hseries : HasSum (fun x => c x • determinantBasis a C x) G) (y : W n) :
    coefficient hC y G = c y := by
  have h := (coefficient hC y).hasSum hseries
  have he (x : W n) : coefficient hC y (c x • determinantBasis a C x) =
      if x = y then c y else 0 := by
    rw [map_smul, coefficient_determinantBasis hR hC]
    by_cases hx : x = y <;> simp [delta, hx, smul_eq_mul]
  simp_rw [he] at h
  exact h.unique (hasSum_ite_eq y (c y))

/-- Uniform convergence of finite determinant sums on the compact contour
product suffices. The exhaustion may be chosen independently of this module.
The caller must prove this topology of convergence, rather than merely
pointwise absolute convergence on the original unit polydisk. -/
theorem coefficient_recovery_of_uniform_exhaustion {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (c : W n → ℂ) (G : C(Fin n → C.trace, ℂ)) (S : ℕ → Finset (W n))
    (hS : ∀ x, ∀ᶠ B : ℕ in atTop, x ∈ S B)
    (hseries : Tendsto (fun B => ∑ x ∈ S B, c x • determinantBasis a C x)
      atTop (𝓝 G)) (y : W n) :
    coefficient hC y G = c y := by
  have hlim := (coefficient hC y).continuous.tendsto G |>.comp hseries
  have he : (fun B => coefficient hC y (∑ x ∈ S B, c x • determinantBasis a C x))
      =ᶠ[atTop] fun _ => c y := by
    filter_upwards [hS y] with B hB
    rw [coefficient_finset_sum hR hC, ite_eq_left hB]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

/-- The standard strict-row finite-box version of contour recovery. -/
theorem coefficient_recovery_of_uniform_boxes {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (c : W n → ℂ) (G : C(Fin n → C.trace, ℂ))
    (hseries : Tendsto (fun B => ∑ x ∈ rowBox n B, c x • determinantBasis a C x)
      atTop (𝓝 G)) (y : W n) :
    coefficient hC y G = c y :=
  coefficient_recovery_of_uniform_exhaustion hR hC c G (rowBox n)
    eventually_mem_rowBox hseries y

/-- An explicit uniform-on-trace formulation of the same hypothesis. -/
theorem coefficient_recovery_of_tendstoUniformly {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (c : W n → ℂ) (G : C(Fin n → C.trace, ℂ))
    (hseries : TendstoUniformly
      (fun B w => (∑ x ∈ rowBox n B, c x • determinantBasis a C x) w)
      G atTop) (y : W n) :
    coefficient hC y G = c y := by
  apply coefficient_recovery_of_uniform_boxes hR hC c G
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K _
  exact hseries.tendstoUniformlyOn

/-- Absolute convergence in the supremum norm is another precise,
stronger sufficient hypothesis for recovery. -/
theorem coefficient_recovery_of_summable_norm {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (c : W n → ℂ)
    (habs : Summable (fun x => ‖c x • determinantBasis a C x‖)) (y : W n) :
    coefficient hC y (∑' x, c x • determinantBasis a C x) = c y :=
  coefficient_recovery_of_hasSum hR hC c _ habs.of_norm.hasSum y

/-- The probability weights in (121) are recovered after multiplying by
the Vandermonde: the determinant coefficients are `μ(x)/h_n(x)`.
No positivity, coherence, or global injectivity premise is hidden here. -/
theorem row_mass_recovery_of_uniform_boxes {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (μ : W n → ℝ) (G : C(Fin n → C.trace, ℂ))
    (hseries : Tendsto (fun B => ∑ x ∈ rowBox n B,
      ((μ x : ℂ) / (rowH a n x : ℂ)) • determinantBasis a C x)
      atTop (𝓝 G)) (y : W n) :
    (μ y : ℂ) = (rowH a n y : ℂ) * coefficient hC y G := by
  rw [coefficient_recovery_of_uniform_boxes hR hC _ G hseries]
  field_simp [rowH_cast_ne_zero a y]

/-- Recovery gives injectivity on any class for which the common-contour
convergence premise has actually been proved. It makes no claim about all
fixed-level probability measures. -/
theorem row_law_eq_of_uniform_boxes {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (μ ν : W n → ℝ) (G : C(Fin n → C.trace, ℂ))
    (hμ : Tendsto (fun B => ∑ x ∈ rowBox n B,
      ((μ x : ℂ) / (rowH a n x : ℂ)) • determinantBasis a C x) atTop (𝓝 G))
    (hν : Tendsto (fun B => ∑ x ∈ rowBox n B,
      ((ν x : ℂ) / (rowH a n x : ℂ)) • determinantBasis a C x) atTop (𝓝 G)) :
    μ = ν := by
  funext y
  apply Complex.ofReal_injective
  exact (row_mass_recovery_of_uniform_boxes hR hC μ G hμ y).trans
    (row_mass_recovery_of_uniform_boxes hR hC ν G hν y).symm

/-- The actual product of coefficient-contour traces in complex coordinates. -/
def traceProduct (C : Contour) (n : ℕ) : Set (Fin n → ℂ) :=
  Set.pi Set.univ (fun _ => C.trace)

/-- Forget the trace-membership proofs in a contour tuple. -/
def traceCoordinates (C : Contour) (n : ℕ) :
    C((Fin n → C.trace), Fin n → ℂ) where
  toFun w i := (w i).val
  continuous_toFun := continuous_pi (fun i =>
    continuous_subtype_val.comp (continuous_apply i))

theorem traceCoordinates_mem (C : Contour) (n : ℕ) (w : Fin n → C.trace) :
    traceCoordinates C n w ∈ traceProduct C n := fun i _ => (w i).property

/-- Restrict a continuous-on-product source function to the compact
tuple carrier used by the coefficient functional. -/
def restrictProduct (C : Contour) (n : ℕ) (F : (Fin n → ℂ) → ℂ)
    (hF : ContinuousOn F (traceProduct C n)) : C(Fin n → C.trace, ℂ) :=
  ⟨fun w => F (traceCoordinates C n w),
    hF.comp_continuous (traceCoordinates C n).continuous (traceCoordinates_mem C n)⟩

/-- A source-facing convergence premise: the literal determinant sums
converge uniformly on the product of rate-enclosing contour traces. -/
theorem coefficient_recovery_of_tendstoUniformlyOn {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (c : W n → ℂ) (F : (Fin n → ℂ) → ℂ)
    (hF : ContinuousOn F (traceProduct C n))
    (hseries : TendstoUniformlyOn
      (fun B w => ∑ x ∈ rowBox n B,
        c x * Matrix.det (fun i j : Fin n => p a (x.val j) (w i)))
      F atTop (traceProduct C n)) (y : W n) :
    coefficient hC y (restrictProduct C n F hF) = c y := by
  refine coefficient_recovery_of_tendstoUniformly hR hC c _ ?_ y
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hseries) ε hε] with B hB
  intro w
  simpa [restrictProduct, traceCoordinates, determinantBasis_apply] using
    hB (traceCoordinates C n w) (traceCoordinates_mem C n w)

/-- Exact mass recovery from the source determinant series on a suitable
contour. The analytic continuation and dominated uniform convergence
needed to establish the displayed hypothesis belong to the caller. -/
theorem row_mass_recovery_of_tendstoUniformlyOn {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (μ : W n → ℝ) (F : (Fin n → ℂ) → ℂ)
    (hF : ContinuousOn F (traceProduct C n))
    (hseries : TendstoUniformlyOn
      (fun B w => ∑ x ∈ rowBox n B,
        ((μ x : ℂ) / (rowH a n x : ℂ)) *
          Matrix.det (fun i j : Fin n => p a (x.val j) (w i)))
      F atTop (traceProduct C n)) (y : W n) :
    (μ y : ℂ) = (rowH a n y : ℂ) * coefficient hC y (restrictProduct C n F hF) := by
  rw [coefficient_recovery_of_tendstoUniformlyOn hR hC _ F hF hseries]
  field_simp [rowH_cast_ne_zero a y]

                                                                  
                                                                       
theorem row_law_eq_of_tendstoUniformlyOn {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {n : ℕ}
    (μ ν : W n → ℝ) (F : (Fin n → ℂ) → ℂ)
    (hF : ContinuousOn F (traceProduct C n))
    (hμ : TendstoUniformlyOn
      (fun B w => ∑ x ∈ rowBox n B,
        ((μ x : ℂ) / (rowH a n x : ℂ)) *
          Matrix.det (fun i j : Fin n => p a (x.val j) (w i)))
      F atTop (traceProduct C n))
    (hν : TendstoUniformlyOn
      (fun B w => ∑ x ∈ rowBox n B,
        ((ν x : ℂ) / (rowH a n x : ℂ)) *
          Matrix.det (fun i j : Fin n => p a (x.val j) (w i)))
      F atTop (traceProduct C n)) : μ = ν := by
  funext y
  apply Complex.ofReal_injective
  exact (row_mass_recovery_of_tendstoUniformlyOn hR hC μ F hF hμ y).trans
    (row_mass_recovery_of_tendstoUniformlyOn hR hC ν F hF hν y).symm

end InhomogeneousModels.GraphDualityInversion
