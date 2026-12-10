module

public import KM.PolynomialBasis
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

                                                                              
                                                                           

                                                          
                                                 
                                                                             
                                                                               
                                                                              
                                                                             
                                                                        
                                                              
                                                                                
@[expose] public section
noncomputable section
open MeasureTheory Polynomial
namespace KM

/-- Orthogonality against the actual constant polynomial supplies integrability
of every original recurrence polynomial. -/
theorem integrable_Q_of_spectralMeasureSpec {R : Rates} {w : Measure ℝ}
    (hw : SpectralMeasureSpec R w) (n : ℕ) :
    Integrable (fun x => (Q R false n).eval x) w := by
  simpa using (hw.2.2 n 0).1

/-- Every polynomial is integrable against an actual spectral measure, using
finite expansion in the recurrence basis; no compact support is needed. -/
theorem integrable_polynomial_of_spectralMeasureSpec {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) w := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis R hR false)) := by
    rw [(PolynomialBasis.basis R hR false).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n, rfl⟩ := hq
    simpa using integrable_Q_of_spectralMeasureSpec hw n
  | zero => simp
  | add p q hp hq ihp ihq =>
    exact (ihp.add ihq).congr (Filter.Eventually.of_forall fun x => (eval_add).symm)
  | smul a p hp ih => simpa using ih.const_mul a

/-- All actual spectral measures have the same polynomial integrals. This
moment conclusion does not itself claim uniqueness without a determinacy input. -/
theorem integral_polynomial_eq_of_spectralMeasureSpec {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    (p : Polynomial ℝ) : (∫ x, p.eval x ∂w) = ∫ x, p.eval x ∂v := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis R hR false)) := by
    rw [(PolynomialBasis.basis R hR false).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n, rfl⟩ := hq
    have hi := (hw.2.2 n 0).2.trans (hv.2.2 n 0).2.symm
    simpa using hi
  | zero => simp
  | add p q hp hq ihp ihq =>
    simp only [eval_add]
    rw [integral_add (integrable_polynomial_of_spectralMeasureSpec hR hw p)
      (integrable_polynomial_of_spectralMeasureSpec hR hw q),
      integral_add (integrable_polynomial_of_spectralMeasureSpec hR hv p)
      (integrable_polynomial_of_spectralMeasureSpec hR hv q), ihp, ihq]
  | smul a p hp ih =>
    simp only [eval_smul, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, ih]

/-- Uniform approximation on a common compact interval makes the equal moments
separate the two actual probability measures. The support inclusions apply to
both measures; no assertion about noncompact competing measures is hidden. -/
theorem spectralMeasure_eq_of_support_subset_Icc {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    {a b : ℝ} (hwab : w.support ⊆ Set.Icc a b) (hvab : v.support ⊆ Set.Icc a b) :
    w = v := by
  let : IsProbabilityMeasure w := hw.1
  let : IsProbabilityMeasure v := hv.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b (fun x => f x)
    f.continuous.continuousOn (ε / 2) (by positivity)
  have hbound (μ : Measure ℝ) (hμ : SpectralMeasureSpec R μ)
      (hμab : μ.support ⊆ Set.Icc a b) :
      dist (∫ x, f x ∂μ) (∫ x, p.eval x ∂μ) ≤ ε / 2 := by
    let : IsProbabilityMeasure μ := hμ.1
    rw [dist_eq_norm, ← integral_sub (f.integrable μ)
      (integrable_polynomial_of_spectralMeasureSpec hR hμ p)]
    have hle : ∀ᵐ x ∂μ, ‖f x - p.eval x‖ ≤ ε / 2 := by
      filter_upwards [μ.support_mem_ae] with x hx
      simpa only [Real.norm_eq_abs, abs_sub_comm] using (hp x (hμab hx)).le
    simpa using norm_integral_le_of_norm_le_const hle
  calc
    dist (∫ x, f x ∂w) (∫ x, f x ∂v) ≤
        dist (∫ x, f x ∂w) (∫ x, p.eval x ∂w) +
          dist (∫ x, p.eval x ∂w) (∫ x, f x ∂v) := dist_triangle _ _ _
    _ = dist (∫ x, f x ∂w) (∫ x, p.eval x ∂w) +
          dist (∫ x, f x ∂v) (∫ x, p.eval x ∂v) := by
      rw [integral_polynomial_eq_of_spectralMeasureSpec hR hw hv p]
      congr 1
      exact dist_comm _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hbound w hw hwab) (hbound v hv hvab)
    _ = ε := by ring

                                                                             
                                                                           
                                                                            
                       
theorem spectralMeasure_eq_of_isCompact_support {R : Rates} {w v : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (hv : SpectralMeasureSpec R v)
    (hcw : IsCompact w.support) (hcv : IsCompact v.support) : w = v := by
  obtain ⟨a, ha⟩ := (hcw.union hcv).bddBelow
  obtain ⟨b, hb⟩ := (hcw.union hcv).bddAbove
  apply spectralMeasure_eq_of_support_subset_Icc hR hw hv
  · intro x hx
    exact ⟨ha (Set.mem_union_left _ hx), hb (Set.mem_union_left _ hx)⟩
  · intro x hx
    exact ⟨ha (Set.mem_union_right _ hx), hb (Set.mem_union_right _ hx)⟩

end KM
