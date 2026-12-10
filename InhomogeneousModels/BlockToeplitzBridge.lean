module

public import InhomogeneousModels.BlockToeplitzBridgePartition

/-! Probability interpretation of (129) and its finite fixed-cardinality
Eynard–Mehta adapter. For GENERAL matrix symbols positivity is precisely an
explicit source hypothesis. No positivity assumption is inserted into any
scalar Aztec-style theorem, and no c=0 interpretation is chosen here. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace InhomogeneousModels.BlockToeplitzBridge
open BlockToeplitz

/-- Absolute summability comes from the exact finite block-window support,
before any positivity or normalization assumption. -/
theorem weight_hasSum_det_gram {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1)) :
    HasSum (weight a C f N M m) (gram a C f N M m).det := by
  have hz (h : History (d*N) m) (hh : h ∉ Set.range (@historyLift (d*N) (cutoff d N M) m)) :
      weight a C f N M m h=0 := by
    by_contra hn
    exact hh (weight_support hC N M m hf hn)
  have hs := hasSum_fintype (fun h : FiniteHistory (d*N) (cutoff d N M) m =>
    weight a C f N M m (historyLift h))
  have he : (∑ h : FiniteHistory (d*N) (cutoff d N M) m, weight a C f N M m (historyLift h))=
      (gram a C f N M m).det := by
    calc
      _ = ∑' h : FiniteHistory (d*N) (cutoff d N M) m, weight a C f N M m (historyLift h) :=
        (tsum_fintype _).symm
      _ = ∑' h : History (d*N) m, weight a C f N M m h :=
        (historyLift_injective (d*N) (cutoff d N M) m).tsum_eq (weight_support hC N M m hf)
      _ = _ := partition_eq_det_gram hR hC N M m hf
  rw [he] at hs
  exact ((historyLift_injective (d*N) (cutoff d N M) m).hasSum_iff hz).mp hs

/-- The explicit general-symbol positivity assumption following (129).
The partition identity itself does not require any part of this hypothesis. -/
structure Positivity {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    (N M m : ℕ) : Prop where
  weight_real : ∀ h, (weight a C f N M m h).im=0
  weight_nonneg : ∀ h, 0≤(weight a C f N M m h).re
  partition_pos : 0<(gram a C f N M m).det.re

/-- The normalizing constant Z=det G, viewed as a real number. -/
def normalizer {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) (N M m : ℕ) : ℝ :=
  (gram a C f N M m).det.re

/-- The literal normalized bridge mass on the FREE intermediate rows. -/
def mass {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    (N M m : ℕ) (h : History (d*N) m) : ℝ :=
  (weight a C f N M m h).re/normalizer a C f N M m

theorem mass_countingProbability {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hp : Positivity a C f N M m) : DetStructures.CountingProbability (mass a C f N M m) := by
  have hr : HasSum (fun h => (weight a C f N M m h).re) (gram a C f N M m).det.re :=
    Complex.reCLM.hasSum (weight_hasSum_det_gram hR hC N M m hf)
  have hs : HasSum (mass a C f N M m) 1 := by
    convert hr.div_const (normalizer a C f N M m) using 1
    · rfl
    · exact (div_self hp.partition_pos.ne').symm
  exact ⟨fun h => div_nonneg (hp.weight_nonneg h) hp.partition_pos.le,hs.summable,hs.tsum_eq⟩

/-- The strictly positive source partition makes the Gram determinant
nonzero, exactly as stated after Definition13.12. -/
theorem gram_det_ne_zero {d : ℕ} [NeZero d] {a : Rates} {C : Contour} {f : ℕ → Symbol d}
    {N M m : ℕ} (hp : Positivity a C f N M m) : (gram a C f N M m).det≠0 := by
  intro h
  have hh := hp.partition_pos
  rw [h,Complex.zero_re] at hh
  exact lt_irrefl _ hh

/-- The actual bridge probability measure when the source's general-symbol
positivity hypothesis holds. Its domain contains only free intermediate rows. -/
def law {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) (N M m : ℕ) :
    Measure (History (d*N) m) :=
  Measure.sum (fun h => ENNReal.ofReal (mass a C f N M m h) • Measure.dirac h)

theorem law_probability {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hp : Positivity a C f N M m) : IsProbabilityMeasure (law a C f N M m) := by
  have hc := mass_countingProbability hR hC N M m hf hp
  exact (hc.2.1.hasSum_iff.mpr hc.2.2).isProbabilityMeasure_sum_dirac hc.1

theorem law_singleton {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d)
    (N M m : ℕ) (h : History (d*N) m) :
    law a C f N M m {h}=ENNReal.ofReal (mass a C f N M m h) :=
  Measure.sum_smul_dirac_singleton

/-- The actual singleton cylinder is exactly (129)'s normalized real mass. -/
theorem law_singleton_real {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hp : Positivity a C f N M m) (h : History (d*N) m) :
    (law a C f N M m {h}).toReal=mass a C f N M m h := by
  rw [law_singleton,ENNReal.toReal_ofReal ((mass_countingProbability hR hC N M m hf hp).1 h)]

/-- Definition13.12's Gram determinant is real under precisely the source
positivity assumption, as follows from the actual finite partition sum. -/
theorem gram_det_im_eq_zero {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hp : Positivity a C f N M m) : (gram a C f N M m).det.im=0 := by
  have hi := Complex.imCLM.hasSum (weight_hasSum_det_gram hR hC N M m hf)
  have he := hi.tsum_eq
  simpa only [Complex.imCLM_apply,hp.weight_real,tsum_zero] using he.symm

/-- The real probability density agrees literally with the complex ratio
of the source determinant weight to Z=det G. -/
theorem mass_coe_eq_weight_div {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hp : Positivity a C f N M m) (h : History (d*N) m) :
    (mass a C f N M m h : ℂ)=weight a C f N M m h/(gram a C f N M m).det := by
  have hw : ((weight a C f N M m h).re : ℂ)=weight a C f N M m h := by
    apply Complex.ext <;> simp [hp.weight_real h]
  have hZ : (normalizer a C f N M m : ℂ)=(gram a C f N M m).det := by
    apply Complex.ext <;> simp [normalizer,gram_det_im_eq_zero hR hC N M m hf hp]
  rw [mass,Complex.ofReal_div,hw,hZ]

/-- Checked finite fixed-cardinality Eynard–Mehta kernel. Its time index r
corresponds to source time r+1, since both boundary rows are fixed. -/
def receivingKernel {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) (N M m : ℕ) :=
  FiniteRowEynardMehta.kernel m (initialMatrix a C f N M) (transitionMatrix a C f N M)
    (terminalMatrix a C f N M m)

                                                                         
                                                                        
                                                                 
theorem finite_correlations_receiving {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hZ : (gram a C f N M m).det≠0) {k : ℕ}
    (sites : Fin k → DetStructures.EynardMehta.LevelSite (m+1) (cutoff d N M))
    (hsites : Function.Injective sites) :
    (∑ h : FiniteHistory (d*N) (cutoff d N M) m,
      if ∀ i, ∃ j, (h (sites i).1).val j=(sites i).2 then
        weight a C f N M m (historyLift h)/(gram a C f N M m).det else 0)=
      Matrix.det (fun i j => receivingKernel a C f N M m (sites i) (sites j)) := by
  have hg := finiteGram_eq_gram hR hC N M m hf
  have h := FiniteRowEynardMehta.correlations m (initialMatrix a C f N M)
    (transitionMatrix a C f N M) (terminalMatrix a C f N M m) (by rw [hg]; exact hZ) sites hsites
  rw [hg] at h
  simpa only [weight_historyLift,receivingKernel] using h

                                                                          
                                                                          
def kernel {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) (N M m : ℕ) :=
  (receivingKernel a C f N M m).transpose

/-- The exact finite fixed-cardinality bridge inclusion determinant in the
source's kernel orientation. Transposition does not change inclusion minors. -/
theorem finite_correlations {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hZ : (gram a C f N M m).det≠0) {k : ℕ}
    (sites : Fin k → DetStructures.EynardMehta.LevelSite (m+1) (cutoff d N M))
    (hsites : Function.Injective sites) :
    (∑ h : FiniteHistory (d*N) (cutoff d N M) m,
      if ∀ i, ∃ j, (h (sites i).1).val j=(sites i).2 then
        weight a C f N M m (historyLift h)/(gram a C f N M m).det else 0)=
      Matrix.det (Matrix.of (fun i j => kernel a C f N M m (sites i) (sites j))) := by
  have h := finite_correlations_receiving hR hC N M m hf hZ sites hsites
  have ht : Matrix.of (fun i j => kernel a C f N M m (sites i) (sites j))=
      (Matrix.of (fun i j => receivingKernel a C f N M m (sites i) (sites j))).transpose := by
    ext i j
    rfl
  rw [ht,Matrix.det_transpose]
  exact h

end InhomogeneousModels.BlockToeplitzBridge
