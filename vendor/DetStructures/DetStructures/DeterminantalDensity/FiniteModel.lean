module
public import DetStructures.DeterminantalDensity.FiniteModel.Chains
public import DetStructures.EynardMehta.TestPoints

/-! The actual finite-cutoff source ensemble is the normalized virtual-row
chain. Its partition is the explicit source normalizer times the actual Gibbs
cutoff mass, with every off-interlacing chain contribution proved zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity.FiniteModel
open Multilevel

def arrayDensity (E : Environment) (t : ℝ) : (N : ℕ) → State N → ℝ
  | 0 => delta (packed 0)
  | n + 1 => packedGibbs E n t

def cutoffMass (E : Environment) (t : ℝ) (N B : ℕ) : ℝ :=
  ∑ a : ArrayBox N B, arrayDensity E t N a.val

def weight (E : Environment) (t R : ℝ) (N B : ℕ) (q : EynardMehta.VirtualChain B N) : ℝ :=
  EynardMehta.chainWeight (phi E B) (virtual E B) N q *
    ((terminal E t R N B).submatrix (EynardMehta.chainTop B N q).val id).det

def ensemble (E : Environment) (t R : ℝ) (N B : ℕ) : EynardMehta.VirtualChain B N → ℝ :=
  EynardMehta.virtualEnsemble (phi E B) (virtual E B) N (terminal E t R N B)

theorem gram_eq_partialGram (E : Environment) (t R : ℝ) (N B : ℕ) :
    gram E t R N B = partialGram E t R N B :=
  EynardMehta.extendedGram_eq_virtualBasis (phi E B) (virtual E B) (terminal E t R N B)

theorem kernel_eq_virtualKernel (E : Environment) (t R : ℝ) (N B : ℕ) :
    kernel E t R N B = EynardMehta.virtualKernel (phi E B) (virtual E B) (terminal E t R N B) := rfl

theorem terminal_minor_det (E : Environment) (t R : ℝ) (N B : ℕ)
    (x : EynardMehta.FiniteConfiguration N B) :
    ((terminal E t R N B).submatrix x.val id).det =
      (psiRealMatrix E t R (KM.chamberEmbed x).val).det := by
  have he : (terminal E t R N B).submatrix x.val id =
      (psiRealMatrix E t R (KM.chamberEmbed x).val).transpose := rfl
  rw [he, Matrix.det_transpose]

theorem arrayDensity_countingProbability (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    CountingProbability (arrayDensity E t N) := by
  cases N with
  | zero => exact delta_countingProbability _
  | succ n => exact packedGibbs_countingProbability E n t ht

/-- The exact unnormalized finite chain weight equals the source normalization
times the actual Gibbs density of its represented square array. -/
theorem weight_eq_arrayDensity (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : E.upper < R)
    (N B : ℕ) (q : EynardMehta.VirtualChain B N) :
    weight E t R N B q = normalizer E N * arrayDensity E t N (chainState B N q) := by
  cases N with
  | zero => simp [weight, EynardMehta.chainWeight, normalizer,
      topConstant, arrayDensity, chainState, towerState, delta, h]
  | succ n =>
    by_cases ha : Admissible (chainState B (n + 1) q)
    · rw [weight, terminal_minor_det, psiRealMatrix_det E t ht R hR, psiMatrix_det E t ht R hR]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [chainWeight_product]
      change _ = normalizer E (n + 1) * packedGibbs E n t (chainState B (n + 1) q)
      rw [packedGibbs_raw E n t _ ha]
      unfold normalizer
      have hp := (h_pos E _ (packedChamber (n + 1)).property).ne'
      have htop : (KM.chamberEmbed (EynardMehta.chainTop B (n + 1) q)).val =
          top (chainState B (n + 1) q) := by rw [chainTop_val, lastRow_eq_top]
      rw [htop]
      field_simp
      dsimp only [packedChamber]
    · have hz : EynardMehta.chainWeight (phi E B) (virtual E B) (n + 1) q = 0 := by
        by_contra hn
        exact ha (chainWeight_admissible E B (n + 1) q hn)
      simp only [weight, hz, zero_mul, arrayDensity, packedGibbs, gibbs, ite_eq_right ha, mul_zero]

/-- Chains outside the actual admissible-array image have zero source weight. -/
theorem weight_eq_zero_of_not_arrayChain (E : Environment) (t R : ℝ) (N B : ℕ)
    (q : EynardMehta.VirtualChain B N) (hq : q ∉ Set.range (arrayChain B N)) :
    weight E t R N B q = 0 := by
  by_contra hn
  have hc : EynardMehta.chainWeight (phi E B) (virtual E B) N q ≠ 0 :=
    (mul_ne_zero_iff.mp hn).1
  have ha := chainWeight_admissible E B N q hc
  exact hq ⟨chainAsArray q ha, arrayChain_chainAsArray q ha⟩

/-- The finite determinant partition is exactly the source normalizer times
its actual finite Gibbs cutoff mass. This includes empty carriers and N = 0. -/
theorem partition_eq_cutoffMass (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (N B : ℕ) :
    (partialGram E t R N B).det = normalizer E N * cutoffMass E t N B := by
  have hreindex := Fintype.sum_of_injective (arrayChain B N) (arrayChain_injective B N)
    (fun a : ArrayBox N B => weight E t R N B (arrayChain B N a))
    (weight E t R N B) (weight_eq_zero_of_not_arrayChain E t R N B) (fun _ => rfl)
  calc
    _ = ∑ q : EynardMehta.VirtualChain B N, weight E t R N B q :=
      (EynardMehta.virtual_chain_partition (phi E B) (virtual E B) N (terminal E t R N B)).symm
    _ = ∑ a : ArrayBox N B, weight E t R N B (arrayChain B N a) := hreindex.symm
    _ = _ := by
      simp_rw [weight_eq_arrayDensity E t ht R hR, chainState_arrayChain]
      rw [← Finset.mul_sum]
      rfl

theorem gram_det_eq_cutoffMass (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (N B : ℕ) :
    (gram E t R N B).det = normalizer E N * cutoffMass E t N B := by
  rw [gram_eq_partialGram]
  exact partition_eq_cutoffMass E t ht R hR N B

theorem cutoffMass_nonneg (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N B : ℕ) :
    0 ≤ cutoffMass E t N B :=
  Finset.sum_nonneg (fun a _ => (arrayDensity_countingProbability E t ht N).1 a.val)

theorem partition_ne_zero (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (N B : ℕ) (hcut : cutoffMass E t N B ≠ 0) :
    (partialGram E t R N B).det ≠ 0 := by
  rw [partition_eq_cutoffMass E t ht R hR]
  exact mul_ne_zero (normalizer_pos E N).ne' hcut

/-- Equality with the actual Gibbs cutoff law, including zero weights for
noninterlacing strict-row chains. Equality itself needs no nonzero-cutoff premise. -/
theorem ensemble_eq_normalized (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (N B : ℕ) (q : EynardMehta.VirtualChain B N) :
    ensemble E t R N B q = arrayDensity E t N (chainState B N q) / cutoffMass E t N B := by
  change weight E t R N B q / (partialGram E t R N B).det = _
  rw [weight_eq_arrayDensity E t ht R hR, partition_eq_cutoffMass E t ht R hR]
  exact mul_div_mul_left _ _ (normalizer_pos E N).ne'

/-- Whenever the actual cutoff has nonzero mass, the finite source ensemble
is an honest counting probability. Positivity is proved from the Gibbs law. -/
theorem ensemble_countingProbability (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (N B : ℕ) (hcut : cutoffMass E t N B ≠ 0) :
    CountingProbability (ensemble E t R N B) := by
  apply EynardMehta.virtualEnsemble_countingProbability
    (phi E B) (virtual E B) N (terminal E t R N B) (partition_ne_zero E t ht R hR N B hcut)
  intro q
  change 0 ≤ ensemble E t R N B q
  rw [ensemble_eq_normalized E t ht R hR]
  exact div_nonneg ((arrayDensity_countingProbability E t ht N).1 _)
    (cutoffMass_nonneg E t ht N B)

end DetStructures.DeterminantalDensity.FiniteModel
