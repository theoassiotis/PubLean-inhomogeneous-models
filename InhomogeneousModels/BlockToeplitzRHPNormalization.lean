module

public import InhomogeneousModels.BlockToeplitzRHPCauchyInfinity

/-! Exact source normalization at infinity for the finite circle solution. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Filter Bornology
open scoped Topology
namespace InhomogeneousModels.BlockToeplitzRHP

open BlockToeplitzPolynomial

/-- The inverse of the printed right-hand diagonal factor for nonzero z. -/
def inverseNormalization (d N : ℕ) (z : ℂ) : BlockMatrix d :=
  Matrix.fromBlocks ((z^N)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) 0 0
    (z^N • (1 : Matrix (Fin d) (Fin d) ℂ))

def normalization (d N : ℕ) (z : ℂ) : BlockMatrix d :=
  Matrix.fromBlocks (z^N • (1 : Matrix (Fin d) (Fin d) ℂ)) 0 0
    ((z^N)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))

theorem inverseNormalization_mul_normalization (d N : ℕ) {z : ℂ} (hz : z≠0) :
    inverseNormalization d N z*normalization d N z=1 := by
  rw [inverseNormalization,normalization,Matrix.fromBlocks_multiply]
  simp [smul_smul,pow_ne_zero _ hz,Matrix.fromBlocks_one]

theorem normalization_mul_inverseNormalization (d N : ℕ) {z : ℂ} (hz : z≠0) :
    normalization d N z*inverseNormalization d N z=1 := by
  rw [normalization,inverseNormalization,Matrix.fromBlocks_multiply]
  simp [smul_smul,pow_ne_zero _ hz,Matrix.fromBlocks_one]

/-- The source matrix statement with entrywise big-O, equivalent to any
finite-dimensional matrix norm. -/
def NormalizedAtInfinity {d : ℕ} (N : ℕ) (Y : ℂ → BlockMatrix d) : Prop :=
  ∀ i j : BlockIndices d,
    (fun z => (Y z*inverseNormalization d N z-1) i j) =O[cobounded ℂ] (fun z : ℂ => z⁻¹)

private theorem polynomial_normalized_isBigO {N : ℕ} (hN : 0<N) (P : Polynomial ℂ)
    (hP : P.degree<(N : WithBot ℕ)) :
    (fun z : ℂ => P.eval z*(z^N)⁻¹) =O[cobounded ℂ] (fun z : ℂ => z⁻¹) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hdeg : P.degree ≤ ((Polynomial.X : Polynomial ℂ)^n).degree := by
    rw [Polynomial.degree_X_pow]
    revert hP
    cases P.degree with
    | bot => exact fun _ => bot_le
    | coe k => exact fun h => WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp h))
  have hp : P.eval =O[cobounded ℂ] (fun z : ℂ => z^n) := by
    simpa only [Polynomial.eval_pow,Polynomial.eval_X] using Polynomial.isBigO_cobounded_of_degree_le hdeg
  apply (hp.mul (Asymptotics.isBigO_refl (fun z : ℂ => (z^(n+1))⁻¹) (cobounded ℂ))).congr'
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  have h0 : z≠0 := by
    intro h
    norm_num [h] at hz
  change z^n*(z^(n+1))⁻¹=z⁻¹
  rw [pow_succ,mul_inv_rev]
  field_simp [h0]

private theorem upperLeft_normalized_isBigO {d N : ℕ} (hN : 0<N)
    (P : Matrix (Fin d) (Fin d) (Polynomial ℂ)) (hP : MonicDegree N P) (i j : Fin d) :
    (fun z : ℂ => (P i j).eval z*(z^N)⁻¹-(1 : Matrix (Fin d) (Fin d) ℂ) i j)
      =O[cobounded ℂ] (fun z : ℂ => z⁻¹) := by
  apply (polynomial_normalized_isBigO hN _ (monic_lower_degree P hP i j)).congr'
      _ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  have hz0 : z≠0 := by intro he; norm_num [he] at hz
  change (P i j-leadingPolynomial d N i j).eval z*(z^N)⁻¹ =
    (P i j).eval z*(z^N)⁻¹-(1 : Matrix (Fin d) (Fin d) ℂ) i j
  by_cases h : i=j
  · subst j
    simp [Polynomial.eval_sub,leadingPolynomial,sub_mul,pow_ne_zero _ hz0]
  · simp [leadingPolynomial,h]

/-- Exact normalization of the constructed matrix at infinity. The moment
conditions on P and Q are used before the contour estimate. -/
theorem solutionMatrix_normalized {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a C f N M m).det≠0) :
    NormalizedAtInfinity N (solutionMatrix a C f N M m) := by
  let P := monicPolynomial a C f N M m
  let Q := lowerPolynomial a C f N M m
  have hblock (z : ℂ) :
      solutionMatrix a C f N M m z*inverseNormalization d N z =
      Matrix.fromBlocks ((z^N)⁻¹ • evaluate P z) (z^N • weightCauchy a C f N M m P z)
        ((z^N)⁻¹ • evaluate Q z) (z^N • weightCauchy a C f N M m Q z) := by
    rw [solutionMatrix,inverseNormalization,Matrix.fromBlocks_multiply]
    simp [P,Q]
  have hweight := matrixContinuous_weight hC N M m hf
  have hUpper := matrixContinuous_mul (matrixContinuous_evaluate C P) hweight
  have hLower := matrixContinuous_mul (matrixContinuous_evaluate C Q) hweight
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · simpa only [hblock,Matrix.sub_apply,Matrix.fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,Sum.inl.injEq,evaluate,Matrix.of_apply,mul_comm] using
      upperLeft_normalized_isBigO hN P (monicPolynomial_monic a C f N M m) i j
  · let F : ℂ → ℂ := fun z => (evaluate P z*matrixWeight a f N M m z) i j
    have hF : ContinuousOn F C.trace := hUpper i j
    have hm : ∀ k : Fin N,C.integral (fun s => s^k.val*F s)=0 := by
      intro k
      exact congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A i j)
        (monicPolynomial_monomial_orthogonality hC N M m hf hG k)
    have hpow : ContinuousOn (fun s => s^N*F s) C.trace := (continuousOn_id.pow N).mul hF
    apply (cauchy_isBigO_inv C hpow).congr'
        _ (Eventually.of_forall (fun _ => rfl))
    filter_upwards [eventually_off_trace C] with z hz
    simpa only [hblock,Matrix.sub_apply,Matrix.fromBlocks_apply₁₂,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Sum.inl_ne_inr,ite_false,sub_zero,weightCauchy,Matrix.of_apply,F] using
      (pow_mul_cauchy_eq_of_moments_zero C N hF hm hz).symm
  · simpa only [hblock,Matrix.sub_apply,Matrix.fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,Sum.inr_ne_inl,ite_false,sub_zero,evaluate,Matrix.of_apply,mul_comm] using
      polynomial_normalized_isBigO hN (Q i j) (lowerPolynomial_degree a C f N M m i j)
  · let F : ℂ → ℂ := fun z => (evaluate Q z*matrixWeight a f N M m z) i j
    have hF : ContinuousOn F C.trace := hLower i j
    have hm : ∀ k : Fin N,C.integral (fun s => s^k.val*F s)=
        if k.val=N-1 then -(1 : Matrix (Fin d) (Fin d) ℂ) i j else 0 := by
      intro k
      have hk := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A i j)
        (lowerPolynomial_moments hC N M m hf hG k)
      by_cases he : k.val=N-1 <;>
        simpa [matrixIntegral,smul_eq_mul,F,Q,he] using hk
    have hpow : ContinuousOn (fun s => s^N*F s) C.trace := (continuousOn_id.pow N).mul hF
    apply (cauchy_isBigO_inv C hpow).congr'
        _ (Eventually.of_forall (fun _ => rfl))
    filter_upwards [eventually_off_trace C] with z hz
    have hh := pow_mul_cauchy_eq_of_last_moment C hN hF _ hm hz
    simp only [hblock,Matrix.sub_apply,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Sum.inr.injEq,weightCauchy,Matrix.of_apply,F] at hh ⊢
    rw [hh]
    ring

end InhomogeneousModels.BlockToeplitzRHP
