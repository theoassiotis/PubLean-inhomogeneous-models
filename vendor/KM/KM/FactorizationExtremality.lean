module

public import KM.PrefixProbability
public import KM.TorusCharacteristic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Proposition 11.2 of arXiv:1709.10444v2. A consistent sequence of finite
torus mixtures represents the finitely supported torus arguments of the
paper's infinite generating function. Rank n + 1 is indexed by Iic n. -/

@[expose] public section

noncomputable section

open MeasureTheory Finset Preorder Set
open scoped ENNReal NNReal BigOperators

namespace KM.FactorizationExtremality

open TorusCharacteristic PrefixProbability

abbrev Family := (n : ℕ) → Prefix Circle n → ℂ

/-- A normalized symmetric torus basis with a nonnegative Laurent
expansion. The coefficient PMF expresses exactly nonnegativity and total
mass one. Finite Laurent polynomials are included in this formulation. -/
structure PositiveTorusBasis (Index : ℕ → Type*) where
  value : (n : ℕ) → Index n → Prefix Circle n → ℂ
  coefficients : (n : ℕ) → Index n → PMF (Prefix ℤ n)
  expansion : ∀ n x, value n x = transform (coefficients n x).toMeasure
  symmetric : ∀ n x (σ : Equiv.Perm (Finset.Iic n)) z,
    value n x (fun i => z (σ i)) = value n x z

/-- The mixture in (114). -/
def mixture {Index : ℕ → Type*} (B : PositiveTorusBasis Index) (n : ℕ)
    (p : PMF (Index n)) (z : Prefix Circle n) : ℂ :=
  ∑' x, (p x).toReal • B.value n x z

/-- Inclusion of a prefix into its immediate successor. -/
def nextIndex (n : ℕ) : (Finset.Iic n) ↪ (Finset.Iic (n+1)) where
  toFun i := ⟨i, mem_Iic.2 ((mem_Iic.1 i.2).trans (Nat.le_succ n))⟩
  inj' _i _j h := Subtype.ext (congrArg (fun z : Finset.Iic (n+1) => z.val) h)

/-- The projective limit of the mixture classes in (114)–(115). -/
def coherentFamily {Index : ℕ → Type*} (B : PositiveTorusBasis Index) : Set Family :=
  {G | (∀ n, ∃ p : PMF (Index n), G n = mixture B n p) ∧
    ∀ n z, G (n+1) (pad (nextIndex n) z) = G n z}

private theorem mixture_eq_transform {Index : ℕ → Type*} (B : PositiveTorusBasis Index)
    (n : ℕ) (p : PMF (Index n)) (z : Prefix Circle n) :
    mixture B n p z = transform (p.bind (B.coefficients n)).toMeasure z := by
  have heq : (p.bind (B.coefficients n)).toMeasure =
      Measure.sum (fun x => p x • (B.coefficients n x).toMeasure) := by
    ext s hs
    rw [Measure.sum_apply _ hs, PMF.toMeasure_bind_apply _ _ _ hs]
    simp only [Measure.smul_apply, smul_eq_mul]
  have hi : Integrable (monomial z) (Measure.sum (fun x => p x • (B.coefficients n x).toMeasure)) := by
    rw [← heq]
    exact integrable_monomial _ _
  rw [transform, heq, integral_sum_measure hi]
  unfold mixture
  apply tsum_congr
  intro x
  rw [integral_smul_measure, B.expansion]
  rfl

/-- Restrict the Fourier transform of a sequence law to its finite prefixes. -/
def characteristicFamily (P : Measure (ℕ → ℤ)) : Family :=
  fun n => transform (P.map (frestrictLe n))

theorem characteristicFamily_injective {P Q : Measure (ℕ → ℤ)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : characteristicFamily P = characteristicFamily Q) :
    P = Q :=
  ext_prefix (fun n => transform_injective (congrFun h n))

private theorem exchangeable_lift {Index : ℕ → Type*} (B : PositiveTorusBasis Index)
    (G : Family) (hG : G ∈ coherentFamily B) :
    ∃ P : Measure (ℕ → ℤ), IsProbabilityMeasure P ∧ ExchangeableProduct.Exchangeable P ∧
      characteristicFamily P = G := by
  choose p hp using hG.1
  let P (n : ℕ) : Measure (Prefix ℤ n) := ((p n).bind (B.coefficients n)).toMeasure
  have hP (n : ℕ) : IsProbabilityMeasure (P n) := inferInstanceAs (IsProbabilityMeasure
    (((p n).bind (B.coefficients n)).toMeasure))
  have hchar (n : ℕ) (z : Prefix Circle n) : transform (P n) z = G n z := by
    rw [hp, mixture_eq_transform]
  have hcon : Consistent P := by
    intro n
    apply transform_injective
    funext z
    change transform ((P (n+1)).map (fun x i => x (nextIndex n i))) z = transform (P n) z
    rw [transform_map_embedding, hchar, hchar, hG.2]
  have hex := map_extension P hcon
  refine ⟨extension P, inferInstance, exchangeable_of_prefix _ ?_,
    funext fun n => funext fun z => ?_⟩
  · intro n σ
    rw [hex]
    apply transform_injective
    funext z
    change transform ((P n).map (fun x i => x (σ.toEmbedding i))) z = transform (P n) z
    rw [transform_map_embedding (P n) σ.toEmbedding]
    have hpad : pad σ.toEmbedding z = fun i => z (σ.symm i) := by
      funext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      change pad σ.toEmbedding z (σ.toEmbedding j) = z (σ.symm (σ j))
      rw [pad_apply, Equiv.symm_apply_apply]
    rw [hpad, hchar, hchar, hp]
    simp only [mixture, B.symmetric]
  · change transform ((extension P).map (frestrictLe n)) z = G n z
    rw [hex, hchar]

private theorem characteristicFamily_combination
    (P Q : Measure (ℕ → ℤ)) [IsFiniteMeasure P] [IsFiniteMeasure Q] (a b : ℝ≥0) :
    characteristicFamily (a • P + b • Q) =
      (a : ℝ) • characteristicFamily P + (b : ℝ) • characteristicFamily Q := by
  funext n z
  unfold characteristicFamily
  have hm : Measurable (frestrictLe (π := fun _ => ℤ) n) := measurable_frestrictLe n
  rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, transform_add]
  change transform ((a : ℝ≥0∞) • P.map (frestrictLe n)) z +
      transform ((b : ℝ≥0∞) • Q.map (frestrictLe n)) z = _
  simp only [transform_smul, ENNReal.coe_toReal, Pi.add_apply, Pi.smul_apply]

private theorem characteristicFamily_infinitePi
    (μ : Measure ℤ) [IsProbabilityMeasure μ] (n : ℕ) (z : Prefix Circle n) :
    characteristicFamily (Measure.infinitePi (fun _ : ℕ => μ)) n z =
      ∏ i, ∫ x : ℤ, (z i : ℂ) ^ x ∂μ := by
  unfold characteristicFamily
  rw [show frestrictLe (π := fun _ => ℤ) n = (Finset.Iic n).restrict from rfl,
    Measure.infinitePi_map_restrict, transform_pi]

private theorem extreme_product_in_family {S : Set Family}
    (hS : ∀ G ∈ S, ∃ P : Measure (ℕ → ℤ), IsProbabilityMeasure P ∧
      ExchangeableProduct.Exchangeable P ∧ characteristicFamily P = G)
    (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : characteristicFamily (Measure.infinitePi (fun _ : ℕ => μ)) ∈ S) :
    characteristicFamily (Measure.infinitePi (fun _ : ℕ => μ)) ∈ S.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨hμ, ?_⟩
  intro F hF G hG hseg
  obtain ⟨a, b, ha, hb, _, hab⟩ := hseg
  obtain ⟨P, hP, hPex, hPF⟩ := hS F hF
  obtain ⟨Q, hQ, _, hQG⟩ := hS G hG
  let a' : ℝ≥0 := ⟨a, ha.le⟩
  let b' : ℝ≥0 := ⟨b, hb.le⟩
  have heq : a' • P + b' • Q = Measure.infinitePi (fun _ : ℕ => μ) := by
    apply characteristicFamily_injective
    rw [characteristicFamily_combination, hPF, hQG]
    exact hab
  have hle : (a' : ℝ≥0∞) • P ≤ Measure.infinitePi (fun _ : ℕ => μ) := by
    change a' • P ≤ _
    rw [← heq]
    exact le_add_of_nonneg_right bot_le
  have hac : P ≪ Measure.infinitePi (fun _ : ℕ => μ) :=
    (Measure.AbsolutelyContinuous.refl P).smul_right
      (by exact_mod_cast (show a' ≠ 0 from NNReal.ne_iff.mp ha.ne')) |>.trans hle.absolutelyContinuous
  rw [← hPF, ExchangeableProduct.eq_infinitePi_of_exchangeable μ P hac hPex]

/-- Proposition 11.2. If a coherent family factorizes through the rank-one
mixture in (116), it is extreme in the projective mixture class. -/
theorem proposition112 {Index : ℕ → Type*} (B : PositiveTorusBasis Index)
    {G : Family} (hG : G ∈ coherentFamily B) (p : PMF (Index 0))
    (hfactor : ∀ n z, G n z = ∏ i, mixture B 0 p (fun _ => z i)) :
    G ∈ (coherentFamily B).extremePoints ℝ := by
  let i₀ : Finset.Iic (0 : ℕ) := ⟨0, mem_Iic.2 le_rfl⟩
  let P := (p.bind (B.coefficients 0)).toMeasure
  let μ : Measure ℤ := P.map (fun x => x i₀)
  have hm : Measurable (fun x : Prefix ℤ 0 => x i₀) := measurable_pi_apply _
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    (inferInstanceAs (IsProbabilityMeasure (p.bind (B.coefficients 0)).toMeasure))
  have hone (z : Circle) : mixture B 0 p (fun _ => z) = ∫ x : ℤ, (z : ℂ) ^ x ∂μ := by
    rw [mixture_eq_transform, transform, integral_map hm.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    congr 1
    funext x
    exact Finset.prod_eq_single i₀ (fun j _ h => (h (Subsingleton.elim _ _)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)
  have heq : G = characteristicFamily (Measure.infinitePi (fun _ : ℕ => μ)) := by
    funext n z
    rw [characteristicFamily_infinitePi, hfactor]
    simp only [hone]
  rw [heq] at hG ⊢
  exact extreme_product_in_family (exchangeable_lift B) μ hG

end KM.FactorizationExtremality
