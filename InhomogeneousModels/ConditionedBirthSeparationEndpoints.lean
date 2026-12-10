module

public import InhomogeneousModels.ConditionedBirthSeparation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology NNReal ENNReal
open Set Filter MeasureTheory
namespace InhomogeneousModels.ConditionedBirthSeparation

open ConditionedSurvival

/-- Exponential Markov bound for two actual independent endpoint laws. -/
theorem endpoint_bad_le_of_moments (P : Fin 2 → ℕ → ℕ → ℝ)
    (hp : ∀ i x, DetStructures.CountingProbability (P i x)) (x : Fin 2 → ℕ)
    {r A B : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : (∑' y, ENNReal.ofReal (P 0 (x 0) y) * ENNReal.ofReal (r^y)) ≤ ENNReal.ofReal A)
    (h₁ : (∑' y, ENNReal.ofReal (P 1 (x 1) y) * ENNReal.ofReal ((r⁻¹)^y)) ≤ ENNReal.ofReal B) :
    (endpointLaw P hp x 1).real {y | y 1 ≤ y 0} ≤ A*B := by
  let μ := endpointLaw P hp x 1
  let bad : Set (Fin 2 → ℕ) := {y | y 1 ≤ y 0}
  let rs : Fin 2 → ℝ := fun i => if i=0 then r else r⁻¹
  let w (y : Fin 2 → ℕ) : ℝ≥0∞ := ∏ i, ENNReal.ofReal (rs i ^ y i)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hw (y : Fin 2 → ℕ) : w y = ENNReal.ofReal (r ^ y 0 * (r⁻¹) ^ y 1) := by
    rw [show w y = ∏ i, ENNReal.ofReal (rs i ^ y i) from rfl, Fin.prod_univ_two]
    simp only [rs, ite_eq_left rfl, ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
    rw [← ENNReal.ofReal_mul (pow_nonneg hr₀.le _)]
  have hb (y : Fin 2 → ℕ) (hy : y ∈ bad) : 1 ≤ w y := by
    rw [hw, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_pow, ← div_eq_mul_inv, one_le_div₀ (pow_pos hr₀ _)]
    exact pow_le_pow_right₀ hr hy
  have hterm (y : Fin 2 → ℕ) : ENNReal.ofReal (permutedMass P x 1 y) * w y =
      ∏ i, ENNReal.ofReal (P i (x i) (y i)) * ENNReal.ofReal (rs i ^ y i) := by
    rw [permutedMass, ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i _).1 _)]
    simp only [Equiv.Perm.one_apply]
    exact (Finset.prod_mul_distrib).symm
  have he : bad = ⋃ y : bad, ({y.val} : Set (Fin 2 → ℕ)) := by
    ext y
    simp only [mem_iUnion, mem_singleton_iff]
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨z,hz⟩ => hz ▸ z.property⟩
  have hμ : μ bad ≤ ENNReal.ofReal (A*B) := by
    rw [he]
    refine (measure_iUnion_le _).trans ?_
    simp_rw [show μ = endpointLaw P hp x 1 from rfl, endpointLaw_singleton]
    calc
      _ ≤ ∑' y : bad, ENNReal.ofReal (permutedMass P x 1 y.val) * w y.val :=
        ENNReal.tsum_le_tsum (fun y => by
          simpa only [mul_one] using mul_le_mul_right (hb y.val y.property)
            (ENNReal.ofReal (permutedMass P x 1 y.val)))
      _ ≤ ∑' y : Fin 2 → ℕ, ENNReal.ofReal (permutedMass P x 1 y) * w y :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (f := (Subtype.val : bad → (Fin 2 → ℕ))) Subtype.val_injective
          (fun y => ENNReal.ofReal (permutedMass P x 1 y) * w y)
      _ ≤ ENNReal.ofReal (A*B) := by
        simp_rw [hterm]
        let f (i : Fin 2) (v : ℕ) := ENNReal.ofReal (P i (x i) v) * ENNReal.ofReal (rs i ^ v)
        change (∑' y : Fin 2 → ℕ, ∏ i, f i (y i)) ≤ _
        rw [DetStructures.Path.ContinuousFDD.tsum_fin_prod f, Fin.prod_univ_two]
        change (∑' y, ENNReal.ofReal (P 0 (x 0) y) * ENNReal.ofReal (r^y)) *
          (∑' y, ENNReal.ofReal (P 1 (x 1) y) * ENNReal.ofReal ((r⁻¹)^y)) ≤ _
        rw [ENNReal.ofReal_mul hA]
        exact mul_le_mul' h₀ h₁
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
  simpa only [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hA hB)] using hh

def endpointKernel {n : ℕ} (b : Fin n → Rates) (t : ℝ≥0) (i : Fin n) : ℕ → ℕ → ℝ :=
  birthMass (b i) t

theorem endpointKernel_probability {n : ℕ} (b : Fin n → Rates) (t : ℝ≥0) (i : Fin n) (x : ℕ) :
    DetStructures.CountingProbability (endpointKernel b t i x) :=
  ⟨birthMass_nonneg _ t x, (birthMass_hasSum _ t x).summable, (birthMass_hasSum _ t x).tsum_eq⟩

theorem birth_endpoint_bad_le (b : Fin 2 → Rates) {U L r : ℝ}
    (hU : ∀ x, (b 0).atSite x ≤ U) (hL₀ : 0 ≤ L) (hL : ∀ x, L ≤ (b 1).atSite x)
    (hr : 1 < r) (t : ℝ≥0) (x : Fin 2 → ℕ) :
    (endpointLaw (endpointKernel b t) (endpointKernel_probability b t) x 1).real {y | y 1 ≤ y 0} ≤
      Real.exp ((t : ℝ) * (U*(r-1)+L*(r⁻¹-1))) * (r ^ x 0 * (r⁻¹) ^ x 1) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have h := endpoint_bad_le_of_moments (endpointKernel b t) (endpointKernel_probability b t) x hr.le
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr₀.le _))
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr hr₀.le) _))
    (birthMass_forward_moment_le (b 0) hU hr.le t (x 0))
    (birthMass_reciprocal_moment_le (b 1) hL₀ hL hr t (x 1))
  refine h.trans_eq ?_
  rw [show (Real.exp ((t : ℝ)*U*(r-1)) * r^x 0) *
      (Real.exp ((t : ℝ)*L*(r⁻¹-1)) * (r⁻¹)^x 1) =
      (Real.exp ((t : ℝ)*U*(r-1)) * Real.exp ((t : ℝ)*L*(r⁻¹-1))) *
        (r^x 0 * (r⁻¹)^x 1) by ring, ← Real.exp_add]
  congr 2
  ring

/-- Strictly separated homogeneous rates give a negative exponential drift. -/
theorem exists_negative_pair_exponent {U L : ℝ} (hU : 0 < U) (hUL : U < L) :
    ∃ r : ℝ, 1 < r ∧ U*(r-1)+L*(r⁻¹-1) < 0 := by
  have hratio : 1 < L/U := (lt_div_iff₀ hU).mpr (by simpa only [one_mul] using hUL)
  obtain ⟨r, hr, hrL⟩ := exists_between hratio
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hUr : U*r < L := by nlinarith [(lt_div_iff₀ hU).mp hrL]
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hUr)
  have he : (U*(r-1)+L*(r⁻¹-1))*r = (r-1)*(U*r-L) := by
    field_simp
    ring
  refine ⟨r, hr, ?_⟩
  have hh : (U*(r-1)+L*(r⁻¹-1))*r < 0 := he ▸ hneg
  by_contra hn
  have hp := mul_nonneg (le_of_not_gt hn) hr₀.le
  linarith

theorem birth_endpointBad_tendsto (b : Fin 2 → Rates) {U L : ℝ}
    (hU : ∀ x, (b 0).atSite x ≤ U) (hL₀ : 0 ≤ L) (hL : ∀ x, L ≤ (b 1).atSite x)
    (hUL : U < L) (x : Fin 2 → ℕ) :
    Tendsto (fun t : ℝ≥0 =>
      (endpointLaw (endpointKernel b t) (endpointKernel_probability b t) x 1).real {y | y 1 ≤ y 0})
      atTop (𝓝 0) := by
  have hU₀ : 0 < U := ((b 0).atSite_pos 0).trans_le (hU 0)
  obtain ⟨r, hr, hneg⟩ := exists_negative_pair_exponent hU₀ hUL
  have htime : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlim := (Real.tendsto_exp_atBot.comp (htime.atTop_mul_const_of_neg hneg)).mul_const
    (r ^ x 0 * (r⁻¹) ^ x 1)
  rw [zero_mul] at hlim
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun t => birth_endpoint_bad_le b hU hL₀ hL hr t x) hlim

/-- Equation (103) under the literal source gap (16), with arbitrary
starting sites rather than an ordered-start restriction. -/
theorem tilted_endpointBad_tendsto (a : Rates) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : a.spread < γ 1 - γ 0) (x : Fin 2 → ℕ) :
    Tendsto (fun t : ℝ≥0 =>
      (endpointLaw (endpointKernel (ConditionedBirth.tiltedFamily a γ hγ) t)
        (endpointKernel_probability _ t) x 1).real {y | y 1 ≤ y 0}) atTop (𝓝 0) := by
  apply birth_endpointBad_tendsto (U := a.upper+γ 0) (L := a.lower+γ 1)
  · intro u
    change a.atSite u + γ 0 ≤ a.upper + γ 0
    linarith [a.atSite_le_upper u]
  · exact add_nonneg a.lowerPositive.le (hγ 1)
  · intro u
    change a.lower+γ 1 ≤ a.atSite u+γ 1
    linarith [a.lower_le u]
  · dsimp [Rates.spread] at hgap
    linarith


/-- Equation (103) for the whole independent row, with arbitrary permuted
starting sites, under exactly the adjacent source gaps (16). -/
theorem tilted_orderedProbability_tendsto (a : Rates) {n : ℕ} (γ : Fin (n+1) → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ∀ i : Fin n, a.spread < γ i.succ - γ i.castSucc)
    (x : Fin (n+1) → ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Tendsto (fun t : ℝ≥0 => orderedProbability
      (fun i => levelTiltMass .pureBirth a (γ i) (hγ i) t) x σ) atTop (𝓝 1) := by
  let b := ConditionedBirth.tiltedFamily a γ hγ
  let M (t : ℝ≥0) := endpointLaw (endpointKernel b t) (endpointKernel_probability b t) x σ
  have hM (t : ℝ≥0) : IsProbabilityMeasure (M t) := by dsimp [M]; infer_instance
  have hord := measure_ordered_tendsto_one (l := atTop) M hM (fun i => ?_)
  · convert hord using 1
    funext t
    exact orderedProbability_eq_measure _ (endpointKernel_probability b t) x σ
  · let e : Fin 2 ↪ Fin (n+1) :=
      ⟨![i.castSucc, i.succ], by
        intro j k h
        fin_cases j <;> fin_cases k <;> simp_all [Fin.ne_of_lt Fin.castSucc_lt_succ, Fin.ne_of_gt Fin.castSucc_lt_succ]⟩
    have hpair := tilted_endpointBad_tendsto a (fun j : Fin 2 => γ (e j))
      (fun j => hγ (e j)) (by change a.spread < γ i.succ - γ i.castSucc; exact hgap i)
      (fun j => x (σ (e j)))
    convert hpair using 1
    funext t
    have hm := endpointLaw_map_embedding (endpointKernel b t) (endpointKernel_probability b t) x σ e
    change (M t).map (fun (y : Fin (n+1) → ℕ) j => y (e j)) =
      endpointLaw (endpointKernel (ConditionedBirth.tiltedFamily a (fun j : Fin 2 => γ (e j))
        (fun j => hγ (e j))) t) (endpointKernel_probability _ t) (fun j => x (σ (e j))) 1 at hm
    have hmeas : Measurable (fun (y : Fin (n+1) → ℕ) j => y (e j)) :=
      Measurable.of_eval (fun j => measurable_pi_apply (e j))
    have hbadmeas : MeasurableSet {y : Fin 2 → ℕ | y 1 ≤ y 0} := (Set.to_countable _).measurableSet
    change (M t).real {y | y i.succ ≤ y i.castSucc} = _
    rw [← hm]
    simp only [Measure.real]
    rw [Measure.map_apply hmeas hbadmeas]
    rfl

/-- Natural horizons used by the actual infinite-survival limiting event. -/
theorem tilted_orderedProbability_nat_tendsto (a : Rates) {n : ℕ} (γ : Fin (n+1) → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ∀ i : Fin n, a.spread < γ i.succ - γ i.castSucc)
    (x : Fin (n+1) → ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Tendsto (fun k : ℕ => orderedProbability
      (fun i => levelTiltMass .pureBirth a (γ i) (hγ i) (k : ℝ≥0)) x σ) atTop (𝓝 1) :=
  (tilted_orderedProbability_tendsto a γ hγ hgap x σ).comp tendsto_natCast_atTop_atTop

end InhomogeneousModels.ConditionedBirthSeparation
