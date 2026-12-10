module

public import InhomogeneousModels.ScalarDiscrete
public import InhomogeneousModels.ScalarContourParameters
public import InhomogeneousModels.RowDeterminant
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The actual countable factor parameters and symbol in Definition 2.36,
equations (21)--(22). The geometric restriction is written in product form,
so that zero spread and zero geometric parameters retain their source scope. -/
@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
noncomputable section
namespace InhomogeneousModels

/-- The nonnegative sorted summable parameters of (21), indexed from zero. -/
structure GraphParameters (a : Rates) where
  alpha : ℕ → ℝ
  beta : ℕ → ℝ
  alpha_nonneg : ∀ i, 0 ≤ alpha i
  beta_nonneg : ∀ i, 0 ≤ beta i
  alpha_antitone : Antitone alpha
  beta_antitone : Antitone beta
  summable : Summable (fun i => alpha i + beta i)
  alpha_bound : alpha 0 ≤ a.upper⁻¹
  beta_bound : beta 0 * a.spread < 1
  time : ℝ≥0

namespace GraphParameters
variable {a : Rates}

def factor (ω : GraphParameters a) (i : ℕ) (z : ℂ) : ℂ :=
  (1 - (ω.alpha i : ℂ) * z) / (1 + (ω.beta i : ℂ) * z)

def prefixSymbol (ω : GraphParameters a) (m : ℕ) (z : ℂ) : ℂ :=
  birthSymbol ω.time z * ∏ i ∈ Finset.range m, ω.factor i z

def symbol (ω : GraphParameters a) (z : ℂ) : ℂ :=
  birthSymbol ω.time z * ∏' i, ω.factor i z

                                                                                 
theorem prefixSymbol_eq_packedSymbol (ω : GraphParameters a) (m : ℕ) :
    ω.prefixSymbol m = packedSymbol ((List.range m).map ω.alpha)
      ((List.range m).map ω.beta) ω.time := by
  funext z
  have hp (f : ℕ → ℂ) : (List.map f (List.range m)).prod = ∏ i ∈ Finset.range m, f i := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, ih, Finset.prod_range_succ]
  simp only [prefixSymbol, factor, packedSymbol, List.map_map]
  rw [Finset.prod_div_distrib]
  simp only [geometricSymbol, bernoulliSymbol, div_eq_mul_inv]
  simp only [hp, ← Finset.prod_inv_distrib, Function.comp_apply]
  simp only [mul_comm]

theorem alpha_le_head (ω : GraphParameters a) (i : ℕ) : ω.alpha i ≤ ω.alpha 0 :=
  ω.alpha_antitone (Nat.zero_le i)

theorem beta_le_head (ω : GraphParameters a) (i : ℕ) : ω.beta i ≤ ω.beta 0 :=
  ω.beta_antitone (Nat.zero_le i)

theorem bernoulliBound (ω : GraphParameters a) (i : ℕ) : BernoulliBound a (ω.alpha i) :=
  ⟨ω.alpha_nonneg i, (ω.alpha_le_head i).trans ω.alpha_bound⟩

theorem geometricBound (ω : GraphParameters a) (i : ℕ) : GeometricBound a (ω.beta i) :=
  ⟨ω.beta_nonneg i, (mul_le_mul_of_nonneg_right (ω.beta_le_head i) a.spread_nonneg).trans_lt ω.beta_bound⟩

theorem alpha_summable (ω : GraphParameters a) : Summable ω.alpha :=
  ω.summable.of_nonneg_of_le ω.alpha_nonneg (fun i => le_add_of_nonneg_right (ω.beta_nonneg i))

theorem beta_summable (ω : GraphParameters a) : Summable ω.beta :=
  ω.summable.of_nonneg_of_le ω.beta_nonneg (fun i => le_add_of_nonneg_left (ω.alpha_nonneg i))

theorem beta_eq_zero_of_head_zero (ω : GraphParameters a) (hβ : ω.beta 0 = 0) (i : ℕ) :
    ω.beta i = 0 := le_antisymm ((ω.beta_le_head i).trans_eq hβ) (ω.beta_nonneg i)

/-- A single half-plane margin exists for every parameter sequence in (21). -/
theorem exists_halfPlane (ω : GraphParameters a) :
    ∃ R : ℝ, a.spread < R ∧ ω.beta 0 * R < 1 := by
  by_cases hβ : ω.beta 0 = 0
  · exact ⟨a.spread + 1, by linarith, by simp [hβ]⟩
  · have hb : 0 < ω.beta 0 := lt_of_le_of_ne (ω.beta_nonneg 0) (Ne.symm hβ)
    obtain ⟨R, hR, hR'⟩ := exists_between ((lt_div_iff₀ hb).mpr (by simpa [mul_comm] using ω.beta_bound))
    refine ⟨R, hR, ?_⟩
    have hh := (lt_div_iff₀ hb).mp hR'
    nlinarith

theorem denominator_norm_lower (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (_hβR : ω.beta 0 * R < 1) (i : ℕ) {z : ℂ}
    (hz : z ∈ halfPlane R) : 1 - ω.beta 0 * R ≤ ‖1 + (ω.beta i : ℂ) * z‖ := by
  have hRpos : 0 < R := a.spread_nonneg.trans_lt hR
  have hh := mul_le_mul_of_nonneg_left (le_of_lt hz) (ω.beta_nonneg i)
  have hb := mul_le_mul_of_nonneg_right (ω.beta_le_head i) hRpos.le
  have hre : 1 - ω.beta 0 * R ≤ (1 + (ω.beta i : ℂ) * z).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  exact hre.trans (Complex.re_le_norm _)

theorem denominator_ne_zero (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (i : ℕ) {z : ℂ}
    (hz : z ∈ halfPlane R) : 1 + (ω.beta i : ℂ) * z ≠ 0 := by
  have hh := ω.denominator_norm_lower hR hβR i hz
  intro he
  rw [he, norm_zero] at hh
  linarith

theorem differentiableOn_factor (ω : GraphParameters a) {R : ℝ}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (i : ℕ) :
    DifferentiableOn ℂ (ω.factor i) (halfPlane R) := by
  apply DifferentiableOn.div
  · exact (differentiable_bernoulliSymbol (ω.alpha i)).differentiableOn
  · exact ((differentiable_const (c := (1 : ℂ))).add
      ((differentiable_const (c := (ω.beta i : ℂ))).mul differentiable_id)).differentiableOn
  · exact fun z hz => ω.denominator_ne_zero hR hβR i hz

end GraphParameters
end InhomogeneousModels
