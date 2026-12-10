module

public import KM.Remark114Injectivity
public import KM.UniformSpectralExpansion
public import KM.SpectralEvolutionComposition
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The actual generating-function identity (83) on the entire compact
spectral cube, including coincident arguments. -/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Finset Set Filter
open scoped Topology BigOperators ENNReal

namespace KM.Remark114

open CoherentSpectralMass HalfLineChambers SpectralEvolution
open DetStructures.KM.CountableCauchyBinet (Ordered)

private theorem Q_zero_eval (R : Rates) (z : ℝ) : (Q R false 0).eval z = 1 := by
  simp [Q]

private theorem polyValue_real (R : Rates) (i : ℕ) (z : ℝ) :
    polyValue R false i (z : ℂ) = (((Q R false i).eval z : ℝ) : ℂ) :=
  Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) z

private theorem heat_series_real (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (z : ℝ) :
    HasSum (fun j => transition E.rates false t (natSite E.rates E.halfLine i)
      (natSite E.rates E.halfLine j) * (Q E.rates false j).eval z)
      (Real.exp (-t*z) * (Q E.rates false i).eval z) := by
  apply Complex.hasSum_ofReal.mp
  push_cast
  simpa only [← polyValue_real, ← Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, BoundedPaths.liveSite, natSite] using
    UniformSpectralExpansion.transition_polyValue_hasSum E false t ht i (z : ℂ)

theorem generatingCoefficient_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hcompact : IsCompact w.support) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) {k : ℕ} (i : Fin k) (z : ℝ) :
    HasSum (fun j => generatingCoefficient R false w (fun x => Real.exp (-t*x)*p.eval x)
        k i j * (Q R false j).eval z)
      (z ^ i.val * (Real.exp (-t*z) * p.eval z)) := by
  obtain ⟨M, hM, hb, hd⟩ := exists_common_rate_bound_of_isCompact_support hA.1 hL hw hcompact
  let E : BoundedPaths.Environment := ⟨R, hL, hA.1, M, hM, hb, hd⟩
  let g : Polynomial ℝ := p * Polynomial.X ^ i.val
  let c := polynomialBasisCoeff R hA.1 false g 0
  let K (a b : ℕ) := transition R false t (natSite R hL a) (natSite R hL b)
  have hrow (j : ℕ) :
      generatingCoefficient R false w (fun x => Real.exp (-t*x)*p.eval x) k i j =
        ∑ a ∈ c.support, c a * K a j := by
    have he : generatingCoefficient R false w (fun x => Real.exp (-t*x)*p.eval x) k i j =
        spectralEntry R false w (fun x => Real.exp (-t*x)*g.eval x) 0 j := by
      simp only [generatingCoefficient, spectralEntry, Matrix.of_apply]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [Q_zero_eval, g, eval_mul, eval_pow, eval_X, one_mul]
        ring
    rw [he]
    exact spectralEntry_expPolynomial_left hL hA hw false t ht g 0 j
  have hsum := hasSum_sum (s := c.support) fun a _ =>
    ((show HasSum (fun j => K a j * (Q R false j).eval z)
        (Real.exp (-t*z) * (Q R false a).eval z) from heat_series_real E t ht a z).mul_left (c a))
  have hc : (∑ a ∈ c.support, c a * (Q R false a).eval z) = g.eval z := by
    have h := congrArg (fun q : Polynomial ℝ => q.eval z) (polynomial_expand_repr R hA.1 false g 0)
    simpa only [c, eval_finsetSum, eval_smul, smul_eq_mul, eval_mul, Q_zero_eval, mul_one] using h
  have hright : (∑ a ∈ c.support, c a * (Real.exp (-t*z) * (Q R false a).eval z)) =
      z ^ i.val * (Real.exp (-t*z) * p.eval z) := by
    calc
      _ = (∑ a ∈ c.support, c a * (Q R false a).eval z) * Real.exp (-t*z) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [hc]; simp only [g, eval_mul, eval_pow, eval_X]; ring
  rw [← hright]
  apply hsum.congr_fun
  intro j
  rw [hrow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem continuousOn_realMixture (R : Rates) (hL : R.lattice = .halfLine)
    {Iplus : ℝ} (hI : 0 < Iplus) (hP : LaurentPositive R hL Iplus)
    (n : ℕ) (p : PMF (Ordered (n+1))) :
    ContinuousOn (realMixture R hL n p) (Set.univ.pi (fun _ => Icc 0 Iplus)) := by
  apply continuousOn_tsum
    (fun ν => (continuous_const.mul (continuous_generatingWeight R hL n ν)).continuousOn)
    (DetStructures.pmf_toReal_countingProbability p).2.1
  intro ν x hx
  change ‖(p ν).toReal * generatingWeight R hL false n ν x‖ ≤ (p ν).toReal
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg
    (norm_generatingWeight_le_one R hL hI hP n ν x (mem_univ_pi.mp hx))

private theorem cube_approximation {Iplus : ℝ} (hI : 0 < Iplus) {k : ℕ}
    (x : Fin k → ℝ) (hx : ∀ i, x i ∈ Icc 0 Iplus) :
    ∃ a : ℕ → Fin k → ℝ, Tendsto a atTop (𝓝 x) ∧
      (∀ m i, a m i ∈ Icc 0 Iplus) ∧ ∀ᶠ m in atTop, Function.Injective (a m) := by
  let y (i : Fin k) := Iplus * ((i.val : ℝ)+1) / (k+1)
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ)+1)
  let a (m : ℕ) (i : Fin k) := (1-ε m) * x i + ε m * y i
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto a atTop (𝓝 x) := by
    apply tendsto_pi_nhds.2
    intro i
    simpa only [a, sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hε).mul_const (x i)).add (hε.mul_const (y i))
  have hεpos (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have hεle (m : ℕ) : ε m ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hy (i : Fin k) : y i ∈ Icc 0 Iplus := by
    constructor
    · dsimp [y]
      positivity
    · dsimp [y]
      apply (div_le_iff₀ (by positivity)).2
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_succ i.isLt.le)) hI.le
  have hyinj : Function.Injective y := by
    intro i j hij
    dsimp [y] at hij
    have h₁ := (div_left_inj' (show (k : ℝ)+1 ≠ 0 by positivity)).mp hij
    have h₂ := mul_left_cancel₀ hI.ne' h₁
    apply Fin.ext
    exact_mod_cast (add_right_cancel h₂)
  refine ⟨a, hlim, ?_, ?_⟩
  · intro m i
    have hno : 0 ≤ 1-ε m := sub_nonneg.mpr (hεle m)
    refine ⟨add_nonneg (mul_nonneg hno (hx i).1) (mul_nonneg (hεpos m).le (hy i).1), ?_⟩
    calc
      a m i ≤ (1-ε m) * Iplus + ε m * Iplus :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 hno)
          (mul_le_mul_of_nonneg_left (hy i).2 (hεpos m).le)
      _ = Iplus := by ring
  · have hpair : ∀ i j : Fin k, ∀ᶠ m in atTop, a m i = a m j → i = j := by
      intro i j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ _ => hij
      · by_cases hxy : x i = x j
        · exact Filter.Eventually.of_forall fun m h => by
            change (1-ε m) * x i + ε m * y i = (1-ε m) * x j + ε m * y j at h
            rw [hxy] at h
            exact (hij (hyinj (mul_left_cancel₀ (hεpos m).ne' (add_left_cancel h)))).elim
        · have hdiff : Tendsto (fun m => a m i - a m j) atTop (𝓝 (x i - x j)) :=
            ((tendsto_pi_nhds.mp hlim) i).sub ((tendsto_pi_nhds.mp hlim) j)
          have hm : ({0} : Set ℝ)ᶜ ∈ 𝓝 (x i - x j) :=
            isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hxy)
          exact (hdiff.eventually hm).mono fun _ h he => (h (sub_eq_zero.mpr he)).elim
    exact (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)).mono
      fun m h i j hv => h i j hv

/-- The genuine spectral masses give the product multiplier on every
point of the compact cube. The only probability hypothesis is that the
actual coefficients are the specified PMF masses. -/
theorem generatingProduct {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {Iplus : ℝ} (hI : 0 < Iplus) (hS : w.support ⊆ Icc 0 Iplus)
    (hP : LaurentPositive R hL Iplus) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ)
    (n : ℕ) (m : PMF (Ordered (n+1)))
    (hm : ∀ ν, (m ν).toReal = mass R hL false w (fun x => Real.exp (-t*x)*p.eval x) n
      (sourceOrdered R hL ν))
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ Icc 0 Iplus) :
    realMixture R hL n m x = ∏ i, Real.exp (-t*x i)*p.eval (x i) := by
  have hc : IsCompact w.support := isCompact_Icc.of_isClosed_subset Measure.isClosed_support hS
  let ψ (u : ℝ) := Real.exp (-t*u)*p.eval u
  have hdist (u : Fin (n+1) → ℝ) (hu : Function.Injective u) :
      realMixture R hL n m u = ∏ i, ψ (u i) := by
    simp only [realMixture, hm]
    exact (lemma83_unordered R hA.1 hL false w ψ n u hu
      (fun i j => generatingCoefficient_hasSum hL hA hw hc t ht p i (u j))).tsum_eq
  obtain ⟨a, ha, hacube, hainj⟩ := cube_approximation hI x hx
  have hmcont := continuousOn_realMixture R hL hI hP n m
  have ha' : Tendsto a atTop (𝓝[Set.univ.pi (fun _ => Icc 0 Iplus)] x) :=
    tendsto_nhdsWithin_iff.2 ⟨ha, Filter.Eventually.of_forall fun k => mem_univ_pi.mpr (hacube k)⟩
  have hmlim := (hmcont x (mem_univ_pi.mpr hx)).tendsto.comp ha'
  have hprod : Continuous (fun u : Fin (n+1) → ℝ => ∏ i, ψ (u i)) := by
    unfold ψ
    fun_prop
  have hplim := (hprod.tendsto x).comp ha
  exact tendsto_nhds_unique hmlim
    ((tendsto_congr' (hainj.mono fun k hk => hdist (a k) hk)).2 hplim)

end KM.Remark114
