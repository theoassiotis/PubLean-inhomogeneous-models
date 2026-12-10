module

public import InhomogeneousModels.ScalarToeplitz
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section
noncomputable section
open scoped BigOperators
open Set
namespace InhomogeneousModels

private def birthStep (a : Rates) (x y : ℕ) : ℝ :=
  a.atSite x / a.upper * delta (x + 1) y +
    (1 - a.atSite x / a.upper) * delta x y

theorem Rates.atSite_le_upper (a : Rates) (x : ℕ) : a.atSite x ≤ a.upper :=
  le_csSup a.boundedAbove (mem_range_self x)

theorem Rates.upper_pos (a : Rates) : 0 < a.upper :=
  (a.atSite_pos 0).trans_le (a.atSite_le_upper 0)

private theorem birthStep_power_succ (a : Rates) (n x y : ℕ) :
    kernelPower (birthStep a) (n + 1) x y =
      a.atSite x / a.upper * kernelPower (birthStep a) n (x + 1) y +
      (1 - a.atSite x / a.upper) * kernelPower (birthStep a) n x y := by
  classical
  simp only [kernelPower, compose, birthStep, add_mul]
  have hs (z : ℕ) (b : ℝ) : Summable
      (fun c => b * delta z c * kernelPower (birthStep a) n c y) := by
    apply (hasSum_single z (fun c hc => ?_)).summable
    simp [delta, Ne.symm hc]
  rw [(hs (x + 1) _).tsum_add (hs x _)]
  simp [delta, eq_comm]

private theorem birthStep_power_bounds (a : Rates) (n x y : ℕ) :
    0 ≤ kernelPower (birthStep a) n x y ∧
      kernelPower (birthStep a) n x y ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [kernelPower, delta]; split_ifs <;> norm_num
  | succ n ih =>
    rw [birthStep_power_succ]
    have hpos : 0 ≤ a.atSite x / a.upper :=
      div_nonneg (a.atSite_pos x).le a.upper_pos.le
    have hle : a.atSite x / a.upper ≤ 1 :=
      (div_le_one a.upper_pos).mpr (a.atSite_le_upper x)
    constructor
    · exact add_nonneg (mul_nonneg hpos (ih (x + 1)).1)
        (mul_nonneg (sub_nonneg.mpr hle) (ih x).1)
    · calc
        _ ≤ a.atSite x / a.upper * 1 + (1 - a.atSite x / a.upper) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (x + 1)).2 hpos)
            (mul_le_mul_of_nonneg_left (ih x).2 (sub_nonneg.mpr hle))
        _ = 1 := by ring

/-- The embedded chain never moves to a smaller site. -/
theorem birthMass_eq_zero_of_lt (a : Rates) (t : ℝ) (x y : ℕ) (hyx : y < x) :
    birthMass a t x y = 0 := by
  have hp (n : ℕ) : ∀ x, y < x → kernelPower (birthStep a) n x y = 0 := by
    intro x hxy
    induction n generalizing x with
    | zero => simp [kernelPower, delta, Nat.ne_of_gt hxy]
    | succ n ih => rw [birthStep_power_succ, ih (x + 1) (by omega), ih x hxy]; ring
  change (∑' n : ℕ, _ * kernelPower (birthStep a) n x y) = 0
  simp only [hp _ x hyx, mul_zero, tsum_zero]

/-- The actual Poisson uniformization starts at the identity kernel. -/
theorem birthMass_zero (a : Rates) (x y : ℕ) : birthMass a 0 x y = delta x y := by
  change (∑' n : ℕ, _ * kernelPower (birthStep a) n x y) = _
  rw [tsum_eq_single 0]
  · simp [kernelPower]
  · intro n hn
    simp [zero_pow hn]

private theorem factorial_deriv_summable (M : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * M ^ (n - 1) / (n.factorial : ℝ)) := by
  apply (summable_nat_add_iff 1).1
  convert NormedSpace.expSeries_div_summable M using 1
  ext n
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Differentiation of a bounded-coefficient exponential generating series.
The coefficient shift is the elementary analytic input to uniformization. -/
theorem bounded_expSeries_hasDerivAt (q : ℕ → ℝ) (hq : ∀ n, ‖q n‖ ≤ 1) (t : ℝ) :
    HasDerivAt (fun v : ℝ => ∑' n : ℕ, v ^ n / (n.factorial : ℝ) * q n)
      (∑' n : ℕ, t ^ n / (n.factorial : ℝ) * q (n + 1)) t := by
  let M := |t| + 1
  let g (n : ℕ) (v : ℝ) := v ^ n / (n.factorial : ℝ) * q n
  let g' (n : ℕ) (v : ℝ) := (n : ℝ) * v ^ (n - 1) / (n.factorial : ℝ) * q n
  have hM : 0 < M := by dsimp [M]; positivity
  have ht : t ∈ Ioo (-M) M := by
    dsimp [M]
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  have hg (n : ℕ) (v : ℝ) : HasDerivAt (g n) (g' n v) v := by
    simpa only [g, g', mul_one, id_eq, Pi.pow_apply] using
      (((hasDerivAt_id v).pow n).div_const (n.factorial : ℝ)).mul_const (q n)
  have hbound (n : ℕ) (v : ℝ) (hv : v ∈ Ioo (-M) M) :
      ‖g' n v‖ ≤ (n : ℝ) * M ^ (n - 1) / (n.factorial : ℝ) := by
    have hv' : ‖v‖ ≤ M := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hv.1.le, hv.2.le⟩
    dsimp only [g']
    rw [norm_mul, norm_div, norm_mul, norm_natCast, norm_pow, norm_natCast]
    calc
      _ ≤ (n : ℝ) * M ^ (n - 1) / (n.factorial : ℝ) * 1 := by
        gcongr
        exact hq n
      _ = _ := by ring
  have hzero : Summable (fun n => g n 0) := by
    apply (hasSum_single 0 (fun n hn => ?_)).summable
    simp [g, zero_pow hn]
  have h := hasDerivAt_tsum_of_isPreconnected (factorial_deriv_summable M)
    isOpen_Ioo (convex_Ioo (-M) M).isPreconnected
    (fun n v _ => hg n v) hbound
    (show (0 : ℝ) ∈ Ioo (-M) M by constructor <;> linarith) hzero ht
  have hs : Summable (fun n => g' n t) :=
    Summable.of_norm_bounded (factorial_deriv_summable M) (fun n => hbound n t ht)
  have heq (n : ℕ) : g' (n + 1) t = t ^ n / (n.factorial : ℝ) * q (n + 1) := by
    dsimp [g']
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hs.tsum_eq_zero_add] at h
  simpa only [g', Nat.cast_zero, zero_mul, zero_div, zero_add, heq] using h

private theorem bounded_expSeries_summable (q : ℕ → ℝ) (hq : ∀ n, ‖q n‖ ≤ 1)
    (t : ℝ) : Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ) * q n) := by
  apply Summable.of_norm_bounded (NormedSpace.expSeries_div_summable ‖t‖)
  intro n
  rw [norm_mul, norm_div, norm_pow, norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (hq n)

private def birthSeries (a : Rates) (v : ℝ) (x y : ℕ) : ℝ :=
  ∑' n : ℕ, v ^ n / (n.factorial : ℝ) * kernelPower (birthStep a) n x y

private theorem birthSeries_summable (a : Rates) (v : ℝ) (x y : ℕ) :
    Summable (fun n : ℕ => v ^ n / (n.factorial : ℝ) *
      kernelPower (birthStep a) n x y) :=
  bounded_expSeries_summable _ (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (birthStep_power_bounds a n x y).1]
    exact (birthStep_power_bounds a n x y).2) v

private theorem birthMass_eq_exp_mul_series (a : Rates) (t : ℝ) (x y : ℕ) :
    birthMass a t x y = Real.exp (-(a.upper * t)) * birthSeries a (a.upper * t) x y := by
  change (∑' n : ℕ, _ * kernelPower (birthStep a) n x y) = _
  rw [birthSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

/-- The literal uniformization satisfies the backward Kolmogorov equation.
This holds for every real time; the probability interpretation uses nonnegative time. -/
theorem birthMass_hasDerivAt (a : Rates) (t : ℝ) (x y : ℕ) :
    HasDerivAt (fun s : ℝ => birthMass a s x y)
      (a.atSite x * (birthMass a t (x + 1) y - birthMass a t x y)) t := by
  let v := a.upper * t
  have hq (n : ℕ) : ‖kernelPower (birthStep a) n x y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (birthStep_power_bounds a n x y).1]
    exact (birthStep_power_bounds a n x y).2
  have hs := bounded_expSeries_hasDerivAt (fun n => kernelPower (birthStep a) n x y) hq v
  have hshift : (∑' n : ℕ, v ^ n / (n.factorial : ℝ) *
      kernelPower (birthStep a) (n + 1) x y) =
      a.atSite x / a.upper * birthSeries a v (x + 1) y +
        (1 - a.atSite x / a.upper) * birthSeries a v x y := by
    simp_rw [birthStep_power_succ]
    have h₁ := (birthSeries_summable a v (x + 1) y).mul_left (a.atSite x / a.upper)
    have h₀ := (birthSeries_summable a v x y).mul_left (1 - a.atSite x / a.upper)
    calc
      _ = ∑' n : ℕ,
          (a.atSite x / a.upper * (v ^ n / (n.factorial : ℝ) *
            kernelPower (birthStep a) n (x + 1) y) +
          (1 - a.atSite x / a.upper) * (v ^ n / (n.factorial : ℝ) *
            kernelPower (birthStep a) n x y)) := by
        apply tsum_congr
        intro n
        ring
      _ = _ := by rw [h₁.tsum_add h₀, tsum_mul_left, tsum_mul_left]; rfl
  rw [hshift] at hs
  have hcomp := hs.comp t ((hasDerivAt_id t).const_mul a.upper)
  have he := (((hasDerivAt_id t).const_mul a.upper).neg).exp
  have hh := he.mul hcomp
  convert hh using 1
  · funext s
    exact birthMass_eq_exp_mul_series a s x y
  · simp only [Function.comp_apply, id_eq, mul_one]
    rw [birthMass_eq_exp_mul_series, birthMass_eq_exp_mul_series]
    dsimp only [v]
    change a.atSite x *
        (Real.exp (-(a.upper * t)) * birthSeries a (a.upper * t) (x + 1) y -
          Real.exp (-(a.upper * t)) * birthSeries a (a.upper * t) x y) =
      Real.exp (-(a.upper * t)) * -a.upper * birthSeries a (a.upper * t) x y +
        Real.exp (-(a.upper * t)) *
          ((a.atSite x / a.upper * birthSeries a (a.upper * t) (x + 1) y +
            (1 - a.atSite x / a.upper) * birthSeries a (a.upper * t) x y) * a.upper)
    have hu := a.upper_pos.ne'
    field_simp
    ring

/-- Uniqueness for the scalar inhomogeneous equation used at each triangular entry. -/
theorem scalar_birth_backward_unique (r : ℝ) (f g h : ℝ → ℂ)
    (hf : ∀ t, 0 ≤ t → HasDerivAt f ((r : ℂ) * (h t - f t)) t)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g ((r : ℂ) * (h t - g t)) t)
    (hzero : f 0 = g 0) (t : ℝ) (ht : 0 ≤ t) : f t = g t := by
  let F (s : ℝ) : ℂ := (Real.exp (r * s) : ℂ) * (f s - g s)
  have hF (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F 0 s := by
    have he := (((hasDerivAt_id s).const_mul r).exp).ofReal_comp
    convert he.mul ((hf s hs).sub (hg s hs)) using 1
    · rfl
    · simp only [id_eq, mul_one, Complex.ofReal_mul, Pi.sub_apply]
      ring
  have hconst := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun _ => 0) (C := 0)
    (fun s hs => (hF s hs).hasDerivWithinAt) (fun _ _ => by simp)
    (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht)
  have hval : F t = 0 := by
    have hnorm : ‖F t - F 0‖ = 0 := le_antisymm (by simpa using hconst) (norm_nonneg _)
    simpa [F, hzero] using sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hexp : (Real.exp (r * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left hexp)

/-- Backward Kolmogorov solutions with upper triangular support and common initial
values agree. Each entry is reduced to the previous scalar equation by induction. -/
theorem birth_backward_unique (a : Rates) (F G : ℝ → ℕ → ℕ → ℂ)
    (hF : ∀ t, 0 ≤ t → ∀ x y, HasDerivAt (fun s => F s x y)
      ((a.atSite x : ℂ) * (F t (x + 1) y - F t x y)) t)
    (hG : ∀ t, 0 ≤ t → ∀ x y, HasDerivAt (fun s => G s x y)
      ((a.atSite x : ℂ) * (G t (x + 1) y - G t x y)) t)
    (hzero : ∀ x y, F 0 x y = G 0 x y)
    (hFtri : ∀ t, 0 ≤ t → ∀ x y, y < x → F t x y = 0)
    (hGtri : ∀ t, 0 ≤ t → ∀ x y, y < x → G t x y = 0)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) : F t x y = G t x y := by
  suffices H : ∀ n x y, y - x = n → ∀ t, 0 ≤ t → F t x y = G t x y from
    H (y - x) x y rfl t ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hxy t ht
    by_cases hlt : y < x
    · rw [hFtri t ht x y hlt, hGtri t ht x y hlt]
    have hnext (s : ℝ) (hs : 0 ≤ s) : F s (x + 1) y = G s (x + 1) y := by
      by_cases hlt' : y < x + 1
      · rw [hFtri s hs (x + 1) y hlt', hGtri s hs (x + 1) y hlt']
      · exact ih (y - (x + 1)) (by omega) (x + 1) y rfl s hs
    exact scalar_birth_backward_unique (a.atSite x) (fun s => F s x y)
      (fun s => G s x y) (fun s => F s (x + 1) y)
      (fun s hs => hF s hs x y)
      (fun s hs => by rw [hnext s hs]; exact hG s hs x y)
      (hzero x y) t ht

/-- The remaining contour inputs for the paper's Kolmogorov-equation proof:
initial value, triangular support, and differentiation of the contour formula. -/
theorem lemma314_of_contour_backward
    (hinitial : ∀ (a : Rates) (R : ℝ) (C : Contour), 0 < R → RateContour a R C →
      ∀ x y, toeplitz a C (birthSymbol 0) x y = (delta x y : ℂ))
    (htriangular : ∀ (a : Rates) (R : ℝ) (C : Contour), 0 < R → RateContour a R C →
      ∀ t : ℝ, 0 ≤ t → ∀ x y, y < x → toeplitz a C (birthSymbol t) x y = 0)
    (hderivative : ∀ (a : Rates) (R : ℝ) (C : Contour), 0 < R → RateContour a R C →
      ∀ t : ℝ, 0 ≤ t → ∀ x y,
        HasDerivAt (fun s : ℝ => toeplitz a C (birthSymbol s) x y)
          ((a.atSite x : ℂ) * (toeplitz a C (birthSymbol t) (x + 1) y -
            toeplitz a C (birthSymbol t) x y)) t) : Lemma314 := by
  intro a R C hR hC t x y
  apply birth_backward_unique a
    (fun s => toeplitz a C (birthSymbol s)) (fun s x y => (birthMass a s x y : ℂ))
    (hderivative a R C hR hC)
  · intro s hs x y
    simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using
      (birthMass_hasDerivAt a s x y).ofReal_comp
  · intro x y
    rw [hinitial a R C hR hC, birthMass_zero]
    simp only [delta]
    split_ifs <;> norm_num
  · exact htriangular a R C hR hC
  · intro s hs x y hyx
    rw [birthMass_eq_zero_of_lt a s x y hyx, Complex.ofReal_zero]
  · exact t.coe_nonneg

end InhomogeneousModels
