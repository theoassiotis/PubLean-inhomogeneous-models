module

public import KM.CoherentFactorKernel
public import KM.CoherentFactorLaw
public import KM.BoundedSpectralMeasure

/-! Circle existence for the separated contour in arXiv:1709.10444v2,
Theorem 10.4. The finite list may contain zero parameters or be empty.
Positive factors are handled by their actual complex roots. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Matrix
open scoped BigOperators Topology

namespace KM.CoherentFactorSeparation
open CoherentFactorKernel (SeparatedRadius)
open CoherentFactorLaw (factorPolynomial linearPolynomial)

theorem eval₂_factorPolynomial (factors : List ℝ) (u : ℂ) :
    (factorPolynomial factors).eval₂ (algebraMap ℝ ℂ) u =
      (factors.map fun a : ℝ => 1-(a : ℂ)*u).prod := by
  induction factors with
  | nil => simp [factorPolynomial]
  | cons a factors ih =>
    change ((linearPolynomial a) * factorPolynomial factors).eval₂ (algebraMap ℝ ℂ) u = _
    simp [linearPolynomial, ih]

private theorem factor_ne_zero {a : ℝ} (ha : 0 ≤ a) (u : ℂ)
    (hu : 0 < a → ‖u‖ < a⁻¹) : 1 - (a : ℂ)*u ≠ 0 := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp
  · intro hz
    have habs := congrArg norm (sub_eq_zero.mp hz).symm
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_one] at habs
    have hlt := mul_lt_mul_of_pos_left (hu hpos) hpos
    rw [mul_inv_cancel₀ hpos.ne', habs] at hlt
    exact (lt_irrefl 1) hlt

/-- A closed disk strictly inside every positive factor root is zero-free
for the literal complex heat-and-factor multiplier. -/
theorem multiplier_ne_zero {factors : List ℝ} (hpos : ∀ a ∈ factors, 0 ≤ a)
    (t : ℝ) (u : ℂ) (hu : ∀ a ∈ factors, 0 < a → ‖u‖ < a⁻¹) :
    CoherentFactorKernel.multiplier t (factorPolynomial factors) u ≠ 0 := by
  rw [CoherentFactorKernel.multiplier, eval₂_factorPolynomial]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  induction factors with
  | nil => simp
  | cons a factors ih =>
    change (1-(a : ℂ)*u) * (factors.map fun a : ℝ => 1-(a : ℂ)*u).prod ≠ 0
    exact mul_ne_zero (factor_ne_zero (hpos a List.mem_cons_self) u (hu a List.mem_cons_self))
      (ih (fun b hb => hpos b (List.mem_cons_of_mem a hb))
        (fun b hb => hu b (List.mem_cons_of_mem a hb)))

/-- A good radius separates precisely when it is strictly below every
positive factor root. This also excludes roots on the contour. -/
theorem separatedRadius_iff {w : Measure ℝ} (t : ℝ) (factors : List ℝ)
    (hpos : ∀ a ∈ factors, 0 ≤ a) (r : ℝ) :
    SeparatedRadius w t (factorPolynomial factors) r ↔
      GoodRadius w r ∧ ∀ a ∈ factors, 0 < a → r < a⁻¹ := by
  constructor
  · rintro ⟨hgood, hdisk⟩
    refine ⟨hgood, fun a ha hap => lt_of_not_ge ?_⟩
    intro hra
    let u : ℂ := ((a⁻¹ : ℝ) : ℂ)
    have hu : u ∈ Metric.closedBall (0 : ℂ) r := by
      simpa only [u, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hap.le)] using hra
    apply hdisk u hu
    rw [CoherentFactorKernel.multiplier, eval₂_factorPolynomial]
    refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, ?_⟩))
    dsimp only [u]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hap.ne', Complex.ofReal_one, sub_self]
  · rintro ⟨hgood, hroot⟩
    refine ⟨hgood, fun u hu => multiplier_ne_zero hpos t u ?_⟩
    have hnorm : ‖u‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    exact fun a ha hap => hnorm.trans_lt (hroot a ha hap)

private theorem exists_radius_between {M : ℝ} (factors : List ℝ)
    (hsep : ∀ a ∈ factors, 0 < a → M < a⁻¹) :
    ∃ r : ℝ, M < r ∧ ∀ a ∈ factors, 0 < a → r < a⁻¹ := by
  induction factors with
  | nil => exact ⟨M+1, by linarith, by simp⟩
  | cons a factors ih =>
    obtain ⟨r, hr, htail⟩ := ih (fun b hb => hsep b (List.mem_cons_of_mem a hb))
    by_cases ha : 0 < a
    · have h := hsep a List.mem_cons_self ha
      let r' := min r ((M+a⁻¹)/2)
      refine ⟨r', lt_min hr (by linarith), ?_⟩
      intro b hb hbp
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (htail b hb hbp)
    · refine ⟨r, hr, ?_⟩
      intro b hb hbp
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (ha hbp).elim
      · exact htail b hb hbp

/-- A common explicit upper spectral bound below all positive factor
roots gives the actual support-enclosing, root-avoiding circle. -/
theorem exists_separatedRadius_of_support_le {w : Measure ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hsupport : w.support ⊆ Set.Icc 0 M)
    (t : ℝ) (factors : List ℝ) (hpos : ∀ a ∈ factors, 0 ≤ a)
    (hsep : ∀ a ∈ factors, 0 < a → M < a⁻¹) :
    ∃ r, SeparatedRadius w t (factorPolynomial factors) r := by
  obtain ⟨r, hr, hroots⟩ := exists_radius_between factors hsep
  refine ⟨r, (separatedRadius_iff t factors hpos r).mpr ⟨⟨lt_of_le_of_lt hM hr, ?_⟩, hroots⟩⟩
  intro x hx
  have hx' := hsupport hx
  rw [abs_of_nonneg hx'.1]
  exact hx'.2.trans_lt hr

/-- The literal condition (1/\alpha>I^+) for each positive parameter
guarantees an admissible circle for Theorem 10.4 (97). -/
theorem exists_separatedRadius {R : Rates} {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (t : ℝ) (factors : List ℝ)
    (hpos : ∀ a ∈ factors, 0 ≤ a)
    (hsep : ∀ a ∈ factors, 0 < a → sSup w.support < a⁻¹) :
    ∃ r, SeparatedRadius w t (factorPolynomial factors) r := by
  let : IsProbabilityMeasure w := hw.1
  have hn : w.support.Nonempty := w.nonempty_support (by
    intro he
    have h := congrArg (fun μ : Measure ℝ => μ Set.univ) he
    simp at h)
  have hmax := hc.isGreatest_sSup hn
  have hs : w.support ⊆ Set.Ici 0 := w.support_subset_of_isClosed isClosed_Ici hw.ae_nonneg
  exact exists_separatedRadius_of_support_le (hs hmax.1)
    (fun _ hx => ⟨hs hx, hmax.2 hx⟩) t factors hpos hsep

/-- For a compact spectral law, a factor at the upper spectral endpoint
prevents every support-enclosing circle from being root-free. -/
theorem exists_separatedRadius_iff {R : Rates} {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (t : ℝ) (factors : List ℝ)
    (hpos : ∀ a ∈ factors, 0 ≤ a) :
    (∃ r, SeparatedRadius w t (factorPolynomial factors) r) ↔
      ∀ a ∈ factors, 0 < a → sSup w.support < a⁻¹ := by
  refine ⟨?_, exists_separatedRadius hw hc t factors hpos⟩
  rintro ⟨r, hr⟩ a ha hap
  let : IsProbabilityMeasure w := hw.1
  have hn : w.support.Nonempty := w.nonempty_support (by
    intro he
    have h := congrArg (fun μ : Measure ℝ => μ Set.univ) he
    simp at h)
  have hmax := hc.isGreatest_sSup hn
  obtain ⟨hgood, hroot⟩ := (separatedRadius_iff t factors hpos r).mp hr
  exact ((le_abs_self _).trans_lt (hgood.2 _ hmax.1)).trans (hroot a ha hap)

open JacobiSpectral

private theorem factor_mulVec_castSucc (R : Rates) (B : ℕ)
    (v : Fin (B+1) → ℝ) (i : Fin B) :
    (factor R B *ᵥ v) i.castSucc =
      Real.sqrt (R.birth i.val) * v i.castSucc - Real.sqrt (R.death i.succ.val) * v i.succ := by
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have h := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at h
    omega
  change (∑ k, factor R B i.castSucc k * v k) = _
  have hs : (∑ k, factor R B i.castSucc k * v k) =
      ∑ k ∈ ({i.castSucc, i.succ} : Finset (Fin (B+1))), factor R B i.castSucc k * v k := by
    symm
    apply Finset.sum_subset (by simp)
    intro k _ hk
    have hleft : i.castSucc ≠ k := fun he => hk (by simp [← he])
    have hstep : i.val + 1 ≠ k.val := by
      intro he
      have hk' : i.succ = k := Fin.ext he
      exact hk (by simp [← hk'])
    simp [factor, hleft, hstep]
  rw [hs, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  simp only [factor, ite_true, ite_eq_right hne, Fin.val_castSucc, Fin.val_succ, neg_mul]
  rw [← sub_eq_add_neg]

private theorem factor_mulVec_last (R : Rates) (B : ℕ)
    (v : Fin (B+1) → ℝ) :
    (factor R B *ᵥ v) (Fin.last B) = Real.sqrt (R.birth B) * v (Fin.last B) := by
  change (∑ k, factor R B (Fin.last B) k * v k) = _
  rw [Finset.sum_eq_single (Fin.last B)]
  · simp [factor]
  · intro k _ hk
    have hstep : B + 1 ≠ k.val := ne_of_gt k.isLt
    simp [factor, hk.symm, hstep]
  · simp

/-- The Gram factor has squared norm at most twice the original total-rate
bound. The death summands reindex to the full range since death at zero
vanishes, and the last birth term is retained. -/
private theorem sum_factor_sq_le {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {K : ℝ}
    (hrate : ∀ i : ℕ, R.birth i + R.death i ≤ K)
    (B : ℕ) (v : Fin (B+1) → ℝ) :
    (∑ i, ((factor R B *ᵥ v) i)^2) ≤ 2*K * ∑ i, (v i)^2 := by
  let A (i : Fin (B+1)) := 2 * (R.birth i.val * (v i)^2)
  let D (i : Fin (B+1)) := 2 * (R.death i.val * (v i)^2)
  have hA (i : Fin B) : ((factor R B *ᵥ v) i.castSucc)^2 ≤ A i.castSucc + D i.succ := by
    rw [factor_mulVec_castSucc]
    calc
      _ ≤ 2 * (Real.sqrt (R.birth i.val) * v i.castSucc)^2 +
          2 * (Real.sqrt (R.death i.succ.val) * v i.succ)^2 := by
        nlinarith [sq_nonneg (Real.sqrt (R.birth i.val) * v i.castSucc +
          Real.sqrt (R.death i.succ.val) * v i.succ)]
      _ = _ := by
        dsimp only [A,D]
        have hdeath : 0 ≤ R.death i.succ.val := by
          simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using
            (hR.death_nat_succ_pos i.val).le
        rw [mul_pow, mul_pow, Real.sq_sqrt (hR.birth_nat_pos i.val).le,
          Real.sq_sqrt hdeath]
        rw [Fin.val_castSucc]
  have hlast : ((factor R B *ᵥ v) (Fin.last B))^2 ≤ A (Fin.last B) := by
    rw [factor_mulVec_last, mul_pow, Real.sq_sqrt (hR.birth_nat_pos B).le]
    dsimp only [A, Fin.val_last]
    linarith only [mul_nonneg (hR.birth_nat_pos B).le (sq_nonneg (v (Fin.last B)))]
  have hD0 : D 0 = 0 := by simp [D, hR.2.2 hL]
  calc
    _ ≤ (∑ i : Fin B, (A i.castSucc + D i.succ)) + A (Fin.last B) := by
      rw [Fin.sum_univ_castSucc]
      exact add_le_add (Finset.sum_le_sum fun i _ => hA i) hlast
    _ = (∑ i, A i) + ∑ i, D i := by
      rw [Fin.sum_univ_castSucc A, Fin.sum_univ_succ D, hD0, zero_add, Finset.sum_add_distrib]
      ac_rfl
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      dsimp only [A,D]
      nlinarith only [mul_le_mul_of_nonneg_right (hrate i.val) (sq_nonneg (v i))]

/-- The exact upper spectral bound for every killed finite Jacobi
truncation. Applying it to the weighted Gram matrix avoids imposing
row dominance on the symmetrized off-diagonal entries. -/
private theorem eigenvalue_le_twice_rate {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {K : ℝ}
    (hrate : ∀ i : ℕ, R.birth i + R.death i ≤ K)
    (B : ℕ) (k : Fin (B+1)) :
    eigenvalue R B k ≤ 2*K := by
  let v : Fin (B+1) → ℝ := eigenbasis R B k
  have hv : v ≠ 0 := by
    intro he
    have hb : eigenbasis R B k = 0 := WithLp.ofLp_injective 2 he
    exact ((eigenbasis R B).toBasis.ne_zero k) hb
  have hpos : 0 < ∑ i, (v i)^2 := by
    have hh : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    have hdot : v ⬝ᵥ v ≠ 0 := fun he => hv (dotProduct_self_eq_zero.mp he)
    have hne : (∑ i, (v i)^2) ≠ 0 := by
      simpa only [dotProduct, ← pow_two] using hdot
    exact lt_of_le_of_ne hh hne.symm
  have he : jacobi R B *ᵥ v = eigenvalue R B k • v :=
    (jacobi_isHermitian R B).mulVec_eigenvectorBasis k
  have henergy : eigenvalue R B k * (∑ i, (v i)^2) = ∑ i, ((factor R B *ᵥ v) i)^2 := by
    calc
      _ = v ⬝ᵥ (jacobi R B *ᵥ v) := by
        rw [he, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by
        rw [jacobi, ← mulVec_mulVec, conjTranspose_eq_transpose_of_trivial,
          dotProduct_transpose_mulVec]
        simp only [dotProduct, pow_two]
  apply le_of_mul_le_mul_right _ hpos
  rw [henergy]
  exact sum_factor_sq_le hR hL hrate B v

/-- A rate bound $K$ bounds the compact spectral support by $2K$. This
uses checked Jacobi limits and their uniqueness for an actual spectral
measure. -/
theorem support_subset_twice_rate {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {K : ℝ} (hK : 0 ≤ K) (hrate : ∀ i : ℕ, R.birth i + R.death i ≤ K) :
    w.support ⊆ Set.Icc 0 (2*K) := by
  let μ (B : ℕ) : ProbabilityMeasure ℝ := ⟨JacobiSpectral.measure R B, inferInstance⟩
  have hμ (B : ℕ) : (μ B : Measure ℝ) (Set.Icc 0 (2*K))ᶜ = 0 := by
    have hae : ∀ᵐ x ∂(μ B : Measure ℝ), x ∈ Set.Icc 0 (2*K) := by
      filter_upwards [(JacobiSpectral.measure R B).support_mem_ae] with x hx
      obtain ⟨k,rfl⟩ := support_subset_range_eigenvalue R B hx
      exact ⟨eigenvalue_nonneg R B k, eigenvalue_le_twice_rate hR hL hrate B k⟩
    exact hae
  obtain ⟨w',hw',hc,hs⟩ := CompactSpectralLimit.exists_spectralMeasure_of_approximations R
    (2*K) (by positivity) μ hμ (by
      intro i j
      filter_upwards [Filter.eventually_ge_atTop (max i j)] with B hB
      exact integral_Q_product hR hL B i j
        ((le_max_left _ _).trans hB) ((le_max_right _ _).trans hB))
  rw [← spectralMeasure_eq_of_isCompact_support_left hR hw' hw hc]
  exact hs

open SpectralLinearFactor (exitSupremum)

private theorem original_exitSupremum_spec {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) :
    0 < exitSupremum R false ∧ ∀ i : ℕ, R.birth i + R.death i ≤ exitSupremum R false := by
  obtain ⟨K, _, hrate, _⟩ := exists_common_rate_bound_of_isCompact_support hR hL hw hc
  have hbounded : BddAbove (Set.range fun i : ℕ => R.birth i + R.death i) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hrate i
  have hle (i : ℕ) : R.birth i + R.death i ≤ exitSupremum R false :=
    le_csSup hbounded ⟨i, rfl⟩
  exact ⟨(add_pos_of_pos_of_nonneg (hR.birth_nat_pos 0)
    (SpectralLinearFactor.active_death_nonneg hR hL false 0)).trans_le (hle 0), hle⟩

/-- The upper endpoint of the actual original spectral support is at most
twice the paper's original exit-rate supremum. -/
theorem support_subset_twice_exitSupremum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : w.support ⊆ Set.Icc 0 (2*exitSupremum R false) := by
  obtain ⟨hC, hrate⟩ := original_exitSupremum_spec hR hL hw hc
  exact support_subset_twice_rate hR hL hw hC.le hrate

/-- Strict original-rate bounds already suffice for contour separation.
Coherence of the same factors still uses the bounds on both parities. -/
theorem exists_separatedRadius_of_strict_rate_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (t : ℝ) (factors : List ℝ)
    (hpos : ∀ a ∈ factors, 0 ≤ a)
    (hstrict : ∀ a ∈ factors, 0 < a → a < 1/(2*exitSupremum R false)) :
    ∃ r, SeparatedRadius w t (factorPolynomial factors) r := by
  obtain ⟨hC, hrate⟩ := original_exitSupremum_spec hR hL hw hc
  have hK : (0 : ℝ) < 2*exitSupremum R false := by positivity
  refine exists_separatedRadius_of_support_le hK.le
    (support_subset_twice_rate hR hL hw hC.le hrate) t factors hpos ?_
  intro a ha hap
  have hm := (lt_div_iff₀ hK).mp (hstrict a ha hap)
  rw [← one_div]
  exact (lt_div_iff₀ hap).mpr (by simpa only [mul_comm] using hm)

/-- The strict bounds in both parities give a separated contour for the
same parameters that define the coherent probability laws. -/
theorem parameters_exists_separatedRadius_of_strict_rate_bound {R : Rates}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine) {w : Measure ℝ}
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (P : CoherentFactorLaw.Parameters R)
    (hstrict : ∀ a ∈ P.factors, 0 < a → ∀ dual : Bool, a < 1/(2*exitSupremum R dual)) :
    ∃ r, SeparatedRadius w P.time (factorPolynomial P.factors) r :=
  exists_separatedRadius_of_strict_rate_bound hR hL hw hc P.time P.factors P.factor_nonneg
    (fun a ha hap => hstrict a ha hap false)

end KM.CoherentFactorSeparation
