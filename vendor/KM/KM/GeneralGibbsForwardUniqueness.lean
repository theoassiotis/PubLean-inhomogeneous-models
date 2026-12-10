module

public import KM.GeneralGibbsForwardEquation
public import Mathlib.Analysis.Calculus.MeanValue

/-! Finite-box comparison for the forward equation and uniqueness among
probability trajectories for the conservative minimal array kernel. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator

namespace KM.GeneralGibbs

private def entryLinear {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  let u : Matrix ι ι ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ⟨u, u.continuous_of_finiteDimensional⟩

private theorem reverseExp_entry_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (t s : ℝ) (i b : ι) :
    HasDerivAt (fun r : ℝ => (NormedSpace.exp ((t-r) • Q)) i b)
      (-((Q * NormedSpace.exp ((t-s) • Q)) i b)) s := by
  have hs : HasDerivAt (fun r : ℝ => t-r) (-1) s := by
    simpa only [zero_sub, id_eq] using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
  have hentry : HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • Q)) i b)
      ((Q * NormedSpace.exp ((t-s) • Q)) i b) (t-s) := by
    exact (entryLinear i b).hasFDerivAt.comp_hasDerivAt (t-s)
      (hasDerivAt_exp_smul_const' Q (t-s))
  simpa only [Function.comp_def, mul_neg, mul_one] using hentry.comp s hs

/-- The killed evolution comparison only needs a lower right-slope bound
for each coordinate of the forward supersolution. -/
theorem matrixExp_le_of_forward_slope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hQ : ∀ r : ℝ, 0 ≤ r → ∀ i j, 0 ≤ (NormedSpace.exp (r • Q)) i j)
    (u v : ℝ → ι → ℝ)
    (hcont : ∀ i, ContinuousOn (fun s => u s i) (Icc 0 t))
    (hslope : ∀ s ∈ Ico 0 t, ∀ i ε, 0 < ε →
      ∀ᶠ r in 𝓝[>] s, v s i - ε < slope (fun h => u h i) s r)
    (hsuper : ∀ s ∈ Ico 0 t, ∀ j, (∑ i, u s i * Q i j) ≤ v s j)
    (b : ι) : (∑ i, u 0 i * (NormedSpace.exp (t • Q)) i b) ≤ u t b := by
  let E (s : ℝ) : Matrix ι ι ℝ := NormedSpace.exp ((t - s) • Q)
  let f (s : ℝ) : ℝ := ∑ i, u s i * E s i b
  have hE (s : ℝ) (i : ι) : HasDerivAt (fun r => E r i b) (-((Q * E s) i b)) s :=
    reverseExp_entry_hasDerivAt Q t s i b
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    apply continuousOn_finsetSum
    intro i _
    exact (hcont i).mul
      ((continuous_iff_continuousAt.mpr fun s => (hE s i).continuousAt).continuousOn)
  have hf_slope (s : ℝ) (hs : s ∈ Ico 0 t) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in 𝓝[>] s, -ε < slope f s r := by
    have hEs (i : ι) : 0 ≤ E s i b := hQ (t-s) (sub_nonneg.mpr hs.2.le) i b
    let weight : ℝ := ∑ i, E s i b
    let δ : ℝ := (ε/2) / (1 + weight)
    have hweight : 0 ≤ weight := Finset.sum_nonneg fun i _ => hEs i
    have hden : 0 < 1 + weight := by linarith
    have hδ : 0 < δ := div_pos (half_pos hε) hden
    have hδmul : δ * (1 + weight) = ε/2 := div_mul_cancel₀ _ hden.ne'
    have hδweight : δ * weight < ε/2 := by nlinarith only [hδmul, hδ]
    have hmem : Icc (0 : ℝ) t ∈ 𝓝[>] s := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r hr hrt
      exact ⟨hs.1.trans (show s < r from hr).le, hrt.le⟩
    have hle : 𝓝[>] s ≤ 𝓝[Icc (0 : ℝ) t] s :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hmem)
    let lateSlope (r : ℝ) : ℝ := ∑ i, u r i * slope (fun h => E h i b) s r
    let lateLimit : ℝ := ∑ i, u s i * (-((Q * E s) i b))
    have hLate : Tendsto lateSlope (𝓝[>] s) (𝓝 lateLimit) := by
      apply tendsto_finsetSum
      intro i _
      have hu : Tendsto (fun r => u r i) (𝓝[>] s) (𝓝 (u s i)) :=
        ((hcont i) s ⟨hs.1, hs.2.le⟩).mono_left hle
      exact hu.mul ((hE s i).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    have hLateBound : ∀ᶠ r in 𝓝[>] s, lateLimit - ε/2 < lateSlope r :=
      hLate.eventually (Ioi_mem_nhds (by linarith only [hε]))
    have hEarlyBound : ∀ᶠ r in 𝓝[>] s, ∀ i, v s i - δ < slope (fun h => u h i) s r :=
      eventually_all.2 (fun i => hslope s hs i δ hδ)
    have hmain : 0 ≤ (∑ i, v s i * E s i b) + lateLimit := by
      have heq :
          (∑ i, v s i * E s i b) + lateLimit =
            ∑ i, (v s i - ∑ j, u s j * Q j i) * E s i b := by
        simp only [lateLimit, Matrix.mul_apply, sub_mul, mul_neg, ← sub_eq_add_neg,
          Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [heq]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hsuper s hs i)) (hEs i)
    filter_upwards [hEarlyBound,hLateBound,self_mem_nhdsWithin] with r hr hlate hrs
    have hproduct :
        slope f s r = (∑ i, slope (fun h => u h i) s r * E s i b) + lateSlope r := by
      simp only [slope_def_field, f, lateSlope, ← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hne : r - s ≠ 0 := sub_ne_zero.mpr (show s < r from hrs).ne'
      field_simp
      ring
    have hEarly :
        (∑ i, v s i * E s i b) - δ*weight ≤
          ∑ i, slope (fun h => u h i) s r * E s i b := by
      simp only [weight, Finset.mul_sum, ← Finset.sum_sub_distrib, ← sub_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i).le (hEs i)
    rw [hproduct]
    linarith only [hmain, hEarly, hlate, hδweight]
  have hf_le : f 0 ≤ f t := by
    have hn : ContinuousOn (fun s => -f s) (Icc 0 t) := hf_cont.neg
    apply neg_le_neg_iff.mp
      (image_le_of_liminf_slope_right_le_deriv_boundary hn
        (B := fun _ => -f 0) (B' := fun _ => 0) le_rfl continuousOn_const
        (fun s _ => (hasDerivAt_const s (-f 0)).hasDerivWithinAt) ?_ ⟨ht, le_rfl⟩)
    intro s hs r hr
    refine ((hf_slope s hs r hr).mono fun w hw => ?_).frequently
    simpa only [slope_neg, neg_neg] using (neg_lt_neg hw)
  simpa [f, E, Matrix.one_apply, mul_ite] using hf_le

private theorem eventually_right_slope_gt_of_hasDerivWithinAt {f : ℝ → ℝ} {v s : ℝ}
    (hd : HasDerivWithinAt f v (Ici s) s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] s, v - ε < slope f s r := by
  have hset : Ici s \ {s} = Ioi s := by
    ext r
    simp [lt_iff_le_and_ne]
  rw [← hset]
  exact (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually
    (Ioi_mem_nhds (sub_lt_self v hε))

/-- The finite killed evolution lies below a forward supersolution.
Right derivatives suffice, including at the initial time. -/
theorem matrixExp_le_of_forward_supersolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hQ : ∀ r : ℝ, 0 ≤ r → ∀ i j, 0 ≤ (NormedSpace.exp (r • Q)) i j)
    (u v : ℝ → ι → ℝ)
    (hcont : ∀ i, ContinuousOn (fun s => u s i) (Icc 0 t))
    (hderiv : ∀ s ∈ Ico 0 t, ∀ i, HasDerivWithinAt (fun r => u r i) (v s i) (Ici s) s)
    (hsuper : ∀ s ∈ Ico 0 t, ∀ j, (∑ i, u s i * Q i j) ≤ v s j)
    (b : ι) : (∑ i, u 0 i * (NormedSpace.exp (t • Q)) i b) ≤ u t b :=
  matrixExp_le_of_forward_slope Q t ht hQ u v hcont
    (fun s hs i ε hε => eventually_right_slope_gt_of_hasDerivWithinAt (hderiv s hs i) ε hε)
    hsuper b

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- Every change of the array has a nonnegative rate. -/
theorem clockGenerator_offDiag_nonneg (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) {a b : LegalState L A d} (hab : a ≠ b) :
    0 ≤ clockGenerator L A R a.val b.val := by
  classical
  have hentry : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  unfold clockGenerator
  apply Finset.sum_nonneg
  intro c _
  have hr : 0 ≤ clockRate A R a.val c := by
    unfold clockRate
    split
    next hi =>
      have hx := a.prop.2.1 c.1 c.2.1.val hi
      have h : InLattice L (a.val c.1 c.2.1) := by
        simpa [atCoord, c.1.isLt, c.2.1.isLt] using hx
      cases hd : c.2.2
      · exact (hR c.1 _ h).1
      · exact (hR c.1 _ h).2
    next => exact le_rfl
  simp only [DetStructures.delta, ite_eq_right hentry, sub_zero]
  exact mul_nonneg hr (by split <;> norm_num)

private theorem finiteKilledMass_real_eq_exp (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (B : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (a b : BoxState L A d B) :
    (finiteKilledMass R B s a.val b.val).toReal =
      (NormedSpace.exp (s • finiteBoxGenerator L A R B)) a b := by
  let E : BoundedArrayRates L A d := boxEnvironment R hR B
  have hrate (l : Fin d) (x : ℤ) (hx : x ∈ Icc (-(B : ℤ)) (B : ℤ)) :
      (E.rates l).birth x = (R l).birth x ∧ (E.rates l).death x = (R l).death x := by
    simp only [E, boxEnvironment, BoundedArrayRates.ofSiteBound, truncateRates, ite_eq_left hx, and_self]
  rw [finiteKilledMass_eq_jointEvent_of_local_rates R E B hrate s hs a b,
    finiteBoxExp_eq_jointEvent_real_of_local_rates R E B hrate s hs a b,
    MeasureTheory.measureReal_def]

private theorem clockGenerator_box_incoming_le (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (B : ℕ) (ν : LegalState L A d → ℝ)
    (hν : ∀ a, 0 ≤ ν a) (b : BoxState L A d B) :
    (∑ z : BoxState L A d B, ν z.val * finiteBoxGenerator L A R B z b) ≤
      ∑ z : Incoming R b.val, ν z.val * clockGenerator L A R z.val.val b.val.val := by
  classical
  let f (z : LegalState L A d) := ν z * clockGenerator L A R z.val b.val.val
  have hsupport : Function.support (({z | boxSafe B z} : Set (LegalState L A d)).indicator f) ⊆
      {z | clockGenerator L A R z.val b.val.val ≠ 0} := by
    intro z hz
    by_contra hh
    apply hz
    by_cases h : boxSafe B z <;> simp [f, h, not_ne_iff.mp hh]
  calc
    _ = ∑' z : BoxState L A d B, f z.val := by
      rw [tsum_fintype]
      rfl
    _ = ∑' z, (({z | boxSafe B z} : Set (LegalState L A d)).indicator f) z :=
      tsum_subtype {z | boxSafe B z} f
    _ = ∑ z : Incoming R b.val, (({z | boxSafe B z} : Set (LegalState L A d)).indicator f) z.val := by
      rw [← tsum_subtype_eq_of_support_subset hsupport]
      change (∑' z : Incoming R b.val, (({z | boxSafe B z} : Set (LegalState L A d)).indicator f) z.val) = _
      exact tsum_fintype _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      by_cases h : boxSafe B z.val
      · simp [f, h]
      · have hzb : z.val ≠ b.val := fun hz => h (hz.symm ▸ b.property)
        rw [Set.indicator_of_notMem (show z.val ∉ {w | boxSafe B w} from h)]
        exact mul_nonneg (hν z.val) (clockGenerator_offDiag_nonneg R hR hzb)

private theorem minimalKernel_mixture_le_of_box_le (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l))
    (ν v : LegalState L A d → ℝ) (hν : ∀ a, 0 ≤ ν a)
    (t : ℝ) (ht : 0 ≤ t)
    (hbox : ∀ B, ∀ b : BoxState L A d B,
      (∑ z : BoxState L A d B, ν z.val * (finiteKilledMass R B t z.val b.val).toReal) ≤ v b.val)
    (b : LegalState L A d) :
    (∑' a, ν a * minimalKernel R t a b) ≤ v b := by
  classical
  have hlim (a : LegalState L A d) :
      Tendsto (fun B : ℕ => (finiteKilledMass R B t a b).toReal) atTop
        (𝓝 (minimalKernel R t a b)) := by
    have hfin : minimalMass R t a b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum b).trans (minimalMass_row_le_one R hR t ht a))
    exact (ENNReal.tendsto_toReal hfin).comp
      (tendsto_atTop_iSup (fun _ _ h => finiteKilledMass_mono R hR h t ht a b))
  apply Real.tsum_le_of_sum_le (fun a => mul_nonneg (hν a) ENNReal.toReal_nonneg)
  intro S
  have hlimS : Tendsto (fun B : ℕ => ∑ a ∈ S, ν a * (finiteKilledMass R B t a b).toReal)
      atTop (𝓝 (∑ a ∈ S, ν a * minimalKernel R t a b)) :=
    tendsto_finsetSum S fun a _ => tendsto_const_nhds.mul (hlim a)
  apply le_of_tendsto hlimS
  obtain ⟨B₀,hB₀⟩ := exists_box_bound (fun a : Option S => a.elim b Subtype.val)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  have hb : boxSafe B b := boxSafe_mono hB (hB₀ none)
  let e (a : S) : BoxState L A d B := ⟨a.val, boxSafe_mono hB (hB₀ (some a))⟩
  have he : Function.Injective e := fun a c h =>
    Subtype.ext (congrArg (fun z : BoxState L A d B => z.val) h)
  apply le_trans _ (hbox B ⟨b,hb⟩)
  rw [← Finset.sum_attach S]
  exact Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun z _ _ => mul_nonneg (hν z.val) ENNReal.toReal_nonneg)

private theorem minimalKernel_mixture_eq_of_le (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (ν v : LegalState L A d → ℝ) (hν : DetStructures.CountingProbability ν)
    (hv : DetStructures.CountingProbability v) (t : ℝ) (ht : 0 ≤ t)
    (hdom : ∀ b, (∑' a, ν a * minimalKernel R t a b) ≤ v b)
    (b : LegalState L A d) : v b = ∑' a, ν a * minimalKernel R t a b := by
  let w (z : LegalState L A d) := ∑' a, ν a * minimalKernel R t a z
  have hs := minimalKernel_stochasticSemigroup (A := A) R hR P
  have hw : DetStructures.CountingProbability w :=
    DetStructures.countingProbability_mixture (K := minimalKernel R t) hν
      (fun a => ⟨hs.1 t ht a, hs.2.1 t ht a⟩)
  change v b = w b
  apply le_antisymm _ (hdom b)
  by_contra! hlt
  have hmass := Summable.tsum_lt_tsum (f := w) (g := v) hdom hlt hw.2.1 hv.2.1
  rw [hw.2.2, hv.2.2] at hmass
  exact (lt_irrefl 1) hmass

/-- Lower right-slope bounds already force domination of every killed
box. The signed terms from outside the box can only increase that bound. -/
theorem finiteKilledMass_mixture_le_of_forward_slope (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l))
    (u : ℝ → LegalState L A d → ℝ)
    (hu : ∀ s, 0 ≤ s → ∀ z, 0 ≤ u s z)
    (hcont : ∀ z, ContinuousOn (fun s => u s z) (Ici 0))
    (hforward : ∀ s, 0 ≤ s → ∀ b ε, 0 < ε →
      ∀ᶠ r in 𝓝[>] s,
        (∑ z : Incoming R b, u s z.val * clockGenerator L A R z.val.val b.val) - ε <
          slope (fun h => u h b) s r)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (b : BoxState L A d B) :
    (∑ z : BoxState L A d B, u 0 z.val * (finiteKilledMass R B t z.val b.val).toReal) ≤
      u t b.val := by
  have hpos (s : ℝ) (hs : 0 ≤ s) (a c : BoxState L A d B) :
      0 ≤ (NormedSpace.exp (s • finiteBoxGenerator L A R B)) a c := by
    rw [← finiteKilledMass_real_eq_exp R hR B s hs a c]
    exact ENNReal.toReal_nonneg
  simp_rw [finiteKilledMass_real_eq_exp R hR B t ht]
  exact matrixExp_le_of_forward_slope (finiteBoxGenerator L A R B) t ht hpos
    (fun s z => u s z.val)
    (fun s b => ∑ z : Incoming R b.val, u s z.val * clockGenerator L A R z.val.val b.val.val)
    (fun z => (hcont z.val).mono Icc_subset_Ici_self)
    (fun s hs z ε hε => hforward s hs.1 z.val ε hε)
    (fun s hs z => clockGenerator_box_incoming_le R hR B (u s) (hu s hs.1) z) b

/-- A nonnegative forward trajectory dominates each spatially killed
evolution from the portion of its starting mass inside the box. -/
theorem finiteKilledMass_mixture_le_of_forward_deriv (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l))
    (u : ℝ → LegalState L A d → ℝ)
    (hu : ∀ s, 0 ≤ s → ∀ z, 0 ≤ u s z)
    (hcont : ∀ z, ContinuousOn (fun s => u s z) (Ici 0))
    (hderiv : ∀ s, 0 ≤ s → ∀ b, HasDerivWithinAt (fun r => u r b)
      (∑ z : Incoming R b, u s z.val * clockGenerator L A R z.val.val b.val) (Ici s) s)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (b : BoxState L A d B) :
    (∑ z : BoxState L A d B, u 0 z.val * (finiteKilledMass R B t z.val b.val).toReal) ≤
      u t b.val :=
  finiteKilledMass_mixture_le_of_forward_slope R hR u hu hcont
    (fun s hs b ε hε => eventually_right_slope_gt_of_hasDerivWithinAt (hderiv s hs b) ε hε)
    t ht B b

/-- A continuous probability trajectory with the forward lower right-slope
bound is the conservative minimal array evolution from its starting law. -/
theorem minimalKernel_mixture_eq_of_forward_slope (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (u : ℝ → LegalState L A d → ℝ)
    (hu : ∀ s, 0 ≤ s → DetStructures.CountingProbability (u s))
    (hcont : ∀ b, ContinuousOn (fun s => u s b) (Ici 0))
    (hforward : ∀ s, 0 ≤ s → ∀ b ε, 0 < ε →
      ∀ᶠ r in 𝓝[>] s,
        (∑ z : Incoming R b, u s z.val * clockGenerator L A R z.val.val b.val) - ε <
          slope (fun h => u h b) s r)
    (t : ℝ) (ht : 0 ≤ t) (b : LegalState L A d) :
    u t b = ∑' a, u 0 a * minimalKernel R t a b := by
  apply minimalKernel_mixture_eq_of_le R hR P (u 0) (u t) (hu 0 le_rfl) (hu t ht) t ht _ b
  apply minimalKernel_mixture_le_of_box_le R hR (u 0) (u t) (hu 0 le_rfl).1 t ht
  exact finiteKilledMass_mixture_le_of_forward_slope R hR u (fun s hs => (hu s hs).1) hcont hforward t ht

/-- The conservative array evolution is the unique probability trajectory
with the literal incoming forward derivative and a given initial density. -/
theorem minimalKernel_mixture_eq_of_forward_deriv (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (u : ℝ → LegalState L A d → ℝ)
    (hu : ∀ s, 0 ≤ s → DetStructures.CountingProbability (u s))
    (hcont : ∀ b, ContinuousOn (fun s => u s b) (Ici 0))
    (hderiv : ∀ s, 0 ≤ s → ∀ b, HasDerivWithinAt (fun r => u r b)
      (∑ z : Incoming R b, u s z.val * clockGenerator L A R z.val.val b.val) (Ici s) s)
    (t : ℝ) (ht : 0 ≤ t) (b : LegalState L A d) :
    u t b = ∑' a, u 0 a * minimalKernel R t a b :=
  minimalKernel_mixture_eq_of_forward_slope R hR P u hu hcont
    (fun s hs b ε hε => eventually_right_slope_gt_of_hasDerivWithinAt (hderiv s hs b) ε hε)
    t ht b

/-- A locally integrable probability solution of the integrated forward
equation is the conservative minimal evolution from its starting law. -/
theorem minimalKernel_mixture_eq_of_forward_integral (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l))
    (u : ℝ → LegalState L A d → ℝ)
    (hu : ∀ s, 0 ≤ s → DetStructures.CountingProbability (u s))
    (hInt : ∀ s, 0 ≤ s → ∀ b, IntervalIntegrable
      (fun r => ∑ z : Incoming R b, u r z.val * clockGenerator L A R z.val.val b.val) volume 0 s)
    (hforward : ∀ s, 0 ≤ s → ∀ b, u s b = u 0 b +
      ∫ r in (0 : ℝ)..s, ∑ z : Incoming R b, u r z.val * clockGenerator L A R z.val.val b.val)
    (t : ℝ) (ht : 0 ≤ t) (b : LegalState L A d) :
    u t b = ∑' a, u 0 a * minimalKernel R t a b := by
  let incomingRate (b : LegalState L A d) (r : ℝ) :=
    ∑ z : Incoming R b, u r z.val * clockGenerator L A R z.val.val b.val
  have hcont (a : LegalState L A d) : ContinuousOn (fun s => u s a) (Ici 0) := by
    intro s hs
    have hs₀ : 0 ≤ s := hs
    have hs₁ : s < s+1 := by linarith
    have hT : 0 ≤ s+1 := hs₀.trans hs₁.le
    have hInt' : IntegrableOn (incomingRate a) (uIcc (0 : ℝ) (s+1)) volume :=
      (intervalIntegrable_iff' (by finiteness)).mp (hInt (s+1) hT a)
    have hlocal : ContinuousOn (fun r => u r a) (Icc 0 (s+1)) := by
      rw [← uIcc_of_le hT]
      apply (continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hInt')).congr
      intro r hr
      exact hforward r (uIcc_of_le hT ▸ hr).1 a
    have hmem : Icc (0 : ℝ) (s+1) ∈ 𝓝[Ici 0] s := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs₁)] with r hr hr'
      exact ⟨hr, hr'.le⟩
    exact (hlocal s ⟨hs₀, hs₁.le⟩).mono_of_mem_nhdsWithin hmem
  apply minimalKernel_mixture_eq_of_forward_deriv R hR P u hu hcont _ t ht b
  intro s hs a
  let extendRate (r : ℝ) := incomingRate a (max 0 r)
  have hRate : ContinuousOn (incomingRate a) (Ici 0) := by
    apply continuousOn_finsetSum
    intro z _
    exact (hcont z.val).mul continuousOn_const
  have hExtend : Continuous extendRate :=
    hRate.comp_continuous (continuous_const.max continuous_id) (fun r => le_max_left _ r)
  have hEq (v : ℝ) (hv : 0 ≤ v) :
      u v a = u 0 a + ∫ r in (0 : ℝ)..v, extendRate r := by
    rw [hforward v hv a]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    simp only [extendRate, max_eq_right (uIcc_of_le hv ▸ hr).1]
    rfl
  have hd := (intervalIntegral.integral_hasDerivAt_right (hExtend.intervalIntegrable 0 s)
    hExtend.aestronglyMeasurable.stronglyMeasurableAtFilter hExtend.continuousAt).const_add (u 0 a)
  have hd' : HasDerivWithinAt (fun v => u 0 a + ∫ r in (0 : ℝ)..v, extendRate r)
      (incomingRate a s) (Ici s) s := by
    simpa only [extendRate, max_eq_right hs] using hd.hasDerivWithinAt (s := Ici s)
  exact hd'.congr (fun v hv => hEq v (hs.trans hv)) (hEq s hs)

end KM.GeneralGibbs
