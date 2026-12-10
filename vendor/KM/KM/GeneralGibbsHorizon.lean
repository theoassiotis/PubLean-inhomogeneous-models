module

public import KM.GeneralGibbsConservativity
public import KM.GeneralGibbsHorizonLocality

/-! The actual general §3 push–block law on a closed time horizon is the
increasing limit of the localized path laws killed on leaving the box.
Conservativity yields probability measures, consistent under restricting
the horizon, and the finite-dimensional distributions of the minimal kernel. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Set
open KM.NaturalAlternatingHorizon (clampPath clampPath_measurable eval_clampPath clamp_eq
  iSup_measure_apply_of_monotone)
open scoped BigOperators ENNReal NNReal Topology

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- The path law with all trajectories that exit the spatial box removed. -/
def horizonBoxLaw (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (B : ℕ) (T : ℝ≥0) (a : LegalState L A d) : Measure (PathSpace.Space (LegalState L A d)) :=
  boundedBoxLaw (boxEnvironment R hR B) B T a

instance horizonBoxLaw_finite (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (B : ℕ) (T : ℝ≥0) (a : LegalState L A d) : IsFiniteMeasure (horizonBoxLaw R hR B T a) :=
  boundedBoxLaw_finite _ _ _ _

theorem horizonBoxLaw_mono (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (T : ℝ≥0) (a : LegalState L A d) : Monotone (fun B => horizonBoxLaw R hR B T a) := by
  intro B C hBC
  simp only [horizonBoxLaw]
  rw [boundedBoxLaw_eq _ _ B (local_boxEnvironment R hR hBC)]
  exact boundedBoxLaw_le _ hBC T a

/-- The original array law stopped in time at the end of the horizon. -/
def horizonLaw (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (T : ℝ≥0) (a : LegalState L A d) : Measure (PathSpace.Space (LegalState L A d)) :=
  ⨆ B, horizonBoxLaw R hR B T a

theorem horizonLaw_apply (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (T : ℝ≥0) (a : LegalState L A d) {S : Set (PathSpace.Space (LegalState L A d))}
    (hS : MeasurableSet S) : horizonLaw R hR T a S = ⨆ B, horizonBoxLaw R hR B T a S :=
  iSup_measure_apply_of_monotone _ (horizonBoxLaw_mono R hR T a) hS

theorem horizonBoxLaw_tendsto (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (T : ℝ≥0) (a : LegalState L A d) {S : Set (PathSpace.Space (LegalState L A d))}
    (hS : MeasurableSet S) :
    Tendsto (fun B => horizonBoxLaw R hR B T a S) atTop (𝓝 (horizonLaw R hR T a S)) := by
  rw [horizonLaw_apply R hR T a hS]
  exact tendsto_atTop_iSup fun _ _ h => horizonBoxLaw_mono R hR T a h S

theorem horizonLaw_probability (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (a : LegalState L A d) :
    IsProbabilityMeasure (horizonLaw R hR T a) := by
  refine ⟨tendsto_nhds_unique (horizonBoxLaw_tendsto R hR T a MeasurableSet.univ) ?_⟩
  have h := finiteKilledMass_row_tendsto R hR (T : ℝ) T.2 a
  rw [minimalMass_row_eq_one R hR P (T : ℝ) T.2 a] at h
  obtain ⟨B₀,hB₀⟩ := exists_box_bound (fun _ : Unit => a)
  apply h.congr'
  filter_upwards [eventually_ge_atTop B₀] with B hB
  rw [horizonBoxLaw, boundedBoxLaw_univ]
  exact (sampleLaw_survival_box R hR le_rfl (T : ℝ) T.2 a (boxSafe_mono hB (hB₀ ()))).symm

private theorem horizonLaw_map_clampPath_le (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    {S T : ℝ≥0} (hST : S ≤ T) (a : LegalState L A d) :
    (horizonLaw R hR T a).map (clampPath S) ≤ horizonLaw R hR S a := by
  apply Measure.le_iff.mpr
  intro V hV
  rw [Measure.map_apply (clampPath_measurable S) hV,
    horizonLaw_apply R hR T a (hV.preimage (clampPath_measurable S)),
    horizonLaw_apply R hR S a hV]
  apply iSup_le
  intro B
  rw [← Measure.map_apply (clampPath_measurable S) hV]
  exact ((boundedBoxLaw_map_clampPath_le (boxEnvironment R hR B) B hST a) V).trans
    (le_iSup (fun C => horizonBoxLaw R hR C S a V) B)

theorem horizonLaw_restrict_consistent (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) {S T : ℝ≥0} (hST : S ≤ T) (a : LegalState L A d) :
    (horizonLaw R hR T a).map (clampPath S) = horizonLaw R hR S a := by
  have hS := horizonLaw_probability R hR P S a
  have hT := horizonLaw_probability R hR P T a
  apply Measure.eq_of_le_of_measure_univ_eq (horizonLaw_map_clampPath_le R hR hST a)
  rw [Measure.map_apply (clampPath_measurable S) MeasurableSet.univ,
    preimage_univ, hT.measure_univ, hS.measure_univ]

theorem horizonLaw_endpoint (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (T : ℝ≥0) (a b : LegalState L A d) :
    horizonLaw R hR T a {f | PathSpace.eval (T : ℝ) f = b} = minimalMass R T a b := by
  refine tendsto_nhds_unique (horizonBoxLaw_tendsto R hR T a
    (measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const)) ?_
  have ht := tendsto_atTop_iSup (fun _ _ h => finiteKilledMass_mono R hR h (T : ℝ) T.2 a b)
  obtain ⟨B₀,hB₀⟩ := exists_box_bound (fun _ : Unit => a)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop B₀] with B hB
  exact (boundedBoxLaw_boxEnvironment_endpoint R hR le_rfl T a b
    (boxSafe_mono hB (hB₀ ()))).symm

theorem horizonLaw_ae_initial (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (a : LegalState L A d) :
    ∀ᵐ f ∂horizonLaw R hR T a, PathSpace.eval 0 f = a := by
  letI := horizonLaw_probability R hR P T a
  let S : Set (PathSpace.Space (LegalState L A d)) := {f | PathSpace.eval 0 f = a}
  have hS : MeasurableSet S := measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const
  have h := congrArg (fun μ : Measure (PathSpace.Space (LegalState L A d)) => μ S)
    (horizonLaw_restrict_consistent R hR P (show (0 : ℝ≥0) ≤ T from zero_le) a)
  rw [Measure.map_apply (clampPath_measurable 0) hS] at h
  have hpre : clampPath 0 ⁻¹' S = S := by
    ext f
    simp [S, KM.NaturalAlternatingHorizon.clamp_zero]
  rw [hpre] at h
  have hend : horizonLaw R hR 0 a S = 1 := by
    simpa [S, minimalMass_zero] using horizonLaw_endpoint R hR 0 a a
  exact (mem_ae_iff_prob_eq_one hS).2 (h.trans hend)

private theorem minimalMass_ne_top (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (t : ℝ) (ht : 0 ≤ t) (a b : LegalState L A d) : minimalMass R t a b ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum b).trans (minimalMass_row_le_one R hR t ht a))

private theorem horizonLaw_fdd_terminal (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (a : LegalState L A d) {m : ℕ} (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (z : Fin (m+1) → LegalState L A d) :
    horizonLaw R hR (u (Fin.last m)) a {f | (fun j => PathSpace.eval (u j : ℝ) f) = z} =
      minimalMass R (u 0) a (z 0) *
        ∏ j : Fin m, minimalMass R ((u j.succ : ℝ) - u j.castSucc) (z j.castSucc) (z j.succ) := by
  have hf : MeasurableSet {f : PathSpace.Space (LegalState L A d) |
      (fun j => PathSpace.eval (u j : ℝ) f) = z} :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun _ => PathSpace.measurable_eval _) measurable_const
  refine tendsto_nhds_unique (horizonBoxLaw_tendsto R hR (u (Fin.last m)) a hf) ?_
  have hdt (j : Fin m) : 0 ≤ (u j.succ : ℝ) - u j.castSucc :=
    sub_nonneg.mpr (hu j.castSucc_le_succ)
  have ht (t : ℝ) (ht : 0 ≤ t) (x y : LegalState L A d) :
      Tendsto (fun B => finiteKilledMass R B t x y) atTop (𝓝 (minimalMass R t x y)) :=
    tendsto_atTop_iSup fun _ _ h => finiteKilledMass_mono R hR h t ht x y
  have hp := ENNReal.tendsto_finsetProd_of_ne_top (Finset.univ : Finset (Fin m))
    (fun j _ => ht _ (hdt j) (z j.castSucc) (z j.succ))
    (fun j _ => minimalMass_ne_top R hR _ (hdt j) (z j.castSucc) (z j.succ))
  have hprod := ENNReal.Tendsto.mul (ht _ (u 0).2 a (z 0))
    (Or.inr (ENNReal.prod_ne_top fun j _ =>
      minimalMass_ne_top R hR _ (hdt j) (z j.castSucc) (z j.succ))) hp
    (Or.inr (minimalMass_ne_top R hR _ (u 0).2 a (z 0)))
  obtain ⟨B₁,hB₁⟩ := exists_box_bound (fun _ : Unit => a)
  obtain ⟨B₂,hB₂⟩ := exists_box_bound z
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop B₁, eventually_ge_atTop B₂] with B ha hz
  exact (boundedBoxLaw_boxEnvironment_fdd R hR le_rfl
    ⟨a, boxSafe_mono ha (hB₁ ())⟩ u hu (fun j => ⟨z j,boxSafe_mono hz (hB₂ j)⟩)).symm

/-- Ordered evaluations on any closed horizon have the semigroup product
of the literal minimal push–block masses. Repeated times are allowed. -/
theorem horizonLaw_fdd (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (T : ℝ≥0) (a : LegalState L A d)
    {m : ℕ} (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (hT : u (Fin.last m) ≤ T)
    (z : Fin (m+1) → LegalState L A d) :
    horizonLaw R hR T a {f | (fun j => PathSpace.eval (u j : ℝ) f) = z} =
      minimalMass R (u 0) a (z 0) *
        ∏ j : Fin m, minimalMass R ((u j.succ : ℝ) - u j.castSucc) (z j.castSucc) (z j.succ) := by
  let V : Set (PathSpace.Space (LegalState L A d)) :=
    {f | (fun j => PathSpace.eval (u j : ℝ) f) = z}
  have hV : MeasurableSet V :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun _ => PathSpace.measurable_eval _) measurable_const
  have h := congrArg (fun μ : Measure (PathSpace.Space (LegalState L A d)) => μ V)
    (horizonLaw_restrict_consistent R hR P hT a)
  rw [Measure.map_apply (clampPath_measurable (u (Fin.last m))) hV] at h
  have he : clampPath (u (Fin.last m)) ⁻¹' V = V := by
    ext f
    change ((fun j => PathSpace.eval (u j : ℝ) (clampPath (u (Fin.last m)) f)) = z) ↔
      ((fun j => PathSpace.eval (u j : ℝ) f) = z)
    have hclamp (j : Fin (m+1)) :
        KM.NaturalAlternatingHorizon.clamp (u (Fin.last m)) (u j) = (u j : ℝ) :=
      clamp_eq _ (u j).2 (hu (Fin.le_last j))
    simp only [eval_clampPath, hclamp]
  rw [he] at h
  exact h.trans (horizonLaw_fdd_terminal R hR a u hu z)

end KM.GeneralGibbs
