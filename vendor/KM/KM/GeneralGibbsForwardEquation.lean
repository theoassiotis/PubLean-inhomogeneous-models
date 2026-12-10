module

public import KM.GeneralGibbsRightGenerator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The integrated forward equation for the literal minimal clock kernel.
All incoming terms at a fixed target belong to a finite set, so the killed
matrix identities pass to the unbounded limit by dominated convergence. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Interval Topology Matrix.Norms.Operator

namespace KM.GeneralGibbs

private def matrixEntry {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  let u : Matrix ι ι ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ⟨u, u.continuous_of_finiteDimensional⟩

private theorem matrixExp_forward_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (i j : ι) (t : ℝ) :
    (NormedSpace.exp (t • Q)) i j =
      (1 : Matrix ι ι ℝ) i j + ∫ s in (0 : ℝ)..t, (NormedSpace.exp (s • Q) * Q) i j := by
  let u := matrixEntry i j
  have hd (s : ℝ) : HasDerivAt (fun v : ℝ => (NormedSpace.exp (v • Q)) i j)
      ((NormedSpace.exp (s • Q) * Q) i j) s := by
    have h := u.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const Q s)
    exact h
  have hc : Continuous (fun s : ℝ => (NormedSpace.exp (s • Q) * Q) i j) := by
    change Continuous (fun s : ℝ => u (NormedSpace.exp (s • Q) * Q))
    apply u.continuous.comp
    apply Continuous.mul_const
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const Q s).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp only [zero_smul, NormedSpace.exp_zero]
  ring

theorem finiteKilledMass_forward_integral {L : Lattice} {A : Layout} {d : ℕ}
    (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l)) (B : ℕ)
    (a b : BoxState L A d B) (t : ℝ) (ht : 0 ≤ t) :
    (finiteKilledMass R B t a.val b.val).toReal =
      (1 : Matrix (BoxState L A d B) (BoxState L A d B) ℝ) a b +
        ∫ s in (0 : ℝ)..t, ∑ c : BoxState L A d B,
          (finiteKilledMass R B s a.val c.val).toReal * clockGenerator L A R c.val.val b.val.val := by
  classical
  let E : BoundedArrayRates L A d := boxEnvironment R hR B
  have hrate (l : Fin d) (x : ℤ) (hx : x ∈ Icc (-(B : ℤ)) (B : ℤ)) :
      (E.rates l).birth x = (R l).birth x ∧ (E.rates l).death x = (R l).death x := by
    simp only [E, boxEnvironment, BoundedArrayRates.ofSiteBound, truncateRates, ite_eq_left hx, and_self]
  have hE (s : ℝ) (hs : 0 ≤ s) (z : BoxState L A d B) :
      (finiteKilledMass R B s a.val z.val).toReal =
        NormedSpace.exp (s • finiteBoxGenerator L A R B) a z := by
    rw [finiteKilledMass_eq_jointEvent_of_local_rates R E B hrate s hs a z,
      finiteBoxExp_eq_jointEvent_real_of_local_rates R E B hrate s hs a z, measureReal_def]
  rw [hE t ht b, matrixExp_forward_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs₀ : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
  change (NormedSpace.exp (s • finiteBoxGenerator L A R B) * finiteBoxGenerator L A R B) a b =
    ∑ c : BoxState L A d B,
      (finiteKilledMass R B s a.val c.val).toReal * clockGenerator L A R c.val.val b.val.val
  rw [Matrix.mul_apply]
  simp only [hE s hs₀, finiteBoxGenerator]

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- All possible incoming terms of the true array generator at a destination. -/
abbrev Incoming (R : Fin d → Rates) (b : LegalState L A d) :=
  {z : LegalState L A d // clockGenerator L A R z.val b.val ≠ 0}

instance incoming_finite (R : Fin d → Rates) (b : LegalState L A d) : Finite (Incoming R b) :=
  (clockGenerator_finite_predecessors R b).to_subtype

instance incoming_fintype (R : Fin d → Rates) (b : LegalState L A d) : Fintype (Incoming R b) :=
  Fintype.ofFinite _

private theorem continuous_finiteKilledMass_real (R : Fin d → Rates) (B : ℕ)
    (a b : LegalState L A d) : Continuous (fun t : ℝ => (finiteKilledMass R B t a b).toReal) := by
  classical
  by_cases ha : boxSafe B a
  · by_cases hb : boxSafe B b
    · let u := matrixEntry (⟨a,ha⟩ : BoxState L A d B) (⟨b,hb⟩ : BoxState L A d B)
      simp only [finiteKilledMass, dite_eq_left ha, dite_eq_left hb, ENNReal.toReal_ofReal']
      apply Continuous.max _ continuous_const
      change Continuous (fun t : ℝ => u (NormedSpace.exp (t • finiteBoxGenerator L A R B)))
      apply u.continuous.comp
      exact continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_exp_smul_const (finiteBoxGenerator L A R B) t).continuousAt
    · simp [finiteKilledMass, ha, hb, continuous_const]
  · simp [finiteKilledMass, ha, continuous_const]

private theorem tendsto_finiteKilledMass_real (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (s : ℝ) (hs : 0 ≤ s) (a b : LegalState L A d) :
    Tendsto (fun B : ℕ => (finiteKilledMass R B s a b).toReal) atTop
      (𝓝 (minimalKernel R s a b)) := by
  have ht : minimalMass R s a b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum b).trans (minimalMass_row_le_one R hR s hs a))
  exact (ENNReal.tendsto_toReal ht).comp
    (tendsto_atTop_iSup (fun _ _ h => finiteKilledMass_mono R hR h s hs a b))

private theorem finiteKilledMass_real_le_one (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (B : ℕ) (s : ℝ) (hs : 0 ≤ s) (a b : LegalState L A d) :
    (finiteKilledMass R B s a b).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
    ((ENNReal.le_tsum b).trans (finiteKilledMass_row_le_one R hR B s hs a))

/-- The literal minimal clock kernel solves the integrated forward equation,
with an exact finite incoming sum even on the bilateral lattice. -/
theorem minimalKernel_forward_integral (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (a b : LegalState L A d) (t : ℝ) (ht : 0 ≤ t) :
    minimalKernel R t a b = DetStructures.delta a b +
      ∫ s in (0 : ℝ)..t, ∑ z : Incoming R b,
        minimalKernel R s a z.val * clockGenerator L A R z.val.val b.val := by
  classical
  let f (B : ℕ) (s : ℝ) (z : LegalState L A d) := (finiteKilledMass R B s a z).toReal
  let q (z : LegalState L A d) := clockGenerator L A R z.val b.val
  let g (B : ℕ) (s : ℝ) := ∑ z : Incoming R b, f B s z.val * q z.val
  let k (s : ℝ) := ∑ z : Incoming R b, minimalKernel R s a z.val * q z.val
  let M := ∑ z : Incoming R b, ‖q z.val‖
  have hconv : Tendsto (fun B => ∫ s in (0 : ℝ)..t, g B s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, k s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ => M)
    · exact Eventually.of_forall fun B => (continuous_finsetSum _ fun z _ =>
        (continuous_finiteKilledMass_real R B a z.val).mul_const (q z.val)).aestronglyMeasurable
    · exact Eventually.of_forall fun B => ae_of_all _ fun s hs => by
        have hs' : 0 ≤ s := (by simpa only [uIoc_of_le ht] using hs : s ∈ Ioc 0 t).1.le
        calc
          ‖g B s‖ ≤ ∑ z : Incoming R b, ‖f B s z.val * q z.val‖ := norm_sum_le _ _
          _ ≤ M := Finset.sum_le_sum fun z _ => by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) (finiteKilledMass_real_le_one R hR B s hs' a z.val)
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun s hs => by
        have hs' : 0 ≤ s := (by simpa only [uIoc_of_le ht] using hs : s ∈ Ioc 0 t).1.le
        exact tendsto_finsetSum _ fun z _ =>
          (tendsto_finiteKilledMass_real R hR s hs' a z.val).mul_const (q z.val)
  have hgoal : Tendsto (fun B : ℕ => DetStructures.delta a b + ∫ s in (0 : ℝ)..t, g B s)
      atTop (𝓝 (DetStructures.delta a b + ∫ s in (0 : ℝ)..t, k s)) :=
    tendsto_const_nhds.add hconv
  obtain ⟨B₀,hB₀⟩ := exists_box_bound (fun x : Sum Bool (Incoming R b) =>
    x.elim (fun y => if y then a else b) Subtype.val)
  have hEq : ∀ᶠ B : ℕ in atTop, DetStructures.delta a b + ∫ s in (0 : ℝ)..t, g B s =
      f B t b := by
    filter_upwards [eventually_ge_atTop B₀] with B hB
    have ha : boxSafe B a := boxSafe_mono hB (hB₀ (.inl true))
    have hb : boxSafe B b := boxSafe_mono hB (hB₀ (.inl false))
    let e (z : Incoming R b) : BoxState L A d B := ⟨z.val,boxSafe_mono hB (hB₀ (.inr z))⟩
    have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun v : BoxState L A d B => v.val) h)
    have hdiag : (1 : Matrix (BoxState L A d B) (BoxState L A d B) ℝ) ⟨a,ha⟩ ⟨b,hb⟩ =
        DetStructures.delta a b := by
      simp [Matrix.one_apply, DetStructures.delta]
    rw [show f B t b = (finiteKilledMass R B t (⟨a,ha⟩ : BoxState L A d B).val
      (⟨b,hb⟩ : BoxState L A d B).val).toReal from rfl,
      finiteKilledMass_forward_integral R hR B ⟨a,ha⟩ ⟨b,hb⟩ t ht, hdiag]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change (∑ z : Incoming R b, f B s z.val * q z.val) =
      ∑ z : BoxState L A d B, f B s z.val * q z.val
    apply Fintype.sum_of_injective e he
    · intro z hz
      have h : q z.val = 0 := by
        by_contra h
        apply hz
        exact ⟨⟨z.val,h⟩, Subtype.ext rfl⟩
      rw [h,mul_zero]
    · intro z
      rfl
  exact tendsto_nhds_unique (tendsto_finiteKilledMass_real R hR t ht a b) (hgoal.congr' hEq)

end KM.GeneralGibbs
