module

public import KM.InfiniteCoalescing

/-! Simultaneous all-real-time coalescence of the countable family started at
time zero. Rational observation events are countable; discrete right
continuity extends the resulting probability-one property to real times. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
namespace KM.InfiniteCoalescing

def RationalCoalescing
    (g : ℕ → DiscreteCadlagOscillation.CadlagSpace) : Prop :=
  ∀ (i j : ℕ) (q r : ℚ), 0 ≤ q → q ≤ r →
    process (q : ℝ) g i = process (q : ℝ) g j →
      process (r : ℝ) g i = process (r : ℝ) g j

theorem measurable_process (t : ℝ) (i : ℕ) :
    Measurable (fun g : ℕ → DiscreteCadlagOscillation.CadlagSpace =>
      process t g i) :=
  (measurable_of_countable decode).comp
    ((DiscreteCadlagOscillation.measurable_eval t).comp (measurable_pi_apply i))

theorem measurableSet_rationalCoalescing :
    MeasurableSet {g : ℕ → DiscreteCadlagOscillation.CadlagSpace |
      RationalCoalescing g} := by
  simp only [RationalCoalescing, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro r
  by_cases hq : 0 ≤ q
  · by_cases hqr : q ≤ r
    · simp only [hq, hqr, iInter_true]
      have h1 := measurableSet_eq_fun (measurable_process (q : ℝ) i)
        (measurable_process (q : ℝ) j)
      have h2 := measurableSet_eq_fun (measurable_process (r : ℝ) i)
        (measurable_process (r : ℝ) j)
      convert h1.compl.union h2 using 1
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      exact imp_iff_not_or
    · simp [hqr]
  · simp [hq]

theorem pathFamilyLaw_ae_rationalCoalescing (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    ∀ᵐ g ∂pathFamilyLaw E dual κ, RationalCoalescing g := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro q
  apply ae_all_iff.mpr
  intro r
  by_cases hq : 0 ≤ q
  · by_cases hqr : q ≤ r
    · have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
      have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
      filter_upwards [pathFamilyLaw_ae_coalescing_at E dual κ i j
        (q : ℝ) (r : ℝ) hqR hqrR] with g hg
      exact fun _ _ => hg
    · exact Filter.Eventually.of_forall (fun _ _ h => False.elim (hqr h))
  · exact Filter.Eventually.of_forall (fun _ h => False.elim (hq h))

/-- Rational coalescence of discrete right-continuous coordinates forces
coalescence at every ordered pair of nonnegative real times. -/
theorem rationalCoalescing_real {g : ℕ → DiscreteCadlagOscillation.CadlagSpace}
    (hg : RationalCoalescing g) (i j : ℕ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (he : process s g i = process s g j) :
    process t g i = process t g j := by
  rcases hst.eq_or_lt with rfl | hst
  · exact he
  obtain ⟨u, hsu, hui⟩ := DiscreteCadlag.rightValue_ratTrace
    (g i).property.isRightContinuous s
  obtain ⟨v, hsv, hvj⟩ := DiscreteCadlag.rightValue_ratTrace
    (g j).property.isRightContinuous s
  have hbound : s < min (min (u : ℝ) (v : ℝ)) t :=
    lt_min (lt_min hsu hsv) hst
  obtain ⟨q, hsq, hqbound⟩ := exists_rat_btwn hbound
  have hqu : q < u := by exact_mod_cast
    (lt_of_lt_of_le hqbound ((min_le_left _ _).trans (min_le_left _ _)))
  have hqv : q < v := by exact_mod_cast
    (lt_of_lt_of_le hqbound ((min_le_left _ _).trans (min_le_right _ _)))
  have hqt : (q : ℝ) < t := lt_of_lt_of_le hqbound (min_le_right _ _)
  obtain ⟨u', htu, huri⟩ := DiscreteCadlag.rightValue_ratTrace
    (g i).property.isRightContinuous t
  obtain ⟨v', htv, hvrj⟩ := DiscreteCadlag.rightValue_ratTrace
    (g j).property.isRightContinuous t
  obtain ⟨r, htr, hrbound⟩ := exists_rat_btwn (lt_min htu htv)
  have hru : r < u' := by exact_mod_cast
    (lt_of_lt_of_le hrbound (min_le_left _ _))
  have hrv : r < v' := by exact_mod_cast
    (lt_of_lt_of_le hrbound (min_le_right _ _))
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hs.trans_lt hsq).le
  have hqr : q ≤ r := by exact_mod_cast (hqt.trans htr).le
  have hqi : (g i).val (q : ℝ) = (g i).val s := hui q hsq hqu
  have hqj : (g j).val (q : ℝ) = (g j).val s := hvj q hsq hqv
  have hri : (g i).val (r : ℝ) = (g i).val t := huri r htr hru
  have hrj : (g j).val (r : ℝ) = (g j).val t := hvrj r htr hrv
  have heq : process (q : ℝ) g i = process (q : ℝ) g j := by
    simpa only [process, DiscreteCadlagOscillation.eval, hqi, hqj] using he
  have her := hg i j q r hq0 hqr heq
  simpa only [process, DiscreteCadlagOscillation.eval, hri, hrj] using her

/-- One probability-one event covers every label pair and all real times. -/
theorem pathFamilyLaw_ae_coalescing (E : BoundedPaths.Environment)
    (dual : Bool) (κ : ℕ → Site) :
    ∀ᵐ g ∂pathFamilyLaw E dual κ,
      ∀ (i j : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t →
        process s g i = process s g j → process t g i = process t g j := by
  filter_upwards [pathFamilyLaw_ae_rationalCoalescing E dual κ] with g hg
  exact fun i j s t hs hst he => rationalCoalescing_real hg i j s t hs hst he

end KM.InfiniteCoalescing
