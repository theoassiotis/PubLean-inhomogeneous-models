module

public import KM.NaturalOriginalDoobLocality
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Closed-horizon escape for every actual deterministic alternating
prefix. Its positive fixed-top Gibbs atom bounds the exit probability
by an original natural Doob path whose càdlàg trajectory is bounded on
the compact time interval. The compare-and-exhaust argument is uniform
over all localizations beyond the box. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace KM.AlternatingGibbsHorizonEscape
open Graphical NaturalKilledProcess GibbsState GibbsTower GibbsMarkovProjection AlternatingProjectivity
open AlternatingGibbsHorizonPrefix NaturalOriginalDoobLocality

/-- The actual natural original top row remains live and below the box
bound throughout the closed interval. -/
def naturalSafeEvent (n B : ℕ) (T : ℝ≥0) : Set (NaturalDoobHorizon.Sample n) :=
  {f | ∀ t : ℝ, 0 ≤ t → t ≤ T → boxState B (PathSpace.eval t f)}

theorem measurableSet_naturalSafeEvent (n B : ℕ) (T : ℝ≥0) :
    MeasurableSet (naturalSafeEvent n B T) :=
  RationalSafety.measurableSet_safety (boxState B)
    (Set.to_countable _).measurableSet T T.2

private theorem naturalSafeEvent_mono (n : ℕ) (T : ℝ≥0) :
    Monotone (fun B => naturalSafeEvent n B T) := by
  intro B C hBC f hf t h0 hT
  have hsafe := hf t h0 hT
  cases he : PathSpace.eval t f with
  | none => simp only [he, boxState] at hsafe
  | some y =>
    rw [he] at hsafe
    exact fun i => (hsafe i).trans (Int.ofNat_le.mpr hBC)

private theorem horizonLive_exists_safe_box (n : ℕ) (T : ℝ≥0) (f : NaturalDoobHorizon.Sample n)
    (hf : NaturalDoobHorizon.HorizonLive n T f) : ∃ B, f ∈ naturalSafeEvent n B T := by
  let last : NaturalKilledProcess.State (n+1) → ℤ := fun y =>
    y.elim 0 fun z => z.val (Fin.last n)
  have hc : Continuous last := continuous_of_discreteTopology
  have hbounded := isBounded_image_of_isCadlag_of_isCompact (f.property.continuous_comp hc)
    (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ)))
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hbounded
  obtain ⟨B,hB⟩ := exists_nat_gt C
  refine ⟨B,?_⟩
  intro t h0 hT
  cases he : PathSpace.eval t f with
  | none => exact (hf t h0 hT he).elim
  | some y =>
    change ∀ i, y.val i ≤ (B : ℤ)
    intro i
    have ht := hC (last (f.val t)) ⟨t,⟨h0,hT⟩,rfl⟩
    change ‖last (PathSpace.eval t f)‖ ≤ C at ht
    rw [he] at ht
    change ‖y.val (Fin.last n)‖ ≤ C at ht
    rw [Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast y.property.2 (Fin.last n))] at ht
    have hlast : y.val (Fin.last n) ≤ (B : ℤ) := by
      exact_mod_cast ht.trans hB.le
    exact (y.property.1.monotone (Fin.le_last i)).trans hlast

/-- The natural original top process is almost surely contained in an
increasing sequence of boxes on each fixed closed horizon. -/
theorem natural_boxSafe_tendsto_one (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (T : ℝ≥0)
    (z : Chamber R.lattice (n+1)) :
    Tendsto (fun B => NaturalDoobHorizon.law R hL n T z (naturalSafeEvent n B T)) atTop (𝓝 1) := by
  let μ := NaturalDoobHorizon.law R hL n T z
  let _ : IsProbabilityMeasure μ := NaturalDoobHorizon.law_probability R hR hL hN n T T.2 z
  have hmass : μ (⋃ B, naturalSafeEvent n B T) = 1 := by
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [NaturalDoobHorizon.ae_horizonLive R hL n T T.2 z] with f hf
    obtain ⟨B,hB⟩ := horizonLive_exists_safe_box n T f hf
    have hmem : f ∈ ⋃ B : ℕ, naturalSafeEvent n B T := mem_iUnion.mpr ⟨B,hB⟩
    exact propext (iff_of_true hmem (mem_univ f))
  change Tendsto (μ ∘ fun B => naturalSafeEvent n B T) atTop (𝓝 1)
  rw [← hmass]
  exact tendsto_measure_iUnion_atTop (naturalSafeEvent_mono n T)

theorem natural_boxExit_tendsto_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (T : ℝ≥0)
    (z : Chamber R.lattice (n+1)) :
    Tendsto (fun B => NaturalDoobHorizon.law R hL n T z (naturalSafeEvent n B T)ᶜ) atTop (𝓝 0) := by
  let μ := NaturalDoobHorizon.law R hL n T z
  let _ : IsProbabilityMeasure μ := NaturalDoobHorizon.law_probability R hR hL hN n T T.2 z
  change Tendsto (fun B => μ (naturalSafeEvent n B T)ᶜ) atTop (𝓝 0)
  simp only [show ∀ B, μ (naturalSafeEvent n B T)ᶜ = 1 - μ (naturalSafeEvent n B T) from
    fun B => (measure_compl (measurableSet_naturalSafeEvent n B T) (measure_ne_top _ _)).trans
      (by rw [measure_univ])]
  exact (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
    (fun B => (measure_mono (subset_univ (naturalSafeEvent n B T))).trans_eq measure_univ)).mpr
      (natural_boxSafe_tendsto_one R hR hL hN n T z)

private theorem last_toNat_le_iff (E : BoundedPaths.Environment) (n B : ℕ)
    (x : Chamber E.rates.lattice (n+1)) :
    (x.val (Fin.last n)).val.toNat ≤ B ↔ ∀ i, (x.val i).val ≤ (B : ℤ) := by
  have hnonneg := (chamberLive E.halfLine x).property.2 (Fin.last n)
  change 0 ≤ (x.val (Fin.last n)).val at hnonneg
  constructor
  · intro h i
    have hlast : (x.val (Fin.last n)).val ≤ (B : ℤ) := by omega
    have hi := x.property.monotone (Fin.le_last i)
    change (x.val i).val ≤ (x.val (Fin.last n)).val at hi
    exact hi.trans hlast
  · intro h
    have hlast := h (Fin.last n)
    omega

private theorem topExit_eq_natural (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (E : BoundedPaths.Environment)
    (n B : ℕ) (h : AlternatingGeneratorLocality.LocalRates R E.rates B) (T : ℝ≥0)
    (x : NaturalKilledProcess.Live (n+1)) (hx : ∀ i, x.val i ≤ (B : ℤ)) :
    DoobPaths.pathLaw E false n (liveChamber E.halfLine x) (topExitEvent E n B T) =
      NaturalDoobHorizon.law R hL n T (liveChamber hL x) (naturalSafeEvent n B T)ᶜ := by
  let μ := NaturalDoobHorizon.law R hL n T (liveChamber hL x)
  let _ : IsProbabilityMeasure μ := NaturalDoobHorizon.law_probability R hR hL hN n T T.2 _
  have htop : (topExitEvent E n B T)ᶜ = {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ i, ((DoobPaths.process t ω).val i).val ≤ (B : ℤ)} := by
    simp only [topExitEvent, compl_compl]
    ext ω
    simp only [mem_ofPred_eq, last_toNat_le_iff]
  have he := box_survival_eq_bounded R hR hL hN E n B h T x hx
  change μ (naturalSafeEvent n B T) = _ at he
  rw [← compl_compl (topExitEvent E n B T),
    measure_compl ((measurableSet_topExitEvent E n B T).compl) (measure_ne_top _ _),
    measure_compl (measurableSet_naturalSafeEvent n B T) (measure_ne_top _ _),
    htop, ← he, measure_univ, measure_univ]

private theorem projection_chamberLive_eq (E F : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+1)) (ha : Admissible a) :
    liveChamber E.halfLine (chamberLive F.halfLine (originalProjection F n a)) =
      originalProjection E n a := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change ((originalProjection F n a).val i).val = ((originalProjection E n a).val i).val
  have hE := (chamberLive E.halfLine (originalProjection E n a)).property.2 i
  have hF := (chamberLive F.halfLine (originalProjection F n a)).property.2 i
  change 0 ≤ ((originalProjection E n a).val i).val at hE
  change 0 ≤ ((originalProjection F n a).val i).val at hF
  exact (Int.toNat_of_nonneg hF).symm.trans
    ((congrArg (Nat.cast : ℕ → ℤ)
      ((originalProjection_coordinates F n a ha i).trans (originalProjection_coordinates E n a ha i).symm)).trans
      (Int.toNat_of_nonneg hE))

private theorem projection_chamberLive_le (E : BoundedPaths.Environment) (n C : ℕ)
    (a : State (2*n+1)) (ha : Admissible a) (hC : AlternatingBoxComparison.boxSafe C a) :
    ∀ i, (chamberLive E.halfLine (originalProjection E n a)).val i ≤ (C : ℤ) := by
  intro i
  have hp := originalProjection_coordinates E n a ha i
  have hb := hC ⟨2*n,by omega⟩ ⟨i.val,by omega⟩
  have hn : originalSquareTop n a i ≤ C := by
    simpa only [GibbsState.originalSquareTop, entry, show 2*n < 2*n+1 by omega,
      show i.val < 2*n+1 by omega, dite_true] using hb
  change ((originalProjection E n a).val i).val ≤ (C : ℤ)
  omega

/-- The exit mass from the actual deterministic prefix is uniformly
dominated by the natural top exit mass divided by a fixed positive Gibbs
atom. The localization may extend arbitrarily far beyond the tested box. -/
theorem bounded_exit_le_natural_exit (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n C : ℕ)
    {d : ℕ} (h : d ≤ 2*n+1) (a : State (2*n+1)) (ha : Admissible a)
    (hC : AlternatingBoxComparison.boxSafe C a) (T : ℝ≥0) :
    let E := BoundedRateLocalization.environment R hR hL (C+1)
    let x := chamberLive E.halfLine (originalProjection E n a)
    let w := originalStateLaw E.positive E.halfLine n (PMF.pure (originalProjection E n a)) a
    0 < w ∧ w ≠ ∞ ∧ ∀ B M : ℕ, C ≤ B → B ≤ M →
      BoundedAlternating.pathLaw (BoundedRateLocalization.environment R hR hL (M+1))
          (restrictState h a) (exitEvent B T) ≤
        NaturalDoobHorizon.law R hL n T (liveChamber hL x) (naturalSafeEvent n B T)ᶜ / w := by
  dsimp only
  let E := BoundedRateLocalization.environment R hR hL (C+1)
  let x := chamberLive E.halfLine (originalProjection E n a)
  let w := originalStateLaw E.positive E.halfLine n (PMF.pure (originalProjection E n a)) a
  have hw : 0 < w := original_fixedTop_atom_pos E n a ha
  have hwf : w ≠ ∞ := PMF.apply_ne_top _ _
  refine ⟨hw,hwf,?_⟩
  intro B M hCB hBM
  let F := BoundedRateLocalization.environment R hR hL (M+1)
  have hl : AlternatingGeneratorLocality.LocalRates R F.rates B := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · exact (BoundedRateLocalization.localizedRates_birth R (M+1) j (Int.natCast_nonneg _) (by omega)).symm
    · exact (BoundedRateLocalization.localizedRates_death R (M+1) j (Int.natCast_nonneg _) (by omega)).symm
  have hweight : w = originalStateLaw F.positive F.halfLine n (PMF.pure (originalProjection F n a)) a := by
    apply AlternatingGibbsHorizonLocality.original_fixedTop_atom_eq_local E F n C _ _ a ha hC
    · intro j hj
      exact (BoundedRateLocalization.localizedRates_birth R (C+1) j
        (Int.natCast_nonneg _) (by omega)).trans (hl.1 j (hj.trans hCB))
    · intro j hj
      exact (BoundedRateLocalization.localizedRates_death R (C+1) j
        (Int.natCast_nonneg _) (by omega)).trans (hl.2 j (by omega))
  have hstart : liveChamber F.halfLine x = originalProjection F n a :=
    projection_chamberLive_eq F E n a ha
  have hx : ∀ i, x.val i ≤ (B : ℤ) := fun i =>
    (projection_chamberLive_le E n C a ha hC i).trans (Int.ofNat_le.mpr hCB)
  have hbound := prefix_exit_mul_gibbs_atom_le F n B h a ha T
  rw [← hweight, ← hstart, topExit_eq_natural R hR hL hN F n B hl T x hx] at hbound
  change BoundedAlternating.pathLaw F (restrictState h a) (exitEvent B T) ≤ _ / w
  exact (ENNReal.le_div_iff_mul_le (Or.inl hw.ne') (Or.inl hwf)).mpr (by simpa only [mul_comm] using hbound)

private theorem boxSafe_exit_mass (E : BoundedPaths.Environment) {d : ℕ} (a : State d)
    (B : ℕ) (T : ℝ≥0) : BoundedAlternating.pathLaw E a (exitEvent B T) =
      1 - AlternatingGeneratorLocality.safePathLaw E B T a univ := by
  rw [AlternatingGeneratorLocality.safePathLaw_apply E B T a univ MeasurableSet.univ]
  simp only [preimage_univ, univ_inter]
  have he : DetStructures.Path.SurvivalEvent (AlternatingBoxComparison.boxSafe B) (T : ℝ) =
      (exitEvent (d := d) B T)ᶜ := by
    rw [exitEvent, compl_compl]
    rfl
  rw [he]
  conv_lhs => rw [← compl_compl (exitEvent B T)]
  rw [measure_compl ((measurableSet_exitEvent B T).compl) (measure_ne_top _ _), measure_univ]

/-- The actual localized array laws from every admissible initial array
exhaust mass inside expanding boxes on any fixed closed horizon. -/
theorem bounded_boxSafe_tendsto_one (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (a : State d) (ha : Admissible a) (T : ℝ≥0) :
    Tendsto (fun B : ℕ => AlternatingGeneratorLocality.safePathLaw
      (BoundedRateLocalization.environment R hR hL (B+1)) B T a univ) atTop (𝓝 1) := by
  obtain ⟨n,h,p,hp,rfl⟩ := exists_original_extension a ha
  let C := Finset.univ.sup fun l => Finset.univ.sup (p l)
  have hC : AlternatingBoxComparison.boxSafe C p := fun l i =>
    (Finset.le_sup (f := p l) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun l => Finset.univ.sup (p l)) (Finset.mem_univ l))
  let E := BoundedRateLocalization.environment R hR hL (C+1)
  let x := chamberLive E.halfLine (originalProjection E n p)
  let w := originalStateLaw E.positive E.halfLine n (PMF.pure (originalProjection E n p)) p
  obtain ⟨hw,_,hdom⟩ := bounded_exit_le_natural_exit R hR hL hN n C h p hp hC T
  have hdiv : Tendsto (fun B => NaturalDoobHorizon.law R hL n T (liveChamber hL x)
      (naturalSafeEvent n B T)ᶜ / w) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using ENNReal.Tendsto.mul_const
      (natural_boxExit_tendsto_zero R hR hL hN n T (liveChamber hL x))
      (b := w⁻¹) (Or.inr (ENNReal.inv_ne_top.mpr hw.ne'))
  have hzero : Tendsto (fun B => BoundedAlternating.pathLaw
      (BoundedRateLocalization.environment R hR hL (B+1)) (restrictState h p) (exitEvent B T)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [eventually_ge_atTop C] with B hB
    exact hdom B B hB le_rfl
  simp_rw [boxSafe_exit_mass] at hzero
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun B => ?_)).mp hzero
  rw [AlternatingGeneratorLocality.safePathLaw_apply _ _ _ _ univ MeasurableSet.univ]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

#print axioms bounded_exit_le_natural_exit
#print axioms bounded_boxSafe_tendsto_one
end KM.AlternatingGibbsHorizonEscape
