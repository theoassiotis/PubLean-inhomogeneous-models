module

public import KM.Graphical.BlockRawUniformDomination
public import KM.Graphical.BlockRawFiniteRange
public import KM.Graphical.BlockRawTraceContinuity
public import KM.Graphical.BlockRawTraceRegularity
public import KM.Graphical.BlockRawOscillationGrid

/-! Finite oscillation of the concrete raw rational process. The stopping
estimate compares arbitrarily fine grids with the actual surviving path
law, and the finite killed lower range provides the local uniform constant. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace KM.Graphical.BlockRawRational

/-- Enlarge any finite rational grid to contain both endpoints of [0,T]. -/
theorem exists_augmented_grid (I : Finset ℚ) (T : ℚ) (hT : 0 ≤ T) :
    ∃ m : ℕ, ∃ q : Fin (m+1) → ℚ, StrictMono q ∧ q 0 = 0 ∧ q (Fin.last m) = T ∧
      (∀ i, 0 ≤ q i ∧ q i ≤ T) ∧
      ∀ t ∈ I, 0 ≤ t → t ≤ T → ∃ i, q i = t := by
  classical
  let J := insert 0 (insert T (I.filter fun t => 0 ≤ t ∧ t ≤ T))
  have h0 : (0 : ℚ) ∈ J := by simp [J]
  have hTmem : T ∈ J := by simp [J]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨0, h0⟩)
  let e : Fin (m+1) ≃o J := J.orderIsoOfFin hm
  let q : Fin (m+1) → ℚ := fun i => (e i).val
  have hbounds (i : Fin (m+1)) : 0 ≤ q i ∧ q i ≤ T := by
    have hi := (e i).property
    simp only [J, Finset.mem_insert, Finset.mem_filter] at hi
    rcases hi with h | h | ⟨_, h⟩
    · change 0 ≤ (e i).val ∧ (e i).val ≤ T
      rw [h]
      exact ⟨le_rfl, hT⟩
    · change 0 ≤ (e i).val ∧ (e i).val ≤ T
      rw [h]
      exact ⟨hT, le_rfl⟩
    · exact h
  have hmono : StrictMono q := fun _ _ h => e.strictMono h
  have hq0 : q 0 = 0 := by
    obtain ⟨i, hi⟩ := e.surjective ⟨0, h0⟩
    apply le_antisymm
    · exact (hmono.monotone (Fin.zero_le i)).trans_eq (congrArg Subtype.val hi)
    · exact (hbounds 0).1
  have hqlast : q (Fin.last m) = T := by
    obtain ⟨i, hi⟩ := e.surjective ⟨T, hTmem⟩
    apply le_antisymm (hbounds _).2
    have hqi : q i = T := congrArg Subtype.val hi
    exact hqi.symm.trans_le (hmono.monotone (Fin.le_last i))
  refine ⟨m, q, hmono, hq0, hqlast, hbounds, ?_⟩
  intro t ht ht0 htT
  have htJ : t ∈ J := by simp [J, ht, ht0, htT]
  obtain ⟨i, hi⟩ := e.surjective ⟨t, htJ⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem strictMono_time_of_nonneg {ι : Type*} [Preorder ι] (q : ι → ℚ)
    (hq : StrictMono q) (hnn : ∀ i, 0 ≤ q i) : StrictMono (time ∘ q) := by
  intro i j hij
  change max (q i : ℝ) 0 < max (q j : ℝ) 0
  rw [max_eq_left (show 0 ≤ (q i : ℝ) by exact_mod_cast hnn i),
    max_eq_left (show 0 ≤ (q j : ℝ) by exact_mod_cast hnn j)]
  exact_mod_cast hq hij

theorem ofFn_eq_sort_image {m : ℕ} (q : Fin m → ℚ) (hq : StrictMono q) :
    List.ofFn q = (Finset.univ.image q).sort (· ≤ ·) := by
  have he : (List.ofFn q).toFinset = Finset.univ.image q := by
    ext t
    simp [List.mem_ofFn]
  rw [← he]
  symm
  apply (List.toFinset_sort (· ≤ ·) hq.sortedLT_ofFn.nodup).mpr
  rw [List.pairwise_ofFn]
  exact fun i j hij => hq.monotone hij.le

open BlockRawOscillationGrid BlockRawDomination BlockRawTrace DiscreteCadlagOscillation

/-- The finite-grid stopping estimates imply the full rational path
regularity once the actual lower trajectory has finite live range. -/
theorem ae_finiteOscillation_of_survivor_domination
    {α β : Type*} [Encodable α] [Countable β]
    [TopologicalSpace (Option α)] [DiscreteTopology (Option α)]
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    (μ : Measure (ℚ → Option α)) (a : α) (lower : α → β)
    (survivor : ℝ≥0 → Measure (BlockDoobPathHistory.Segment α))
    [∀ T, IsFiniteMeasure (survivor T)]
    (hinit : ∀ T : ℝ≥0, ∀ᵐ g ∂survivor T, PathSpace.eval 0 g = some a)
    (hlive : ∀ T : ℝ≥0, ∀ᵐ g ∂survivor T, DoobUnitPathChain.LiveThrough T g)
    (hpre : ∀ᵐ f ∂μ, ∀ q : ℚ, q ≤ 0 → f q = some a)
    (habs : ∀ᵐ f ∂μ, ∀ q r : ℚ, q ≤ r → f q = none → f r = none)
    (hrange : ∀ T : ℚ, 0 ≤ T → ∀ᵐ f ∂μ,
      ∃ B : Finset β, ∀ q : ℚ, 0 ≤ q → q ≤ T → ∀ x, f q = some x → lower x ∈ B)
    (hstop : ∀ (B : Finset β) (T : ℝ≥0), ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ (hit : List (Option α) → Option α → Prop),
      (∀ hist z, hit hist z → ∃ x, z = some x ∧ lower x ∈ B) →
      ∀ (m : ℕ) (q : Fin (m+1) → ℚ), StrictMono (time ∘ q) →
      (∀ i, 0 ≤ q i) → time (q (Fin.last m)) = T →
      δ * μ {f | hitsOn hit [] (some a) (List.ofFn fun i => f (q i))} ≤
        survivor T {g | hitsOn hit [] (some a) (List.ofFn fun i => PathSpace.eval (q i : ℝ) g)}) :
    ∀ᵐ f ∂μ, FiniteOscillation (encodeTrace f) := by
  classical
  have hbounded (T : ℚ) (hT : 0 ≤ T) : ∀ᵐ f ∂μ, BoundedOscillation (encodeTrace f) 0 T := by
    have hW (B : Finset β) : ∀ᵐ f ∂μ, ∃ N : ℕ, ¬ Witness lower B 0 T N f := by
      obtain ⟨δ, hδpos, hδ⟩ := hstop B (time T)
      let ν := (survivor (time T)).map (BlockRawTrace.rationalTrace (α := Option α))
      have hνfin : ∀ᵐ f ∂ν, FiniteOscillation (encodeTrace f) := by
        apply (ae_map_iff BlockRawTrace.measurable_rationalTrace.aemeasurable
          (DiscreteCadlagOscillation.measurableSet_finiteOscillation.preimage
            BlockRawTrace.measurable_encodeTrace)).2
        exact ae_of_all _ BlockRawTrace.rationalTrace_finiteOscillation
      apply ae_no_unbounded_witness_of_full_domination μ ν δ hδpos lower B 0 T
      · intro M I
        obtain ⟨m, q, hq, hq0, hqlast, hqb, hcover⟩ := exists_augmented_grid I T hT
        let good : Option α → Prop := fun z => ∃ x, z = some x ∧ lower x ∈ B
        let hit := endingHit good M
        have hhitB : ∀ hist z, hit hist z → ∃ x, z = some x ∧ lower x ∈ B :=
          fun _ _ h => h.1
        have hgrid : {f : ℚ → Option α | GridWitness lower B 0 T M I f} ⊆
            {f | hitsOn hit [] (some a) (List.ofFn fun i => f (q i))} := by
          intro f hf
          have hW' : GridWitness lower B 0 T M (Finset.univ.image q) f := by
            obtain ⟨l, hl, hmem, hlen, hlast⟩ := hf
            refine ⟨l, hl, ?_, hlen, hlast⟩
            intro r hr
            obtain ⟨i, hi⟩ := hcover r (hmem r hr).1 (hmem r hr).2.1 (hmem r hr).2.2.1
            exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩, (hmem r hr).2⟩
          have h := hitsOn_of_gridWitness lower B 0 T M (Finset.univ.image q) f (some a) hW'
          rw [← ofFn_eq_sort_image q hq, List.map_ofFn] at h
          exact h
        calc
          δ * μ {f | GridWitness lower B 0 T M I f} ≤
              δ * μ {f | hitsOn hit [] (some a) (List.ofFn fun i => f (q i))} :=
            mul_le_mul_right (measure_mono hgrid) δ
          _ ≤ survivor (time T)
              {g | hitsOn hit [] (some a) (List.ofFn fun i => PathSpace.eval (q i : ℝ) g)} :=
            hδ hit hhitB m q (strictMono_time_of_nonneg q hq (fun i => (hqb i).1))
              (fun i => (hqb i).1) (congrArg time hqlast)
          _ ≤ ν {f | Witness lower B 0 T M f} := by
            rw [Measure.map_apply BlockRawTrace.measurable_rationalTrace
              (measurableSet_witness lower B 0 T M)]
            apply measure_mono_ae
            filter_upwards [hinit (time T), hlive (time T)] with g hgi hgl hg
            let f := BlockRawTrace.rationalTrace g
            have hpair : (0 :: List.ofFn q).Pairwise (· ≤ ·) := by
              rw [List.pairwise_cons, List.pairwise_ofFn]
              refine ⟨?_, fun i j hij => hq.monotone hij.le⟩
              intro r hr
              obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
              exact (hqb i).1
            have hb : ∀ r ∈ 0 :: List.ofFn q, 0 ≤ r ∧ r ≤ T := by
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · exact ⟨le_rfl, hT⟩
              · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
                exact hqb i
            apply witness_of_hitsOn_sorted lower B 0 T M f (List.ofFn q) hpair hb
            · intro r hr
              have hbr := hb r hr
              exact hgl (r : ℝ) (by exact_mod_cast hbr.1)
                (by simpa only [BlockRawRationalGrid.time_coe_of_nonneg T hT] using
                  (show (r : ℝ) ≤ (T : ℝ) by exact_mod_cast hbr.2))
            · have hf0 : f 0 = some a := by simpa only [f, BlockRawTrace.rationalTrace, Rat.cast_zero] using hgi
              rw [hf0, List.map_ofFn]
              exact hg
      · exact hνfin.mono fun _ hf => hf 0 T
    filter_upwards [hrange T hT, habs, ae_all_iff.mpr hW] with f hB hfabs hfW
    obtain ⟨B, hB⟩ := hB
    exact boundedOscillation_of_noWitness lower B 0 T hfabs hB (hfW B)
  have hall : ∀ᵐ f ∂μ, ∀ T : ℚ, 0 ≤ T → BoundedOscillation (encodeTrace f) 0 T :=
    ae_all_iff.mpr fun T => by
      by_cases hT : 0 ≤ T
      · exact (hbounded T hT).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => (hT h).elim
  filter_upwards [hall, hpre] with f hf hpre
  apply finiteOscillation_of_nonnegative_bounds
  · intro q hq
    exact (hpre q hq).trans (hpre 0 le_rfl).symm
  · exact hf

open BlockKernels BlockRawKernel BlockRawRationalGrid BlockDoobPathHistory

theorem ae_upLaw_finiteOscillation (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    [Encodable (UpState R n)] (a : UpState R n) :
    ∀ᵐ f ∂upLaw R hA (some a), FiniteOscillation (encodeTrace f) := by
  refine ae_finiteOscillation_of_survivor_domination (upLaw R hA (some a)) a UpState.y
    (fun T => upSurvivalLaw R hA T a)
    (fun T => ae_upSurvivalLaw_initial R hA T a)
    (fun T => ae_upSurvivalLaw_live R hA T a) ?_ ?_ ?_ ?_
  · simpa only [upLaw] using ae_law_preZero (upRow R hA) (upRow_bind R hA) (upRow_zero R hA) (some a)
  · simpa only [upLaw] using ae_law_absorbing (upRow R hA) (upRow_bind R hA) (upRow_zero R hA)
      (fun _ => rfl) (some a)
  · intro T hT
    have h := ae_lowerLaw_live_finiteRange hA true (some a.y) (T : ℝ)
    have he := upLaw_lower R hA (some a)
    simp only [Option.map_some] at he
    rw [← he] at h
    have hm : Measurable (fun f : ℚ → Option (UpState R n) => fun q => (f q).map UpState.y) :=
      Measurable.of_eval fun q =>
        (measurable_of_countable (fun z : Option (UpState R n) => z.map UpState.y)).comp
          (measurable_pi_apply q)
    filter_upwards [ae_of_ae_map hm.aemeasurable h] with f hf
    obtain ⟨B, hB⟩ := hf
    refine ⟨B, ?_⟩
    intro q hq0 hqT x hx
    apply hB q ⟨by exact_mod_cast hq0, by exact_mod_cast hqT⟩ x.y
    simp only [hx, Option.map_some]
  · intro B T
    obtain ⟨δ, hδpos, hδ⟩ := up_rational_grid_hit_domination_uniform R hA B T
    exact ⟨δ, hδpos, fun hit hB m q hq hnn hT => hδ hit hB [] a m q hq hnn hT⟩

theorem ae_sameLaw_finiteOscillation (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    [Encodable (SameState R n)] (a : SameState R n) :
    ∀ᵐ f ∂sameLaw R hA (some a), FiniteOscillation (encodeTrace f) := by
  refine ae_finiteOscillation_of_survivor_domination (sameLaw R hA (some a)) a SameState.y
    (fun T => sameSurvivalLaw R hA T a)
    (fun T => ae_sameSurvivalLaw_initial R hA T a)
    (fun T => ae_sameSurvivalLaw_live R hA T a) ?_ ?_ ?_ ?_
  · simpa only [sameLaw] using ae_law_preZero (sameRow R hA) (sameRow_bind R hA) (sameRow_zero R hA) (some a)
  · simpa only [sameLaw] using ae_law_absorbing (sameRow R hA) (sameRow_bind R hA) (sameRow_zero R hA)
      (fun _ => rfl) (some a)
  · intro T hT
    have h := ae_lowerLaw_live_finiteRange hA false (some a.y) (T : ℝ)
    have he := sameLaw_lower R hA (some a)
    simp only [Option.map_some] at he
    rw [← he] at h
    have hm : Measurable (fun f : ℚ → Option (SameState R n) => fun q => (f q).map SameState.y) :=
      Measurable.of_eval fun q =>
        (measurable_of_countable (fun z : Option (SameState R n) => z.map SameState.y)).comp
          (measurable_pi_apply q)
    filter_upwards [ae_of_ae_map hm.aemeasurable h] with f hf
    obtain ⟨B, hB⟩ := hf
    refine ⟨B, ?_⟩
    intro q hq0 hqT x hx
    apply hB q ⟨by exact_mod_cast hq0, by exact_mod_cast hqT⟩ x.y
    simp only [hx, Option.map_some]
  · intro B T
    obtain ⟨δ, hδpos, hδ⟩ := same_rational_grid_hit_domination_uniform R hA B T
    exact ⟨δ, hδpos, fun hit hB m q hq hnn hT => hδ hit hB [] a m q hq hnn hT⟩

end KM.Graphical.BlockRawRational
