module

public import KM.AlternatingGeneratorLocality
public import KM.AlternatingGibbsHorizonLocality
public import KM.NaturalDoobHorizonFDD

/-! Safe closed-horizon comparison of the original independent killed
paths, followed by the canonical terminal h-density. The box predicate
keeps the cemetery excluded throughout the horizon. Endpoint locality
alone would not compare these path measures. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace KM.NaturalOriginalDoobLocality
open Graphical NaturalKilledProcess
open AlternatingGeneratorLocality AlternatingGeneratorLocality.BoundedHorizon

abbrev Closed (T : ℝ≥0) := Set.Icc (0 : ℝ) (T : ℝ)

def boxRow {k : ℕ} (B : ℕ) (u : NaturalKilledProcess.Row k) : Prop :=
  Safe u ∧ ∀ i, u i ≤ (B : ℤ)

def boxState {k : ℕ} (B : ℕ) : NaturalKilledProcess.State k → Prop
  | none => False
  | some y => ∀ i, y.val i ≤ (B : ℤ)

def crop (k : ℕ) (T : ℝ≥0) (f : PathSpace.Space (NaturalKilledProcess.State k)) :
    Closed T → NaturalKilledProcess.State k :=
  fun u => PathSpace.eval u.val f

theorem crop_measurable (k : ℕ) (T : ℝ≥0) : Measurable (crop k T) :=
  Measurable.of_eval fun u => PathSpace.measurable_eval u.val

private theorem horizonSafe_iff {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (f : ℝ → α) (hf : IsRightContinuous f) (safe : α → Prop) (T : ℝ≥0) :
    (fun u : Closed T => f u.val) ∈ horizonSafe safe T ↔
      ∀ u : ℝ, 0 ≤ u → u ≤ T → safe (f u) := by
  change safe (f T) ∧ (∀ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < ↑T}, safe (f q.val)) ↔ _
  rw [RationalSafety.safety_iff_rat f hf safe (T : ℝ) T.2]
  exact and_congr_right fun _ => ⟨fun h q h0 hT => h ⟨q,h0,hT⟩,
    fun h q => h q.val q.property.1 q.property.2⟩

/-- Crop a finite independent family stored coordinate-first. -/
def finiteCrop (k : ℕ) (T : ℝ≥0) (g : Fin k → ℝ≥0 → ℤ) :
    Closed T → NaturalKilledProcess.Row k :=
  fun u i => g i ⟨u.val,u.property.1⟩

theorem finiteCrop_measurable (k : ℕ) (T : ℝ≥0) : Measurable (finiteCrop k T) :=
  Measurable.of_eval fun u => Measurable.of_eval fun i =>
    (measurable_pi_apply (⟨u.val,u.property.1⟩ : ℝ≥0)).comp (measurable_pi_apply i)

def packPath (k : ℕ) (T : ℝ≥0) (g : Closed T → NaturalKilledProcess.Row k) :
    Closed T → NaturalKilledProcess.State k :=
  fun u => pack (g u)

theorem packPath_measurable (k : ℕ) (T : ℝ≥0) : Measurable (packPath k T) :=
  Measurable.of_eval fun u => (measurable_of_countable pack).comp (measurable_pi_apply u)

/-- The actual finite independent clock family, cropped to the same horizon. -/
def finiteWindow (R : Rates) (B : ℕ) (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ)
    (ω : NaturalIndependentPaths.Sample k) : Closed T → NaturalKilledProcess.Row k :=
  finiteCrop k T (IndependentFiniteLocality.paths R (InfiniteFlow.box B)
    (fun i => (x i : ℤ)) ω)

/-- The actual natural killed path measure restricted to safe paths in the
box and pushed to the full evaluation carrier through T. -/
def rawSafeLaw (R : Rates) (B : ℕ) (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ) :
    Measure (Closed T → NaturalKilledProcess.State k) :=
  ((cadlagLaw R x).map (crop k T)).restrict (horizonSafe (boxState B) T)

/-- A sequence in the proof-valued live chamber stays in the safe box
iff the underlying signed row stays ordered, live and below B. -/
theorem process_window_iff (R : Rates) (B : ℕ) (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ)
    (ω : NaturalIndependentPaths.Sample k) :
    (fun u : Closed T => NaturalKilledProcess.process R x u.val ω) ∈ horizonSafe (boxState B) T ↔
      ∀ u : ℝ, 0 ≤ u → u ≤ T → boxRow B (underlying R x u ω) := by
  rw [horizonSafe_iff _ (process_cadlag R x ω).isRightContinuous]
  constructor
  · intro h u hu huT
    specialize h u hu huT
    cases he : NaturalKilledProcess.process R x u ω with
    | none =>
      rw [he] at h
      exact False.elim h
    | some y =>
      have he' := ((process_eq_some_iff R x u ω y).mp he).1
      rw [he']
      rw [he] at h
      exact ⟨y.property, h⟩
  · intro h u hu huT
    have hs : ω ∈ survival R x u := by
      intro v hv hvu
      rw [max_eq_left hu] at hvu
      exact (h v hv (hvu.trans huT)).1
    have hpack : pack (underlying R x u ω) = some ⟨underlying R x u ω,(h u hu huT).1⟩ := by
      simp [pack, (h u hu huT).1]
    simp [NaturalKilledProcess.process, hs, hpack, boxState, (h u hu huT).2]

theorem crop_process_eq_pack (R : Rates) (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ)
    (ω : NaturalIndependentPaths.Sample k)
    (hs : ∀ u : ℝ, 0 ≤ u → u ≤ T → Safe (underlying R x u ω)) :
    (fun u : Closed T => NaturalKilledProcess.process R x u.val ω) =
      packPath k T (fun u : Closed T => underlying R x u.val ω) := by
  funext u
  have hu : ω ∈ survival R x u.val := by
    intro s hs0 hsu
    rw [max_eq_left u.property.1] at hsu
    exact hs s hs0 (hsu.trans u.property.2)
  simp [NaturalKilledProcess.process, hu, packPath]

/-- The finite cropped path and the actual killed cropped natural path
have equivalent safe events and literally identical states on those events. -/
theorem ae_window_path (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) (B : ℕ) (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R k,
      let X : Closed T → NaturalKilledProcess.State k := fun u => NaturalKilledProcess.process R x u.val ω
      let Y := finiteWindow R B T x ω
      (X ∈ horizonSafe (boxState B) T ↔ Y ∈ horizonSafe (boxRow B) T) ∧
      (Y ∈ horizonSafe (boxRow B) T → X = packPath k T Y) := by
  have hi (i : Fin k) : ∀ᵐ ω ∂NaturalIndependentPaths.law R k,
      NoSimultaneous R (ω i) ∧
      ((∀ u : ℝ, 0 ≤ u → u ≤ T → InfiniteFlow.flow R 0 u (x i) (ω i) ∈ InfiniteFlow.box B) ↔
        InfiniteFlow.finite R (InfiniteFlow.box B) 0 T (x i) (ω i) ∈ InfiniteFlow.box B ∧
          ∀ u : ℝ, 0 ≤ u → u ≤ T →
            InfiniteFlow.flow R 0 u (x i) (ω i) = InfiniteFlow.finite R (InfiniteFlow.box B) 0 u (x i) (ω i)) :=
    (measurePreserving_eval (fun _ : Fin k => law R) i).quasiMeasurePreserving.ae
      ((ae_noSimultaneous R).and
        (FiniteWindowCongruence.ae_flow_window_iff R hR hL hN B T T.2 (x i)))
  filter_upwards [ae_all_iff.mpr hi, ae_underlying_eq R hR hL hN x] with ω hω hunder
  dsimp only
  let Y : ℝ → NaturalKilledProcess.Row k := fun u i =>
    FiniteFlow.siteFlow R (InfiniteFlow.box B) 0 T 0 u (x i) (ω i)
  have hYrc : IsRightContinuous Y := by
    intro u
    exact continuousWithinAt_pi.mpr fun i =>
      (FiniteFlow.siteFlow_isCadlag R (InfiniteFlow.box B) 0 T 0 (x i) (ω i)).isRightContinuous u
  have hy (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) (i : Fin k) :
      Y u i = InfiniteFlow.finite R (InfiniteFlow.box B) 0 u (x i) (ω i) := by
    change FiniteFlow.siteFlow R (InfiniteFlow.box B) 0 T 0 u (x i) (ω i) = _
    rw [InfiniteFlow.siteFlow_eq_run (hω i).1 (InfiniteFlow.box B) le_rfl huT,
      InfiniteFlow.finite_eq_run (hω i).1]
  have he : (fun u : Closed T => Y u.val) = finiteWindow R B T x ω := by
    funext u i
    exact hy u.val u.property.1 u.property.2 i
  have hI (z : NaturalKilledProcess.Row k) (hz : boxRow B z) (i : Fin k) : z i ∈ InfiniteFlow.box B := by
    have h₁ := hz.1.2 i
    have h₂ := hz.2 i
    simp only [InfiniteFlow.box, Finset.mem_Icc]
    constructor <;> omega
  simp only [← he]
  rw [process_window_iff, horizonSafe_iff _ hYrc]
  have agreement (hs : ∀ u : ℝ, 0 ≤ u → u ≤ T → boxRow B (Y u)) :
      ∀ u : ℝ, 0 ≤ u → u ≤ T → underlying R x u ω = Y u := by
    intro u hu hut
    funext i
    have hend := hI _ (hs T T.2 le_rfl) i
    rw [hy T T.2 le_rfl i] at hend
    rw [hy u hu hut i, hunder u]
    exact FiniteWindowCongruence.flow_eq_of_finite_survival (hω i).1 B T T.2 (x i) hend u hu hut
  refine ⟨⟨?_,?_⟩, ?_⟩
  · intro h u hu hut
    have ha (i : Fin k) : underlying R x u ω i = Y u i := by
      have hstay : ∀ v : ℝ, 0 ≤ v → v ≤ T →
          InfiniteFlow.flow R 0 v (x i) (ω i) ∈ InfiniteFlow.box B := by
        intro v hv hvT
        have hp := hI _ (h v hv hvT) i
        rw [hunder v] at hp
        exact hp
      rw [hy u hu hut i, hunder u]
      exact ((hω i).2.mp hstay).2 u hu hut
    rw [← funext ha]
    exact h u hu hut
  · intro h u hu hut
    rw [agreement h u hu hut]
    exact h u hu hut
  · intro h
    calc
      _ = packPath k T (fun u => underlying R x u.val ω) :=
        crop_process_eq_pack R T x ω (fun u hu hut =>
          (agreement h u hu hut).symm ▸ (h u hu hut).1)
      _ = _ := congrArg (packPath k T) (funext fun u => agreement h u.val u.property.1 u.property.2)

theorem finiteWindow_measurable (R : Rates) (B : ℕ) (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ) :
    Measurable (finiteWindow R B T x) :=
  (finiteCrop_measurable k T).comp (IndependentFiniteLocality.paths_measurable R _ _)

theorem rawSafeLaw_eq_finite (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) (B : ℕ) (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ) :
    rawSafeLaw R B T x =
      (((NaturalIndependentPaths.law R k).map (finiteWindow R B T x)).restrict
        (horizonSafe (boxRow B) T)).map (packPath k T) := by
  ext A hA
  have hm : Measurable (PathSpace.pathMap _ _ : NaturalIndependentPaths.Sample k →
      PathSpace.Space (NaturalKilledProcess.State k)) :=
    PathSpace.measurable_pathMap (NaturalKilledProcess.process R x) (process_cadlag R x)
      (process_measurable R x)
  rw [rawSafeLaw, Measure.restrict_apply hA, cadlagLaw, PathSpace.processLaw,
    Measure.map_map (crop_measurable k T) hm,
    Measure.map_apply ((crop_measurable k T).comp hm)
      (hA.inter (measurableSet_horizonSafe (boxState B) T)),
    Measure.map_apply (packPath_measurable k T) hA,
    Measure.restrict_apply (hA.preimage (packPath_measurable k T)),
    Measure.map_apply (finiteWindow_measurable R B T x)
      ((hA.preimage (packPath_measurable k T)).inter (measurableSet_horizonSafe (boxRow B) T))]
  apply measure_congr
  filter_upwards [ae_window_path R hR hL hN B T x] with ω hω
  apply propext
  change (fun u : Closed T => NaturalKilledProcess.process R x u.val ω) ∈ A ∩
        horizonSafe (boxState B) T ↔
    finiteWindow R B T x ω ∈ packPath k T ⁻¹' A ∩ horizonSafe (boxRow B) T
  constructor
  · rintro ⟨ha,hs⟩
    have h := hω.1.mp hs
    refine ⟨?_,h⟩
    change packPath k T (finiteWindow R B T x ω) ∈ A
    exact hω.2 h ▸ ha
  · rintro ⟨ha,hs⟩
    exact ⟨(hω.2 hs).symm ▸ ha,hω.1.mpr hs⟩

theorem local_channelRate (R S : Rates) (hR : R.lattice = .halfLine)
    (hS : S.lattice = .halfLine) (B : ℕ) (h : LocalRates R S B)
    (z : ℤ) (hz : z ∈ InfiniteFlow.box B) (d : Direction) :
    channelRate R z d = channelRate S z d := by
  by_cases h0 : 0 ≤ z
  · let j := z.toNat
    have hj : (j : ℤ) = z := Int.toNat_of_nonneg h0
    have hB : j ≤ B := by
      exact_mod_cast (hj.trans_le (Finset.mem_Icc.mp hz).2)
    rw [← hj]
    cases d
    · simpa [channelRate, InLattice, hR, hS] using h.1 j hB
    · simpa [channelRate, InLattice, hR, hS] using h.2 j (hB.trans (Nat.le_succ _))
  · simp [channelRate, InLattice, hR, hS, h0]

/-- The actual independent natural killed law, restricted to box safety,
depends only on the box's clock rates, even on the whole closed horizon. -/
theorem rawSafeLaw_eq (R S : Rates) (hR : PositiveRates R) (hS : PositiveRates S)
    (hRL : R.lattice = .halfLine) (hSL : S.lattice = .halfLine)
    (hRN : NaturalHalfLine R) (hSN : NaturalHalfLine S) (B : ℕ) (h : LocalRates R S B)
    (T : ℝ≥0) {k : ℕ} (x : Fin k → ℕ) :
    rawSafeLaw R B T x = rawSafeLaw S B T x := by
  have he := IndependentFiniteLocality.paths_law_eq R S (InfiniteFlow.box B)
    (local_channelRate R S hRL hSL B h) (fun i => (x i : ℤ))
  have he' (W : Rates) :
      (NaturalIndependentPaths.law W k).map (finiteWindow W B T x) =
        ((NaturalIndependentPaths.law W k).map (IndependentFiniteLocality.paths W
          (InfiniteFlow.box B) (fun i => (x i : ℤ)))).map (finiteCrop k T) := by
    rw [Measure.map_map (finiteCrop_measurable k T) (IndependentFiniteLocality.paths_measurable W _ _)]
    rfl
  rw [rawSafeLaw_eq_finite R hR hRL hRN, rawSafeLaw_eq_finite S hS hSL hSN, he', he', he]

/-- Path law of the natural canonical original Doob transform after
cropping to the complete closed horizon of its terminal density. -/
def naturalLaw (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (T : ℝ≥0) (x : NaturalKilledProcess.Live (n+1)) :
    Measure (Closed T → NaturalKilledProcess.State (n+1)) :=
  (NaturalDoobHorizon.law R hL n T (liveChamber hL x)).map (crop (n+1) T)

def naturalSafeLaw (R : Rates) (hL : R.lattice = .halfLine) (n B : ℕ)
    (T : ℝ≥0) (x : NaturalKilledProcess.Live (n+1)) :
    Measure (Closed T → NaturalKilledProcess.State (n+1)) :=
  (naturalLaw R hL n T x).restrict (horizonSafe (boxState B) T)

/-- The original Doob density on the cropped path reads only its
terminal state. -/
def terminalDensity (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (T : ℝ≥0) (x : NaturalKilledProcess.Live (n+1))
    (f : Closed T → NaturalKilledProcess.State (n+1)) : ℝ≥0∞ :=
  NaturalDoobHorizon.stateDensity R hL n (liveChamber hL x) (f ⟨T,T.2,le_rfl⟩)

theorem terminalDensity_measurable (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (T : ℝ≥0) (x : NaturalKilledProcess.Live (n+1)) :
    Measurable (terminalDensity R hL n T x) :=
  (measurable_of_countable _).comp (measurable_pi_apply _)

theorem naturalSafeLaw_eq_withDensity (R : Rates) (hL : R.lattice = .halfLine) (n B : ℕ)
    (T : ℝ≥0) (x : NaturalKilledProcess.Live (n+1)) :
    naturalSafeLaw R hL n B T x =
      (rawSafeLaw R B T (fun i => (x.val i).toNat)).withDensity
        (terminalDensity R hL n T x) := by
  let ρ := cadlagLaw R (UnboundedKilledPaths.chamberNaturals (liveChamber (R := R) hL x))
  have he : (NaturalDoobHorizon.law R hL n T (liveChamber hL x)).map (crop (n+1) T) =
      (ρ.map (crop (n+1) T)).withDensity (terminalDensity R hL n T x) := by
    ext A hA
    rw [Measure.map_apply (crop_measurable (n+1) T) hA, NaturalDoobHorizon.law,
      withDensity_apply _ (hA.preimage (crop_measurable (n+1) T)), withDensity_apply _ hA,
      Measure.restrict_map (crop_measurable (n+1) T) hA]
    exact (lintegral_map (terminalDensity_measurable R hL n T x) (crop_measurable (n+1) T)).symm
  rw [naturalSafeLaw, naturalLaw, he, restrict_withDensity (measurableSet_horizonSafe _ _)]
  rfl

private theorem cast_liveChamber (R S : Rates) (hR : R.lattice = .halfLine)
    (hS : S.lattice = .halfLine) {k : ℕ} (x : NaturalKilledProcess.Live k) :
    cast (congrArg (fun L => Chamber L k) (hR.trans hS.symm)) (liveChamber hR x) =
      liveChamber hS x := by
  cases R with
  | mk L b d =>
    cases S with
    | mk L' b' d' =>
      cases hR
      cases hS
      rfl

/-- Canonical harmonic weights at fixed live rows are local in the box
containing that row. -/
theorem originalHarmonic_eq (R S : Rates) (hR : R.lattice = .halfLine) (hS : S.lattice = .halfLine)
    (n B : ℕ) (h : LocalRates R S B) (x : NaturalKilledProcess.Live (n+1))
    (hx : ∀ i, x.val i ≤ (B : ℤ)) :
    RecursiveHarmonic.original R hR n (liveChamber hR x) =
      RecursiveHarmonic.original S hS n (liveChamber hS x) := by
  have he := AlternatingGibbsHorizonLocality.original_eq_local R S hR hS B h.1
    (fun j hj => h.2 j (hj.trans (Nat.le_succ _))) n (liveChamber hR x) hx
  rwa [cast_liveChamber R S hR hS] at he

/-- Locality of both the actual independent killed histories and the
terminal canonical density gives complete closed-horizon tilted-law locality. -/
theorem naturalSafeLaw_eq (R S : Rates) (hR : PositiveRates R) (hS : PositiveRates S)
    (hRL : R.lattice = .halfLine) (hSL : S.lattice = .halfLine)
    (hRN : NaturalHalfLine R) (hSN : NaturalHalfLine S) (n B : ℕ) (h : LocalRates R S B)
    (T : ℝ≥0) (x : NaturalKilledProcess.Live (n+1)) (hx : ∀ i, x.val i ≤ (B : ℤ)) :
    naturalSafeLaw R hRL n B T x = naturalSafeLaw S hSL n B T x := by
  rw [naturalSafeLaw_eq_withDensity, naturalSafeLaw_eq_withDensity,
    rawSafeLaw_eq R S hR hS hRL hSL hRN hSN B h]
  apply withDensity_congr_ae
  change _ =ᵐ[((cadlagLaw S (fun i => (x.val i).toNat)).map (crop (n+1) T)).restrict
    (horizonSafe (boxState B) T)] _
  filter_upwards [ae_restrict_mem (measurableSet_horizonSafe _ _)] with f hf
  change f ∈ horizonSafe (boxState B) T at hf
  have hy := hf.1
  cases he : f ⟨T,T.2,le_rfl⟩ with
  | none => simp [terminalDensity, he, NaturalDoobHorizon.stateDensity]
  | some y =>
    rw [he] at hy
    simp only [terminalDensity, he, NaturalDoobHorizon.stateDensity]
    rw [originalHarmonic_eq R S hRL hSL n B h x hx,
      originalHarmonic_eq R S hRL hSL n B h y hy]


private theorem singleton_restrict_eq_ordered {α W : Type*} {T : ℝ≥0}
    {I : Finset (Closed T)} {m : ℕ} (e : Fin (m+1) ≃o I) (v : I → α)
    (G : W → Closed T → α) :
    (I.restrict ∘ G) ⁻¹' {v} = {ω | (fun j => G ω (e j).val) = v ∘ e} := by
  ext ω
  change (fun u : I => G ω u.val) = v ↔ (fun j => G ω (e j).val) = v ∘ e
  constructor
  · intro h
    funext j
    exact congrFun h (e j)
  · intro h
    funext u
    obtain ⟨j,rfl⟩ := e.surjective u
    exact congrFun h j

private theorem singleton_restrict_empty {α W : Type*} {T : ℝ≥0}
    {I : Finset (Closed T)} (hI : ¬ I.Nonempty) (v : I → α)
    (G : W → Closed T → α) : (I.restrict ∘ G) ⁻¹' {v} = univ := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
  funext i
  exact False.elim (hI ⟨i.val,i.property⟩)

/-- Equality of the probability measures on a closed-horizon evaluation
space follows from ordered finite observations of the actual random paths. -/
private theorem cropLaw_eq_of_ordered_fdd
    {α Ω Ξ : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : ℝ≥0) (X : Ω → Closed T → α) (Y : Ξ → Closed T → α)
    (hX : Measurable X) (hY : Measurable Y)
    (he : ∀ m (times : Fin (m+1) → Closed T), Monotone times →
      ∀ a : Fin (m+1) → α,
        μ {ω | (fun j => X ω (times j)) = a} =
          ν {η | (fun j => Y η (times j)) = a}) :
    μ.map X = ν.map Y := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  apply ext_of_generate_finite (measurableCylinders (fun _ : Closed T => α))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro C hC
    obtain ⟨I,D,hD,rfl⟩ := (mem_measurableCylinders C).mp hC
    rw [MeasureTheory.cylinder, ← Measure.map_apply (Finset.measurable_restrict _) hD,
      ← Measure.map_apply (Finset.measurable_restrict _) hD]
    congr 1
    rw [Measure.map_map (Finset.measurable_restrict I) hX,
      Measure.map_map (Finset.measurable_restrict I) hY]
    apply Measure.ext_of_singleton
    intro v
    have hxI := (Finset.measurable_restrict I).comp hX
    have hyI := (Finset.measurable_restrict I).comp hY
    rw [Measure.map_apply hxI (measurableSet_singleton v),
      Measure.map_apply hyI (measurableSet_singleton v)]
    by_cases hI : I.Nonempty
    · obtain ⟨m,hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
      let e : Fin (m+1) ≃o I := I.orderIsoOfFin hcard
      let times : Fin (m+1) → Closed T := fun j => (e j).val
      have hmono : Monotone times := fun i j hij => e.monotone hij
      rw [singleton_restrict_eq_ordered e v X, singleton_restrict_eq_ordered e v Y]
      exact he m times hmono (v ∘ e)
    · rw [singleton_restrict_empty hI v X, singleton_restrict_empty hI v Y, measure_univ, measure_univ]
  · exact measure_univ.trans measure_univ.symm

/-- The bounded actual Doob skeleton projected to the common optional
live-row carrier. Every bounded Doob value is live. -/
def boundedCrop (E : BoundedPaths.Environment) (n : ℕ) (T : ℝ≥0)
    (ω : DoobPaths.Sample E n) : Closed T → NaturalKilledProcess.State (n+1) :=
  fun u => some (chamberLive E.halfLine (DoobPaths.process u.val ω))

theorem boundedCrop_measurable (E : BoundedPaths.Environment) (n : ℕ) (T : ℝ≥0) :
    Measurable (boundedCrop E n T) :=
  Measurable.of_eval fun u => (measurable_of_countable
    (fun z : Chamber E.rates.lattice (n+1) => some (chamberLive E.halfLine z))).comp
      (DoobPaths.process_measurable E n u.val)

/-- The bounded canonical Doob path and the terminal tilt for the same
bounded rates agree on the full evaluation law over the closed horizon. -/
theorem boundedLaw_eq_naturalLaw (E : BoundedPaths.Environment) (n : ℕ)
    (T : ℝ≥0) (x : NaturalKilledProcess.Live (n+1)) :
    (DoobPaths.pathLaw E false n (liveChamber E.halfLine x)).map (boundedCrop E n T) =
      naturalLaw E.rates E.halfLine n T x := by
  unfold naturalLaw
  let z := liveChamber (R := E.rates) E.halfLine x
  let : IsProbabilityMeasure (NaturalDoobHorizon.law E.rates E.halfLine n T z) :=
    NaturalDoobHorizon.law_probability E.rates E.positive E.halfLine E.naturalHalfLine n T T.2 z
  apply cropLaw_eq_of_ordered_fdd _ _ T _ _ (boundedCrop_measurable E n T) (crop_measurable (n+1) T)
  intro m times hmono a
  let ts : Fin (m+1) → ℝ≥0 := fun j => ⟨(times j).val,(times j).property.1⟩
  have hts : Monotone ts := fun i j hij => hmono hij
  by_cases ha : ∀ j, a j ≠ none
  · have hchoose (j : Fin (m+1)) : ∃ b : Chamber E.rates.lattice (n+1),
        a j = some (chamberLive E.halfLine b) := by
      cases he : a j with
      | none => exact False.elim (ha j he)
      | some y => exact ⟨liveChamber E.halfLine y, by simp only [chamberLive_liveChamber]⟩
    choose b hb using hchoose
    have hset₁ :
        {ω : DoobPaths.Sample E n | (fun j => boundedCrop E n T ω (times j)) = a} =
          {ω | (fun j => DoobPaths.process (ts j) ω) = b} := by
      ext ω
      simp only [mem_ofPred_eq, funext_iff, boundedCrop]
      constructor
      · intro h j
        apply chamberLive_injective E.halfLine (n+1)
        exact Option.some.inj ((h j).trans (hb j))
      · intro h j
        exact (congrArg (fun y => some (chamberLive E.halfLine y)) (h j)).trans (hb j).symm
    have hset₂ :
        {f : NaturalDoobHorizon.Sample n | (fun j => crop (n+1) T f (times j)) = a} =
          NaturalDoobHorizon.cylinder E.halfLine ts b := by
      ext f
      simp only [mem_ofPred_eq, funext_iff, crop, NaturalDoobHorizon.cylinder]
      constructor
      · intro h j
        exact (h j).trans (hb j)
      · intro h j
        exact (h j).trans (hb j).symm
    rw [hset₁, hset₂, DoobPaths.pathLaw_fdd E false n z ts hts b,
      NaturalDoobHorizon.law_fdd_live E.rates E.positive E.halfLine E.naturalHalfLine
        z ts hts b T (times (Fin.last m)).property.2]
    rfl
  · obtain ⟨j,hj⟩ := not_forall.mp ha
    have hn := not_not.mp hj
    have hset₁ :
        {ω : DoobPaths.Sample E n | (fun i => boundedCrop E n T ω (times i)) = a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have h := (congrFun hω j).trans hn
      change some (chamberLive E.halfLine (DoobPaths.process (times j).val ω)) = none at h
      simp at h
    rw [hset₁, measure_empty]
    symm
    rw [← show NaturalDoobHorizon.law E.rates E.halfLine n T z
      (∅ : Set (NaturalDoobHorizon.Sample n)) = 0 from measure_empty]
    apply measure_congr
    filter_upwards [NaturalDoobHorizon.ae_horizonLive E.rates E.halfLine n T T.2 z] with f hf
    apply propext
    simp only [mem_empty_iff_false, iff_false]
    intro ha
    exact hf _ (times j).property.1 (times j).property.2 ((congrFun ha j).trans hn)

/-- Actual bounded original canonical Doob measure in box B through time T,
on the same closed-horizon carrier as the natural tilted law. -/
def boundedSafeLaw (E : BoundedPaths.Environment) (n B : ℕ) (T : ℝ≥0)
    (x : NaturalKilledProcess.Live (n+1)) :
    Measure (Closed T → NaturalKilledProcess.State (n+1)) :=
  ((DoobPaths.pathLaw E false n (liveChamber E.halfLine x)).map (boundedCrop E n T)).restrict
    (horizonSafe (boxState B) T)

theorem naturalSafeLaw_eq_boundedSafeLaw (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (E : BoundedPaths.Environment)
    (n B : ℕ) (h : LocalRates R E.rates B) (T : ℝ≥0)
    (x : NaturalKilledProcess.Live (n+1)) (hx : ∀ i, x.val i ≤ (B : ℤ)) :
    naturalSafeLaw R hL n B T x = boundedSafeLaw E n B T x := by
  rw [naturalSafeLaw_eq R E.rates hR E.positive hL E.halfLine hN E.naturalHalfLine n B h T x hx,
    boundedSafeLaw, boundedLaw_eq_naturalLaw]
  rfl


/-- The entire surviving natural probability is a literal all-real-time
box event under the original canonical tilted measure. -/
theorem naturalSafeLaw_univ (R : Rates) (hL : R.lattice = .halfLine) (n B : ℕ) (T : ℝ≥0)
    (x : NaturalKilledProcess.Live (n+1)) :
    naturalSafeLaw R hL n B T x univ =
      NaturalDoobHorizon.law R hL n T (liveChamber hL x)
        {f | ∀ u : ℝ, 0 ≤ u → u ≤ T → boxState B (PathSpace.eval u f)} := by
  rw [naturalSafeLaw, Measure.restrict_apply_univ, naturalLaw,
    Measure.map_apply (crop_measurable (n+1) T) (measurableSet_horizonSafe _ _)]
  congr 1
  ext f
  exact horizonSafe_iff f.val f.property.isRightContinuous (boxState B) T

/-- The total safe restricted mass of the bounded measure is the literal
all-time event that every top particle remains below B. -/
theorem boundedSafeLaw_univ (E : BoundedPaths.Environment) (n B : ℕ) (T : ℝ≥0)
    (x : NaturalKilledProcess.Live (n+1)) :
    boundedSafeLaw E n B T x univ =
      DoobPaths.pathLaw E false n (liveChamber E.halfLine x)
        {ω | ∀ u : ℝ, 0 ≤ u → u ≤ T → ∀ i, ((DoobPaths.process u ω).val i).val ≤ (B : ℤ)} := by
  rw [boundedSafeLaw, Measure.restrict_apply_univ,
    Measure.map_apply (boundedCrop_measurable E n T) (measurableSet_horizonSafe _ _)]
  congr 1
  ext ω
  let g : Chamber E.rates.lattice (n+1) → NaturalKilledProcess.State (n+1) :=
    fun z => some (chamberLive E.halfLine z)
  let f : ℝ → NaturalKilledProcess.State (n+1) := fun u => g (DoobPaths.process u ω)
  have hg : Continuous g := continuous_of_discreteTopology
  have hf : IsRightContinuous f := fun u =>
    hg.continuousAt.comp_continuousWithinAt ((DoobPaths.process_cadlag ω).isRightContinuous u)
  exact horizonSafe_iff f hf (boxState B) T

theorem box_survival_eq_bounded (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (E : BoundedPaths.Environment)
    (n B : ℕ) (h : LocalRates R E.rates B) (T : ℝ≥0)
    (x : NaturalKilledProcess.Live (n+1)) (hx : ∀ i, x.val i ≤ (B : ℤ)) :
    NaturalDoobHorizon.law R hL n T (liveChamber hL x)
        {f | ∀ u : ℝ, 0 ≤ u → u ≤ T → boxState B (PathSpace.eval u f)} =
      DoobPaths.pathLaw E false n (liveChamber E.halfLine x)
        {ω | ∀ u : ℝ, 0 ≤ u → u ≤ T → ∀ i, ((DoobPaths.process u ω).val i).val ≤ (B : ℤ)} := by
  rw [← naturalSafeLaw_univ, ← boundedSafeLaw_univ,
    naturalSafeLaw_eq_boundedSafeLaw R hR hL hN E n B h T x hx]

end KM.NaturalOriginalDoobLocality
