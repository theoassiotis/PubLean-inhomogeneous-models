module

public import KM.Graphical.BlockFlowProbabilityBackwardAtoms

/-! Equality in law of the entire finite spatial endpoint vector of a
backward cut and the opposite direct shared-clock flow. Orthants recover
the whole law, including coalesced and half-line cemetery endpoints. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped NNReal ENNReal
namespace KM.Graphical.DualInfimumRegularity
open InfiniteFlow NaturalProperFlow BlockKernels BlockFlowProbability

private def orthant {n : ℕ} (upper : Bool) (x : Fin n → ℤ) : Set (Fin n → ℤ) :=
  if upper then Ici x else Iic x

private theorem orthant_measurable {n : ℕ} (upper : Bool) (x : Fin n → ℤ) :
    MeasurableSet (orthant upper x) := (Set.to_countable _).measurableSet

private theorem singleton_eq_orthant_diff {n : ℕ} (upper : Bool) (x : Fin n → ℤ) :
    {x} = orthant upper x \ ⋃ i, orthant upper (Function.update x i (x i + if upper then 1 else -1)) := by
  ext z
  simp only [mem_singleton_iff, Set.mem_sdiff, mem_iUnion, not_exists]
  cases upper
  · change z = x ↔ z ≤ x ∧ ∀ i, ¬ z ≤ Function.update x i (x i + -1)
    constructor
    · intro he
      subst z
      refine ⟨le_rfl,fun i hi => ?_⟩
      have h := hi i
      rw [Function.update_self] at h
      change x i ≤ x i + -1 at h
      omega
    · rintro ⟨hz,hn⟩
      apply le_antisymm hz
      intro i
      by_contra h
      change ¬ x i ≤ z i at h
      apply hn i
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change z i ≤ x i + -1
        omega
      · rw [Function.update_of_ne hj]
        exact hz j
  · change z = x ↔ x ≤ z ∧ ∀ i, ¬ Function.update x i (x i + 1) ≤ z
    constructor
    · intro he
      subst z
      refine ⟨le_rfl,fun i hi => ?_⟩
      have h := hi i
      rw [Function.update_self] at h
      change x i + 1 ≤ x i at h
      omega
    · rintro ⟨hz,hn⟩
      apply le_antisymm _ hz
      intro i
      by_contra h
      change ¬ z i ≤ x i at h
      apply hn i
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change x i + 1 ≤ z i
        omega
      · rw [Function.update_of_ne hj]
        exact hz j

private theorem ext_orthant {n : ℕ} (upper : Bool) (μ ν : Measure (Fin n → ℤ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, μ (orthant upper x) = ν (orthant upper x)) : μ = ν := by
  let C := range (orthant (n := n) upper)
  have hC : IsPiSystem C := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    cases upper
    · exact ⟨x ⊓ y, Set.Iic_inter_Iic.symm⟩
    · exact ⟨x ⊔ y, Set.Ici_inter_Ici.symm⟩
  have hm : (inferInstance : MeasurableSpace (Fin n → ℤ)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · intro A _
      have hs (x : Fin n → ℤ) : @MeasurableSet _ (MeasurableSpace.generateFrom C) {x} := by
        rw [singleton_eq_orthant_diff upper x]
        have ho (y : Fin n → ℤ) : @MeasurableSet _ (MeasurableSpace.generateFrom C) (orthant upper y) :=
          MeasurableSpace.measurableSet_generateFrom (mem_range_self y)
        exact MeasurableSet.diff (ho x) (MeasurableSet.iUnion fun i =>
          ho (Function.update x i (x i + if upper then 1 else -1)))
      have hA : A = ⋃ a : A, {(a : Fin n → ℤ)} := by ext z; simp
      rw [hA]
      exact MeasurableSet.iUnion fun a => hs a.val
    · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨x,rfl⟩; exact orthant_measurable upper x)
  exact ext_of_generate_finite C hm hC (by rintro _ ⟨x,rfl⟩; exact h x)
    (measure_univ.trans measure_univ.symm)

private def prefixMax {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : ℤ :=
  (Finset.Iic i).sup' ⟨i, Finset.mem_Iic.mpr le_rfl⟩ z

private theorem le_prefixMax {n : ℕ} (z : Fin n → ℤ) {i j : Fin n} (h : i ≤ j) :
    z i ≤ prefixMax z j := Finset.le_sup' z (Finset.mem_Iic.mpr h)

private theorem prefixMax_mono {n : ℕ} (z : Fin n → ℤ) : Monotone (prefixMax z) := by
  intro _i j hij
  exact Finset.sup'_le _ _ fun k hk => le_prefixMax z ((Finset.mem_Iic.mp hk).trans hij)

private theorem prefixMax_le_iff {n : ℕ} (z f : Fin n → ℤ) (hf : Monotone f) :
    (∀ i, z i ≤ f i) ↔ ∀ i, prefixMax z i ≤ f i :=
  ⟨fun h _i => Finset.sup'_le _ _ fun j hj => (h j).trans (hf (Finset.mem_Iic.mp hj)),
    fun h i => (le_prefixMax z le_rfl).trans (h i)⟩

private def suffixMin {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : ℤ :=
  (Finset.Ici i).inf' ⟨i, Finset.mem_Ici.mpr le_rfl⟩ z

private theorem suffixMin_le {n : ℕ} (z : Fin n → ℤ) {i j : Fin n} (h : i ≤ j) :
    suffixMin z i ≤ z j := Finset.inf'_le z (Finset.mem_Ici.mpr h)

private theorem suffixMin_mono {n : ℕ} (z : Fin n → ℤ) : Monotone (suffixMin z) := by
  intro i _j hij
  exact Finset.le_inf' _ _ fun k hk => suffixMin_le z (hij.trans (Finset.mem_Ici.mp hk))

private theorem le_suffixMin_iff {n : ℕ} (z f : Fin n → ℤ) (hf : Monotone f) :
    (∀ i, f i ≤ z i) ↔ ∀ i, f i ≤ suffixMin z i :=
  ⟨fun h _i => Finset.le_inf' _ _ fun j hj => (hf (Finset.mem_Ici.mp hj)).trans (h j),
    fun h i => (h i).trans (suffixMin_le z le_rfl)⟩

private theorem upBackward_ordered_upper (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y' : Chamber R.lattice n) (z : Fin n → ℤ) (hz : Monotone z) :
    law R {ω | ∀ i, z i ≤ DualInfiniteFlow.dualFlow R 0 t (rowInt y' i) ω} =
      law (dualRates R) {ω | ∀ i, z i ≤ flow (dualRates R) 0 t (rowInt y' i) ω} := by
  by_cases hL : R.lattice = .halfLine
  · let I := (Finset.univ : Finset (Fin n)).filter (fun i => 0 ≤ z i)
    let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    let y₀ : Chamber R.lattice I.card :=
      ⟨fun j => y'.val (e j).val, fun j k hjk => y'.property (e.strictMono hjk)⟩
    have hz₀ (j : Fin I.card) : InLattice R.lattice (z (e j).val) :=
      Or.inr (Finset.mem_filter.mp (e j).property).2
    have hm {f : Fin n → ℤ} (hf : ∀ i, -1 ≤ f i) :
        (∀ i, z i ≤ f i) ↔ ∀ j : Fin I.card, z (e j).val ≤ f (e j).val := by
      refine ⟨fun h j => h (e j).val,fun h i => ?_⟩
      by_cases hi : 0 ≤ z i
      · obtain ⟨j,hj⟩ := e.surjective ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
        have hidx : (e j).val = i := congrArg Subtype.val hj
        simpa only [hidx] using h j
      · exact le_trans (by omega : z i ≤ -1) (hf i)
    have h₁ : {ω | ∀ i, z i ≤ DualInfiniteFlow.dualFlow R 0 t (rowInt y' i) ω} =ᵐ[law R]
        {ω | ∀ j, z (e j).val ≤ DualInfiniteFlow.dualFlow R 0 t (rowInt y₀ j) ω} := by
      filter_upwards [ae_admissible_properGood R hA] with ω hg
      apply propext
      exact hm fun i => NaturalInverseCut.dualFlow_ge_cemetery hg hL 0 t le_rfl t.2
        ((by norm_num : (-1 : ℤ) ≤ 0).trans
          (show 0 ≤ rowInt y' i from (y'.val i).property.resolve_left (by rw [hL]; decide)))
    have h₂ : {ω | ∀ i, z i ≤ flow (dualRates R) 0 t (rowInt y' i) ω} =ᵐ[law (dualRates R)]
        {ω | ∀ j, z (e j).val ≤ flow (dualRates R) 0 t (rowInt y₀ j) ω} := by
      filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
      apply propext
      exact hm fun i => by
        have hrow : -1 ≤ rowInt y' i := (by norm_num : (-1 : ℤ) ≤ 0).trans
          (show 0 ≤ rowInt y' i from (y'.val i).property.resolve_left (by rw [hL]; decide))
        have he := NaturalNonnegativeFlow.flow_monotone hg.1 0 le_rfl t hrow
        change flow (dualRates R) 0 t (-1) ω ≤ flow (dualRates R) 0 t (rowInt y' i) ω at he
        rw [NaturalNonnegativeFlow.flow_negative_fixed (dualRates R) hL ω 0 t (-1) (by norm_num)] at he
        exact he
    rw [measure_congr h₁, measure_congr h₂]
    exact upBackward_upper R hA t y₀ _ (fun j k hjk => hz (e.monotone hjk)) hz₀
  · have hB : R.lattice = .bilateral := by
      cases he : R.lattice
      · exact (hL he).elim
      · rfl
    exact upBackward_upper R hA t y' z hz (fun _ => Or.inl hB)

/-- The backward SUP and the direct dual have equal full joint spatial
endpoint laws for every finite ordered live input row. -/
theorem upBackward_spatialLaw_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y' : Chamber R.lattice n) :
    (law R).map (fun ω i => DualInfiniteFlow.dualFlow R 0 t (rowInt y' i) ω) =
      (law (dualRates R)).map (fun ω i => flow (dualRates R) 0 t (rowInt y' i) ω) := by
  let X := fun ω i => DualInfiniteFlow.dualFlow R 0 t (rowInt y' i) ω
  let Y := fun ω i => flow (dualRates R) 0 t (rowInt y' i) ω
  have hX : Measurable X :=
    Measurable.of_eval fun i => DualInfiniteFlow.dualFlow_measurable R 0 t (rowInt y' i)
  have hY : Measurable Y := Measurable.of_eval fun i => flow_measurable (dualRates R) 0 t (rowInt y' i)
  let : IsProbabilityMeasure ((law R).map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((law (dualRates R)).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  apply ext_orthant true ((law R).map X) ((law (dualRates R)).map Y)
  intro z
  rw [Measure.map_apply hX (orthant_measurable true z), Measure.map_apply hY (orthant_measurable true z)]
  change law R {ω | ∀ i, z i ≤ X ω i} = law (dualRates R) {ω | ∀ i, z i ≤ Y ω i}
  have h₁ : {ω | ∀ i, z i ≤ X ω i} =ᵐ[law R] {ω | ∀ i, prefixMax z i ≤ X ω i} := by
    filter_upwards [ae_admissible_properGood R hA] with ω hg
    exact propext (prefixMax_le_iff z (X ω)
      ((NaturalInverseCut.dualFlow_monotone hg 0 t le_rfl t.2).comp y'.property.monotone))
  have h₂ : {ω | ∀ i, z i ≤ Y ω i} =ᵐ[law (dualRates R)] {ω | ∀ i, prefixMax z i ≤ Y ω i} := by
    filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    exact propext (prefixMax_le_iff z (Y ω)
      ((NaturalNonnegativeFlow.flow_monotone hg.1 0 le_rfl t).comp y'.property.monotone))
  rw [measure_congr h₁, measure_congr h₂]
  exact upBackward_ordered_upper R hA t y' _ (prefixMax_mono z)

/-- The backward INF and the direct original have equal full joint spatial
endpoint laws for every finite ordered live input row. -/
theorem sameBackward_spatialLaw_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y' : Chamber R.lattice n) :
    (law (dualRates R)).map (fun ω i => DualInfimumInverse.backward R 0 t (rowInt y' i) ω) =
      (law R).map (fun ω i => flow R 0 t (rowInt y' i) ω) := by
  let X := fun ω i => DualInfimumInverse.backward R 0 t (rowInt y' i) ω
  let Y := fun ω i => flow R 0 t (rowInt y' i) ω
  have hX : Measurable X :=
    Measurable.of_eval fun i => DualInfimumInverse.backward_measurable R 0 t (rowInt y' i)
  have hY : Measurable Y := Measurable.of_eval fun i => flow_measurable R 0 t (rowInt y' i)
  let : IsProbabilityMeasure ((law (dualRates R)).map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((law R).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  apply ext_orthant false ((law (dualRates R)).map X) ((law R).map Y)
  intro z
  rw [Measure.map_apply hX (orthant_measurable false z), Measure.map_apply hY (orthant_measurable false z)]
  change law (dualRates R) {ω | ∀ i, X ω i ≤ z i} = law R {ω | ∀ i, Y ω i ≤ z i}
  have h₁ : {ω | ∀ i, X ω i ≤ z i} =ᵐ[law (dualRates R)] {ω | ∀ i, X ω i ≤ suffixMin z i} := by
    filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    exact propext (le_suffixMin_iff z (X ω)
      ((DualInfimumInverse.backward_monotone hg 0 t le_rfl t.2).comp y'.property.monotone))
  have h₂ : {ω | ∀ i, Y ω i ≤ z i} =ᵐ[law R] {ω | ∀ i, Y ω i ≤ suffixMin z i} := by
    filter_upwards [ae_admissible_properGood R hA] with ω hg
    exact propext (le_suffixMin_iff z (Y ω)
      ((NaturalNonnegativeFlow.flow_monotone hg.1 0 le_rfl t).comp y'.property.monotone))
  rw [measure_congr h₁, measure_congr h₂]
  exact sameBackward_lower R hA t y' _ (suffixMin_mono z)

private theorem sup_negative_fixed (R : Rates) (hR : PositiveRates R) {ω : Sample}
    (hg : ProperGood R ω) (hL : R.lattice = .halfLine) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {y : ℤ} (hy : y < 0) :
    DualInfiniteFlow.dualFlow R s t y ω = y := by
  let x := DualInfiniteFlow.dualFlow R s t y ω
  have he := NaturalInverseCut.order_dualFlow hg s t hs hst
  apply le_antisymm
  · have hx : flow R s t x ω ≤ y := (he x y).mpr le_rfl
    by_cases hx0 : x < 0
    · simpa only [NaturalNonnegativeFlow.flow_negative_fixed R hL ω s t x hx0] using hx
    · have hn := NaturalNonnegativeFlow.flow_nonneg hg.1 hR hL s hs t x (le_of_not_gt hx0)
      omega
  · apply (he y y).mp
    rw [NaturalNonnegativeFlow.flow_negative_fixed R hL ω s t y hy]

private theorem map_integer_profile_of_live (R : Rates) (μ ν : Measure Sample)
    (X Y : ℤ → Sample → ℤ) (hmX : ∀ y, Measurable (X y)) (hmY : ∀ y, Measurable (Y y))
    (hX : ∀ y, ¬ InLattice R.lattice y → ∀ᵐ ω ∂μ, X y ω = y)
    (hY : ∀ y, ¬ InLattice R.lattice y → ∀ᵐ ω ∂ν, Y y ω = y)
    (h : ∀ {k}, ∀ z : Chamber R.lattice k,
      μ.map (fun ω i => X (rowInt z i) ω) = ν.map (fun ω i => Y (rowInt z i) ω))
    {n : ℕ} (y : Fin n → ℤ) :
    μ.map (fun ω i => X (y i) ω) = ν.map (fun ω i => Y (y i) ω) := by
  let L := ((Finset.univ : Finset (Fin n)).image y).filter (InLattice R.lattice)
  let e : Fin L.card ≃o L := L.orderIsoOfFin rfl
  let z : Chamber R.lattice L.card := ⟨fun i => ⟨(e i).val, (Finset.mem_filter.mp (e i).property).2⟩,
    fun i j hij => e.strictMono hij⟩
  let D (v : Fin L.card → ℤ) (i : Fin n) : ℤ :=
    if hi : y i ∈ L then v (e.symm ⟨y i,hi⟩) else y i
  have hD : Measurable D := measurable_of_countable D
  have hmem (i : Fin n) : y i ∈ L ↔ InLattice R.lattice (y i) := by
    simp only [L, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact and_iff_right ⟨i,rfl⟩
  have hi (i : Fin n) (hi : y i ∈ L) : rowInt z (e.symm ⟨y i,hi⟩) = y i := by
    change (e (e.symm ⟨y i,hi⟩)).val = y i
    rw [e.apply_symm_apply]
  have lift_eq (W : ℤ → Sample → ℤ) (ρ : Measure Sample)
      (hW : ∀ y, ¬ InLattice R.lattice y → ∀ᵐ ω ∂ρ, W y ω = y) :
      (fun ω i => W (y i) ω) =ᵐ[ρ] D ∘ (fun ω i => W (rowInt z i) ω) := by
    have hf (i : Fin n) : ∀ᵐ ω ∂ρ, ¬ InLattice R.lattice (y i) → W (y i) ω = y i := by
      by_cases hy : InLattice R.lattice (y i)
      · exact ae_of_all _ fun _ h => (h hy).elim
      · exact (hW (y i) hy).mono fun _ h _ => h
    filter_upwards [ae_all_iff.mpr hf] with ω hω
    funext i
    change W (y i) ω = D (fun j => W (rowInt z j) ω) i
    dsimp only [D]
    by_cases hy : y i ∈ L
    · rw [dite_eq_left hy, hi i hy]
    · rw [dite_eq_right hy]
      exact hω i (mt (hmem i).mpr hy)
  rw [Measure.map_congr (lift_eq X μ hX), Measure.map_congr (lift_eq Y ν hY),
    ← Measure.map_map hD (Measurable.of_eval fun i => hmX (rowInt z i)),
    ← Measure.map_map hD (Measurable.of_eval fun i => hmY (rowInt z i)), h z]

/-- Arbitrary finite signed and repeated starting labels. On the half-line
the signed extension leaves negative inputs, including the cemetery, fixed. -/
theorem upBackward_spatialLaw_finite_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y : Fin n → ℤ) :
    (law R).map (fun ω i => DualInfiniteFlow.dualFlow R 0 t (y i) ω) =
      (law (dualRates R)).map (fun ω i => flow (dualRates R) 0 t (y i) ω) := by
  apply map_integer_profile_of_live R (law R) (law (dualRates R))
    (DualInfiniteFlow.dualFlow R 0 t) (flow (dualRates R) 0 t)
    (DualInfiniteFlow.dualFlow_measurable R 0 t) (flow_measurable (dualRates R) 0 t) ?_ ?_
    (fun z => upBackward_spatialLaw_zero R hA t z) y
  · intro x hx
    have hL : R.lattice = .halfLine := by
      cases he : R.lattice
      · rfl
      · exact (hx (Or.inl he)).elim
    filter_upwards [ae_admissible_properGood R hA] with ω hg
    exact sup_negative_fixed R hA.1 hg hL le_rfl t.2 (lt_of_not_ge fun h => hx (Or.inr h))
  · intro x hx
    have hL : R.lattice = .halfLine := by
      cases he : R.lattice
      · rfl
      · exact (hx (Or.inl he)).elim
    exact ae_of_all _ fun ω => NaturalNonnegativeFlow.flow_negative_fixed (dualRates R) hL ω 0 t x
      (lt_of_not_ge fun h => hx (Or.inr h))

/-- All signed, repeated, and unordered starting labels for the infimum
inverse and the original direct flow. -/
theorem sameBackward_spatialLaw_finite_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (y : Fin n → ℤ) :
    (law (dualRates R)).map (fun ω i => DualInfimumInverse.backward R 0 t (y i) ω) =
      (law R).map (fun ω i => flow R 0 t (y i) ω) := by
  apply map_integer_profile_of_live R (law (dualRates R)) (law R)
    (DualInfimumInverse.backward R 0 t) (flow R 0 t)
    (DualInfimumInverse.backward_measurable R 0 t) (flow_measurable R 0 t) ?_ ?_
    (fun z => sameBackward_spatialLaw_zero R hA t z) y
  · intro x hx
    have hL : R.lattice = .halfLine := by
      cases he : R.lattice
      · rfl
      · exact (hx (Or.inl he)).elim
    filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
    exact DualInfimumInverse.backward_negative_fixed hg hL 0 t le_rfl t.2
      (lt_of_not_ge fun h => hx (Or.inr h))
  · intro x hx
    have hL : R.lattice = .halfLine := by
      cases he : R.lattice
      · rfl
      · exact (hx (Or.inl he)).elim
    exact ae_of_all _ fun ω => NaturalNonnegativeFlow.flow_negative_fixed R hL ω 0 t x
      (lt_of_not_ge fun h => hx (Or.inr h))

private theorem map_field_eq_of_finite (μ ν : Measure Sample) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (X Y : Sample → ℤ → ℤ) (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ {n}, ∀ y : Fin n → ℤ, μ.map (fun ω i => X ω (y i)) = ν.map (fun ω i => Y ω (y i))) :
    μ.map X = ν.map Y := by
  let U := μ.map X
  let V := ν.map Y
  let : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hfinite (I : Finset ℤ) : U.map I.restrict = V.map I.restrict := by
    let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    let D (v : Fin I.card → ℤ) (i : I) : ℤ := v (e.symm i)
    have hD : Measurable D := measurable_of_countable D
    let eval (Z : Sample → ℤ → ℤ) (ω : Sample) (i : Fin I.card) : ℤ := Z ω (e i).val
    have hmap (Z : Sample → ℤ → ℤ) (hZ : Measurable Z) (ρ : Measure Sample) :
        (ρ.map Z).map I.restrict = (ρ.map (eval Z)).map D := by
      have heval : Measurable (eval Z) :=
        Measurable.of_eval fun i => (measurable_pi_apply (e i).val).comp hZ
      rw [Measure.map_map (Finset.measurable_restrict I) hZ, Measure.map_map hD heval]
      congr 1
      funext ω i
      change Z ω i.val = Z ω (e (e.symm i)).val
      rw [e.apply_symm_apply]
    change (μ.map X).map I.restrict = (ν.map Y).map I.restrict
    rw [hmap X hX μ, hmap Y hY ν]
    exact congrArg (fun m => m.map D) (h (fun i => (e i).val))
  change U = V
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℤ => ℤ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨I,C,hC,rfl⟩ := (mem_measurableCylinders A).mp hA
    rw [MeasureTheory.cylinder, ← Measure.map_apply (Finset.measurable_restrict _) hC,
      ← Measure.map_apply (Finset.measurable_restrict _) hC, hfinite]
  · exact measure_univ.trans measure_univ.symm

private theorem inverse_field_stationary (A : Rates) (B : ℝ → ℝ → ℤ → Sample → ℤ)
    (decode : (ℤ → ℤ) → ℤ → ℤ) (hB : ∀ s t y, Measurable (B s t y))
    {s t : ℝ} (hs : 0 ≤ s)
    (h₁ : ∀ᵐ ω ∂law A, ∀ y, decode (fun x => flow A s t x ω) y = B s t y ω)
    (h₀ : ∀ᵐ ω ∂law A, ∀ y, decode (fun x => flow A 0 (t-s) x ω) y = B 0 (t-s) y ω) :
    (law A).map (fun ω y => B s t y ω) = (law A).map (fun ω y => B 0 (t-s) y ω) := by
  have h₂ : ∀ᵐ ω ∂law A, ∀ y,
      decode (fun x => flow A 0 (t-s) x (FlowShift.futureSample s ω)) y =
        B 0 (t-s) y (FlowShift.futureSample s ω) := by
    apply ae_of_ae_map (p := fun ξ : Sample => ∀ y,
      decode (fun x => flow A 0 (t-s) x ξ) y = B 0 (t-s) y ξ)
      (FlowShift.futureSample_measurable s).aemeasurable
    rw [FlowShift.map_futureSample A hs]
    exact h₀
  have he : (fun ω y => B s t y ω) =ᵐ[law A]
      (fun ω y => B 0 (t-s) y (FlowShift.futureSample s ω)) := by
    filter_upwards [NaturalFlowStationarity.ae_flow_translation A,h₁,h₂] with ω ht hd hd'
    have hforward : (fun x => flow A 0 (t-s) x (FlowShift.futureSample s ω)) =
        fun x => flow A s t x ω := funext fun x => by
      simpa only [add_zero,add_sub_cancel] using ht s 0 (t-s) hs le_rfl x
    funext y
    exact (hd y).symm.trans ((congrArg (fun F => decode F y) hforward).symm.trans (hd' y))
  rw [Measure.map_congr he]
  change (law A).map ((fun ω y => B 0 (t-s) y ω) ∘ FlowShift.futureSample s) = _
  rw [← Measure.map_map (Measurable.of_eval fun y => hB 0 (t-s) y)
    (FlowShift.futureSample_measurable s), FlowShift.map_futureSample A hs]

/-- The entire signed integer endpoint field of the original-clock
supremum inverse has the law of the direct dual shared-clock flow. -/
theorem upBackward_spatialLaw (R : Rates) (hA : AdmissibleRates R) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (law R).map (fun ω y => DualInfiniteFlow.dualFlow R s t y ω) =
      (law (dualRates R)).map (fun ω y => flow (dualRates R) 0 (t-s) y ω) := by
  have he := inverse_field_stationary R (DualInfiniteFlow.dualFlow R)
    NaturalDualBackwardFDD.thresholdCut (DualInfiniteFlow.dualFlow_measurable R)
    (t := t) hs
    ((ae_admissible_properGood R hA).mono fun _ hg =>
      NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s t hs hst)
    ((ae_admissible_properGood R hA).mono fun _ hg =>
      NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg 0 (t-s) le_rfl (sub_nonneg.mpr hst))
  rw [he]
  exact map_field_eq_of_finite _ _ _ _
    (Measurable.of_eval fun y => DualInfiniteFlow.dualFlow_measurable R 0 (t-s) y)
    (Measurable.of_eval fun y => flow_measurable (dualRates R) 0 (t-s) y)
    (fun y => upBackward_spatialLaw_finite_zero R hA ⟨t-s,sub_nonneg.mpr hst⟩ y)

/-- The entire signed integer endpoint field of the dual-clock infimum
inverse has the law of the direct original shared-clock flow. -/
theorem sameBackward_spatialLaw (R : Rates) (hA : AdmissibleRates R) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (law (dualRates R)).map (fun ω y => DualInfimumInverse.backward R s t y ω) =
      (law R).map (fun ω y => flow R 0 (t-s) y ω) := by
  let decode : (ℤ → ℤ) → ℤ → ℤ := fun F y => NaturalDualBackwardFDD.thresholdCut F (y-1) + 1
  have he := inverse_field_stationary (dualRates R) (DualInfimumInverse.backward R) decode
    (DualInfimumInverse.backward_measurable R) (t := t) hs
    ((DualInfimumProper.ae_dual_properGood R hA).mono fun _ hg y =>
      congrArg (· + 1) (NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg s t hs hst (y-1)))
    ((DualInfimumProper.ae_dual_properGood R hA).mono fun _ hg y =>
      congrArg (· + 1) (NaturalDualBackwardFDD.thresholdCut_eq_dualFlow hg 0 (t-s) le_rfl
        (sub_nonneg.mpr hst) (y-1)))
  rw [he]
  exact map_field_eq_of_finite _ _ _ _
    (Measurable.of_eval fun y => DualInfimumInverse.backward_measurable R 0 (t-s) y)
    (Measurable.of_eval fun y => flow_measurable R 0 (t-s) y)
    (fun y => sameBackward_spatialLaw_finite_zero R hA ⟨t-s,sub_nonneg.mpr hst⟩ y)

#print axioms upBackward_spatialLaw_zero
#print axioms sameBackward_spatialLaw_zero
#print axioms upBackward_spatialLaw_finite_zero
#print axioms sameBackward_spatialLaw_finite_zero
#print axioms upBackward_spatialLaw
#print axioms sameBackward_spatialLaw
end KM.Graphical.DualInfimumRegularity
