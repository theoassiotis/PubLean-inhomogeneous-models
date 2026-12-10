module

public import KM.Graphical.CoalescingCDFMoments
public import KM.Graphical.SharedKMCoupling
public import KM.BlockKernelIdentities
public import KM.IntegerCauchyBinet
public import KM.MinimalRealSemigroup

/-! Joint graphical endpoint distribution formulae, arXiv:1709.10444v2,
§2.2, Propositions 2.5 and 2.8. Uncorrected ordered indicator minors are
computed by the strict endpoint Karlin–McGregor law and countable
Cauchy–Binet. Coinciding rows vanish in these minors. For the actual
half-line dual the upper-tail row of every cemetery endpoint also vanishes. -/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal BigOperators
open MeasureTheory Filter Set
namespace KM.Graphical.CoalescingCDF
open InfiniteFlow CoalescingCDFAlgebra CoalescingCDFMoments
open BlockKernels

/-- Actual simultaneous endpoints starting from a source chamber. -/
def endpoints (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n)
    (t : ℝ) (ω : Sample) : Fin n → ℤ :=
  fun i => flow (activeRates R dual) 0 t (x.val i).val ω

theorem measurable_endpoints (R : Rates) (dual : Bool) {n : ℕ}
    (x : Chamber R.lattice n) (t : ℝ) : Measurable (endpoints R dual x t) :=
  Measurable.of_eval fun i => flow_measurable _ 0 t (x.val i).val

theorem ae_endpoints_monotone (R : Rates) (hR : AdmissibleRates R)
    (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) (t : ℝ) :
    ∀ᵐ ω ∂law (activeRates R dual), Monotone (endpoints R dual x t ω) := by
  filter_upwards [AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hR dual] with ω hω
  exact (NaturalNonnegativeFlow.flow_monotone hω 0 le_rfl t).comp x.property.monotone

/-- The original flow remains in the live source sites. -/
theorem ae_original_endpoints_live (R : Rates) (hR : AdmissibleRates R)
    {n : ℕ} (x : Chamber R.lattice n) (t : ℝ) :
    ∀ᵐ ω ∂law R, ∀ i, InLattice R.lattice (endpoints R false x t ω i) := by
  cases hL : R.lattice
  · filter_upwards [AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hR false] with ω hω i
    exact Or.inr (NaturalNonnegativeFlow.flow_nonneg hω hR.1 hL 0 le_rfl t _
      ((x.val i).property.resolve_left (by simp [hL])))
  · exact Eventually.of_forall fun _ _ => Or.inl rfl

/-- The cumulative source mass is a genuine HasSum after extending the source
transition by zero outside the live sites. -/
theorem cumulativeInt_hasSum (R : Rates) (hR : AdmissibleRates R)
    (dual upper : Bool) (t : ℝ≥0) (x : Site R.lattice) (y : ℤ) :
    HasSum (fun z => transitionInt R dual t x.val z * tailIndicator upper z y)
      (cumulativeInt R dual upper t x.val y) := by
  classical
  let f : ℤ → ℝ := fun z => transitionInt R dual t x.val z * tailIndicator upper z y
  have hn : ∀ z ∉ Set.range (Subtype.val : Site R.lattice → ℤ), f z = 0 := by
    intro z hz
    have hnot : ¬ InLattice R.lattice z := fun hl => hz ⟨⟨z, hl⟩, rfl⟩
    simp [f, transitionInt, hnot]
  apply (Subtype.val_injective.hasSum_iff hn).mp
  have hne (z : Site R.lattice) : transitionMass R dual t x z ≠ ⊤ := by
    rw [← AdmissibleCoalescingLaw.active_endpoint_mass R hR dual t x z]
    exact measure_ne_top _ _
  have hrow : Summable (transition R dual t x) := by
    by_cases hL : R.lattice = .halfLine
    · exact MinimalRealSemigroup.transition_summable hR.1 hL dual t t.property x
    · have hB : R.lattice = .bilateral := by cases h : R.lattice <;> simp_all
      exact BilateralMinimalSemigroup.transition_summable hR.1 hB
        (by simpa only [hB] using hR.2) dual t t.property x
  let g : Site R.lattice → ℝ≥0∞ := fun z =>
    if (if upper then y ≤ z.val else z.val ≤ y) then transitionMass R dual t x z else 0
  have hg (z : Site R.lattice) : (f ∘ Subtype.val) z = (g z).toReal := by
    dsimp [f, g, Function.comp_def]
    rw [BlockKernels.transitionInt_live]
    by_cases hz : (if upper then y ≤ z.val else z.val ≤ y)
    · simp [tailIndicator, hz, transition]
    · simp [tailIndicator, hz]
  have hs : Summable (fun z => (g z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun z => ?_) hrow
    by_cases hz : (if upper then y ≤ z.val else z.val ≤ y) <;>
      simp [g, hz, transition]
  have hne' (z : Site R.lattice) : g z ≠ ∞ := by
    by_cases hz : (if upper then y ≤ z.val else z.val ≤ y) <;> simp [g, hz, hne z]
  simp only [cumulativeInt, dite_eq_left x.property]
  change HasSum (f ∘ Subtype.val) (∑' z, g z).toReal
  rw [ENNReal.tsum_toReal_eq hne']
  exact hs.hasSum.congr_fun hg

theorem kmDet_nonneg (R : Rates) (hR : AdmissibleRates R)
    (dual : Bool) {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ≥0) :
    0 ≤ KM.kmDet R dual t x y := by
  cases hL : R.lattice
  · exact (UnboundedKarlinMcGregor.killedKMIdentity hR.1 hL dual n t t.property x y).1
  · exact (BilateralKilledKarlinMcGregor.killedKMIdentity hR.1 hL
      (by simpa only [hL] using hR.2) dual n t t.property x y).1

/-- All the source labels of a strictly ordered live integer row, in their
existing order. -/
def liveChamber (R : Rates) {n : ℕ} (z : Fin n → ℤ) (hz : validConfig R z) :
    Chamber R.lattice n :=
  ⟨fun i => ⟨z i, hz.2 i⟩, hz.1⟩

/-- Restrict a chamber to any strictly increasing selection of its indices. -/
def selectChamber {L : Lattice} {n m : ℕ} (x : Chamber L n)
    (e : Fin m → Fin n) (he : StrictMono e) : Chamber L m :=
  ⟨x.val ∘ e, x.property.comp he⟩

theorem norm_tailIndicator_le_one (upper : Bool) (z y : ℤ) :
    ‖tailIndicator upper z y‖ ≤ 1 := by
  simp only [tailIndicator]
  split_ifs <;> simp

theorem norm_correction_le_one (upper : Bool) {n : ℕ} (i j : Fin n) :
    ‖correction upper i j‖ ≤ 1 := by
  simp only [correction]
  split_ifs <;> simp

/-- Every uncorrected minor has the determinant expectation given by the
literal cumulative kernel. This uses only the strict live endpoint KM law. -/
theorem integral_indicator_det (R : Rates) (hR : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ≥0) :
    (∫ ω, (indicatorMatrix dual (endpoints R dual x t ω) (fun j => (y.val j).val)).det
      ∂law (activeRates R dual)) =
      (Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x.val i).val (y.val j).val).det := by
  classical
  let μ := law (activeRates R dual)
  let F := endpoints R dual x t
  let ν := μ.map F
  have hF : Measurable F := measurable_endpoints R dual x t
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  let G : (Fin n → ℤ) → ℝ := fun z => (indicatorMatrix dual z (fun j => (y.val j).val)).det
  have hG : Measurable G := measurable_of_countable G
  have hGI : Integrable G ν := integrable_det ν
    (fun i j => measurable_of_countable (fun z => indicatorMatrix dual z (fun k => (y.val k).val) i j))
    (fun z i j => norm_tailIndicator_le_one _ _ _)
  let A : Matrix (Fin n) ℤ ℝ := fun i z => transitionInt R dual t (x.val i).val z
  let B : Matrix ℤ (Fin n) ℝ := fun z j => tailIndicator dual z (y.val j).val
  let C : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x.val i).val (y.val j).val
  have hA_live (z : IntegerCauchyBinet.IntOrdered n) (hz : ∀ j, InLattice R.lattice (z.val j)) :
      (Matrix.of fun i j => A i (z.val j)).det =
        KM.kmDet R dual t x (liveChamber R z.val ⟨z.property, hz⟩) := by
    unfold KM.kmDet
    congr 1
    ext i j
    exact BlockKernels.transitionInt_live R dual t (x.val i) ⟨z.val j, hz j⟩
  have hA_off (z : IntegerCauchyBinet.IntOrdered n) (hz : ¬ ∀ j, InLattice R.lattice (z.val j)) :
      (Matrix.of fun i j => A i (z.val j)).det = 0 := by
    obtain ⟨j, hj⟩ := not_forall.mp hz
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    simp [A, transitionInt, hj]
  have hB (z : IntegerCauchyBinet.IntOrdered n) :
      (Matrix.of fun i j => B (z.val i) j).det = G z.val := rfl
  have hproduct (z : IntegerCauchyBinet.IntOrdered n) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det := by
    by_cases hz : ∀ j, InLattice R.lattice (z.val j)
    · rw [hA_live z hz, hB]
      exact mul_nonneg (kmDet_nonneg R hR dual x _ t)
        (indicator_det_nonneg dual z.val _ z.property y.property)
    · rw [hA_off z hz, zero_mul]
  have hstrict (z : IntegerCauchyBinet.IntOrdered n) :
      ν.real {z.val} * G z.val =
        (Matrix.of fun i j => A i (z.val j)).det * (Matrix.of fun i j => B (z.val i) j).det := by
    rw [hB]
    by_cases hz : ∀ j, InLattice R.lattice (z.val j)
    · rw [hA_live z hz]
      have h := SharedKMCoupling.endpoint_eq_kmDet R hR dual x
        (liveChamber R z.val ⟨z.property, hz⟩) t t.property
      have hval : ν.real {z.val} = KM.kmDet R dual t x (liveChamber R z.val ⟨z.property, hz⟩) := by
        rw [measureReal_def, show ν = μ.map F from rfl, Measure.map_apply hF (measurableSet_singleton _)]
        change (μ {ω | F ω = z.val}).toReal = _
        change μ {ω | F ω = z.val} = _ at h
        rw [h, ENNReal.toReal_ofReal (kmDet_nonneg R hR dual x _ t)]
      rw [hval]
    · rw [hA_off z hz, zero_mul]
      obtain ⟨j, hj⟩ := not_forall.mp hz
      cases dual with
      | false =>
        have hNull : μ {ω | F ω = z.val} = 0 := by
          have hae : ∀ᵐ ω ∂μ, F ω ≠ z.val := by
            filter_upwards [ae_original_endpoints_live R hR x t] with ω hω h
            exact hj (congrFun h j ▸ hω j)
          simpa using (ae_iff.mp hae)
        rw [measureReal_def, show ν = μ.map F from rfl, Measure.map_apply hF (measurableSet_singleton _)]
        change (μ {ω | F ω = z.val}).toReal * G z.val = 0
        rw [hNull, ENNReal.toReal_zero, zero_mul]
      | true =>
        have hL : R.lattice ≠ .bilateral := fun hl => hj (Or.inl hl)
        have hneg : z.val j < 0 := lt_of_not_ge (fun h => hj (Or.inr h))
        have hGzero : G z.val = 0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero j
          intro k
          have hy : 0 ≤ (y.val k).val := (y.val k).property.resolve_left hL
          simp [indicatorMatrix, tailIndicator, not_le_of_gt (hneg.trans_le hy)]
        rw [hGzero, mul_zero]
  have houtside : Function.support (fun z => ν.real {z} * G z) ⊆ {z | StrictMono z} := by
    intro z hz
    change StrictMono z
    by_contra hns
    apply hz
    change ν.real {z} * G z = 0
    by_cases hmon : Monotone z
    · rw [show G z = 0 from indicator_det_zero_of_coalesced dual z _ hmon hns, mul_zero]
    · have hNull : μ {ω | F ω = z} = 0 := by
        have hae : ∀ᵐ ω ∂μ, F ω ≠ z := by
          filter_upwards [ae_endpoints_monotone R hR dual x t] with ω hω h
          exact hmon (h ▸ hω)
        simpa using (ae_iff.mp hae)
      rw [measureReal_def, show ν = μ.map F from rfl, Measure.map_apply hF (measurableSet_singleton _)]
      change (μ {ω | F ω = z}).toReal * G z = 0
      rw [hNull, ENNReal.toReal_zero, zero_mul]
  calc
    _ = ∫ z, G z ∂ν := (integral_map hF.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∑' z : Fin n → ℤ, ν.real {z} * G z := by
      simpa only [smul_eq_mul] using integral_countable hGI
    _ = ∑' z : IntegerCauchyBinet.IntOrdered n, ν.real {z.val} * G z.val :=
      (tsum_subtype_eq_of_support_subset houtside).symm
    _ = C.det := by
      simp_rw [hstrict]
      exact (IntegerCauchyBinet.determinant_comp A B C
        (fun i j => cumulativeInt_hasSum R hR dual dual t (x.val i) _) hproduct).tsum_eq

/-- A single source theorem for both tails with their opposite triangular
corrections. The half-line dual here is the actual killed source flow. -/
theorem distribution_formula (R : Rates) (hR : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ≥0) :
    (law (activeRates R dual)).real
      {ω | ∀ i, if dual then (y.val i).val ≤ endpoints R dual x t ω i
                   else endpoints R dual x t ω i ≤ (y.val i).val} =
      (Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x.val i).val (y.val j).val -
        correction dual i j).det := by
  classical
  let μ := law (activeRates R dual)
  let Q : Set Sample := {ω | ∀ i, if dual then (y.val i).val ≤ endpoints R dual x t ω i
    else endpoints R dual x t ω i ≤ (y.val i).val}
  have hQ : MeasurableSet Q :=
    (measurable_endpoints R dual x t) ((Set.to_countable
      {z : Fin n → ℤ | ∀ i, if dual then (y.val i).val ≤ z i else z i ≤ (y.val i).val}).measurableSet)
  let A : Sample → Matrix (Fin n) (Fin n) ℝ := fun ω =>
    indicatorMatrix dual (endpoints R dual x t ω) (fun j => (y.val j).val)
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x.val i).val (y.val j).val
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => -correction dual i j
  have hint : (∫ ω, (A ω + C).det ∂μ) = (B + C).det := by
    apply integral_corrected_det μ A B C
    · intro i j
      exact (measurable_of_countable fun z => tailIndicator dual z (y.val j).val).comp
        (flow_measurable _ 0 t (x.val i).val)
    · exact fun ω i j => norm_tailIndicator_le_one _ _ _
    · intro i j
      simpa [C] using norm_correction_le_one dual i j
    · intro m e f he hf
      exact integral_indicator_det R hR dual (selectChamber x e he) (selectChamber y f hf) t
  have hInd : ∀ᵐ ω ∂μ, (A ω + C).det = Q.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [ae_endpoints_monotone R hR dual x t] with ω hω
    have he : A ω + C = correctedMatrix dual (endpoints R dual x t ω) (fun j => (y.val j).val) := by
      ext i j
      change indicatorMatrix dual (endpoints R dual x t ω) (fun j => (y.val j).val) i j +
        -correction dual i j = _
      exact (sub_eq_add_neg _ _).symm
    rw [he]
    have hy : Monotone (fun j => (y.val j).val) := y.property.monotone
    cases dual
    · rw [det_corrected_lower _ _ hω hy]
      simp [Q, Set.indicator]
    · rw [det_corrected_upper _ _ hω hy]
      simp [Q, Set.indicator]
  have hI := (integral_congr_ae hInd).trans (integral_indicator_one hQ)
  have hBC : B + C = Matrix.of fun i j : Fin n =>
      cumulativeInt R dual dual t (x.val i).val (y.val j).val - correction dual i j := by
    ext i j
    change cumulativeInt R dual dual t (x.val i).val (y.val j).val + -correction dual i j = _
    exact (sub_eq_add_neg _ _).symm
  rw [← hBC, ← hint, hI]

/-- Proposition 2.5 of arXiv:1709.10444v2. -/
theorem proposition25 (R : Rates) (hR : AdmissibleRates R) {n : ℕ}
    (x y : Chamber R.lattice n) (t : ℝ≥0) :
    (law R).real {ω | ∀ i, flow R 0 t (x.val i).val ω ≤ (y.val i).val} =
      (Matrix.of fun i j : Fin n => cumulativeInt R false false t (x.val i).val (y.val j).val -
        (if i < j then 1 else 0)).det := by
  simpa [activeRates, endpoints, correction] using distribution_formula R hR false x y t

/-- Proposition 2.8 of arXiv:1709.10444v2. -/
theorem proposition28 (R : Rates) (hR : AdmissibleRates R) {n : ℕ}
    (x y : Chamber R.lattice n) (t : ℝ≥0) :
    (law (dualRates R)).real {ω | ∀ i, (y.val i).val ≤ flow (dualRates R) 0 t (x.val i).val ω} =
      (Matrix.of fun i j : Fin n => cumulativeInt R true true t (x.val i).val (y.val j).val -
        (if j < i then 1 else 0)).det := by
  simpa [activeRates, endpoints, correction] using distribution_formula R hR true x y t

#print axioms integral_indicator_det
#print axioms proposition25
#print axioms proposition28

end KM.Graphical.CoalescingCDF
