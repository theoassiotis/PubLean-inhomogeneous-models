module
public import KM.Graphical.IndependentFiniteLocality
public import KM.Graphical.FiniteWindowCongruence
public import KM.UnboundedKarlinMcGregor
public import KM.BoundedAdmissibility

/-! Actual independent graphical killed paths and the source killed matrices.
Live box safety explicitly excludes the cemetery value -1. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.Graphical.UnboundedKilledPaths
open IndependentFiniteLocality InfiniteFlow

/-- Measurable rational observations retain the terminal time separately. -/
def observation {n : ℕ} (safe : (Fin n → ℤ) → Prop) (t : ℝ) (y : Fin n → ℤ) :
    Set (Fin n → ℝ≥0 → ℤ) :=
  {f | (fun i => f i t.toNNReal) = y ∧ safe (fun i => f i t.toNNReal) ∧
    ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t → safe (fun i => f i (q : ℝ).toNNReal)}

theorem measurableSet_observation {n : ℕ} (safe : (Fin n → ℤ) → Prop)
    (t : ℝ) (y : Fin n → ℤ) : MeasurableSet (observation safe t y) := by
  have heval (s : ℝ≥0) : Measurable (fun f : Fin n → ℝ≥0 → ℤ => fun i => f i s) :=
    Measurable.of_eval (fun i => (measurable_pi_apply s).comp (measurable_pi_apply i))
  have hs : Measurable (fun a : Fin n → ℤ => safe a) := (Set.to_countable _).measurableSet.mem
  exact ((heval t.toNNReal).eq measurable_const |>.and ((hs.comp (heval t.toNNReal)).and
    (Measurable.forall (fun q : ℚ => measurable_const.imp
      (measurable_const.imp (hs.comp (heval (q : ℝ).toNNReal))))))).setOf

theorem observation_iff {n : ℕ} (safe : (Fin n → ℤ) → Prop)
    (f : ℝ → Fin n → ℤ) (hf : IsRightContinuous f) (t : ℝ) (ht : 0 ≤ t)
    (y : Fin n → ℤ) :
    (fun i (u : ℝ≥0) => f u i) ∈ observation safe t y ↔
      f t = y ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → safe (f s) := by
  simp only [observation, Set.mem_ofPred_eq, Real.coe_toNNReal t ht]
  constructor
  · rintro ⟨he, hend, hrat⟩
    refine ⟨he, (RationalSafety.safety_iff_rat f hf safe t ht).mpr ⟨hend, ?_⟩⟩
    intro q hq hqt
    have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    simpa only [Real.coe_toNNReal _ hq0] using hrat q hq0 hqt.le
  · rintro ⟨he, hs⟩
    refine ⟨he, hs t ht le_rfl, ?_⟩
    intro q hq hqt
    simpa only [Real.coe_toNNReal _ hq] using hs q hq hqt

/-- Strict order and genuinely live coordinates in the nonnegative box. -/
def safeBox {n : ℕ} (B : ℕ) (a : Fin n → ℤ) : Prop :=
  StrictMono a ∧ ∀ i, 0 ≤ a i ∧ a i ≤ B

theorem safeBox_embed_iff {N : ℕ} (B : ℕ) (a : BoundedNoncolliding.Row N) :
    safeBox B (fun i => PoissonSkeleton.embed (a i)) ↔ BoundedKarlinMcGregor.SafeBox B a := by
  constructor
  · rintro ⟨hmono, hbox⟩
    have hlive (i : Fin (N+1)) : ∃ k : ℕ, a i = some k := by
      cases h : a i with
      | none => have hi := (hbox i).1; simp [h] at hi
      | some k => exact ⟨k, rfl⟩
    choose k hk using hlive
    refine ⟨⟨k, ?_, funext hk⟩, ?_⟩
    · intro i j hij
      have hh := hmono hij
      simpa only [hk, PoissonSkeleton.embed_some, Nat.cast_lt] using hh
    · intro i m hm
      have hh := (hbox i).2
      simpa only [hm, PoissonSkeleton.embed_some, Nat.cast_le] using hh
  · rintro ⟨⟨k, hk, rfl⟩, hbound⟩
    refine ⟨fun i j hij => by simpa only [PoissonSkeleton.embed_some, Nat.cast_lt] using hk hij,
      fun i => ⟨by simp, ?_⟩⟩
    simpa only [PoissonSkeleton.embed_some, Nat.cast_le] using hbound i (k i) rfl

/-- On a regular sample, the rational finite-driver observation is literal
all-real-time noncollision throughout the closed horizon. -/
theorem finite_killedObservation_iff {R : Rates} {n : ℕ}
    (sites : Finset ℤ) (x : Fin n → ℤ) (t : ℝ) (ht : 0 ≤ t) (y : Fin n → ℤ)
    (ω : NaturalIndependentPaths.Sample n) (hn : ∀ i, NoSimultaneous R (ω i)) :
    paths R sites x ω ∈ killedObservation t y ↔
      (fun i => finite R sites 0 t (x i) (ω i)) = y ∧
      ∀ u, 0 ≤ u → u ≤ t → StrictMono (fun i => finite R sites 0 u (x i) (ω i)) := by
  let f : ℝ → Fin n → ℤ := fun u i => FiniteFlow.siteFlow R sites 0 t 0 u (x i) (ω i)
  have hf : IsRightContinuous f := fun u => continuousWithinAt_pi.mpr fun i =>
    (FiniteFlow.siteFlow_isCadlag R sites 0 t 0 (x i) (ω i)).isRightContinuous u
  have he (u : ℝ) (hu : u ≤ t) : f u = fun i => finite R sites 0 u (x i) (ω i) := by
    funext i
    exact (siteFlow_eq_run (hn i) sites le_rfl hu (x i)).trans (finite_eq_run (hn i) sites 0 u (x i)).symm
  have hob := observation_iff StrictMono f hf t ht y
  have hc : paths R sites x ω ∈ killedObservation t y ↔
      (fun i (u : ℝ≥0) => f u i) ∈ killedObservation t y := by
    apply killedObservation_congr ht
    intro u hu i
    exact (congrFun (he u hu) i).symm
  rw [hc]
  change _ ∈ observation StrictMono t y ↔ _
  rw [hob, he t le_rfl]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro hut
  rw [he u hut]


theorem safeBox_iff_window {n : ℕ} (B : ℕ) (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) :
    safeBox B a ↔ StrictMono a ∧ ∀ i, a i ∈ box B := by
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨hm, fun i => Finset.mem_Icc.mpr ⟨?_, (hb i).2⟩⟩
    have := ha i
    omega
  · rintro ⟨hm, hb⟩
    exact ⟨hm, fun i => ⟨ha i, (Finset.mem_Icc.mp (hb i)).2⟩⟩

/-- Actual finite-driver noncollision equals actual full-flow live-box
noncollision, on the common regular product event. -/
theorem ae_window_observation (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {n : ℕ} (x : Fin n → ℕ) (B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y : Fin n → ℤ) (hy : ∀ i, y i ∈ box B) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      (fun i (u : ℝ≥0) => NaturalIndependentPaths.process R x u ω i) ∈ observation (safeBox B) t y ↔
        paths R (box B) (fun i => (x i : ℤ)) ω ∈ killedObservation t y := by
  have hn : ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ i, NoSimultaneous R (ω i) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => law R) i).quasiMeasurePreserving.ae (ae_noSimultaneous R)
  filter_upwards [hn, NaturalIndependentPaths.ae_path_properties R hR hL hN x,
    FiniteWindowCongruence.ae_independent_window_event R hR hL hN x B t ht y hy] with ω hn hp hw
  have hrc : IsRightContinuous (fun u => NaturalIndependentPaths.process R x u ω) :=
    fun u => continuousWithinAt_pi.mpr fun i => (hp i).2.2.isRightContinuous u
  rw [observation_iff _ _ hrc t ht y,
    finite_killedObservation_iff (box B) (fun i => (x i : ℤ)) t ht y ω hn]
  rw [← hw]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  exact safeBox_iff_window B _ (fun i => (hp i).2.1 u)

/-- The entire embedded bounded row law is the independent graphical family.
This identifies observable paths before applying any survival event. -/
theorem bounded_graphical_row_law (E : BoundedPaths.Environment) (N : ℕ)
    (x : Fin (N+1) → ℕ) :
    (NaturalIndependentPaths.law E.rates (N+1)).map
      (fun ω i => BirthDeathPaths.graphProcess E.rates (x i) (ω i)) =
    (BoundedNoncolliding.pathLaw E false (fun i => some (x i))).map
      (fun ω i (u : ℝ≥0) => PoissonSkeleton.embed (BoundedNoncolliding.process u ω i)) := by
  let H : (Fin (N+1) → ℝ≥0 → BoundedPaths.State) → Fin (N+1) → ℝ≥0 → ℤ :=
    fun f i u => PoissonSkeleton.embed (f i u)
  have hm : Measurable H := Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (measurable_of_countable PoissonSkeleton.embed).comp
      ((measurable_pi_apply u).comp (measurable_pi_apply i))
  have h := congrArg (fun μ : Measure (Fin (N+1) → ℝ≥0 → BoundedPaths.State) => μ.map H)
    (KilledProduct.row_path_law_eq_independent_product E false N (fun i => some (x i)))
  rw [Measure.map_map hm (Measurable.of_eval fun i => KilledProduct.measurable_coordinate_process N i),
    Measure.map_map hm (KilledProduct.measurable_independent_process N)] at h
  exact (bounded_graphical_product_law E x).trans h.symm

/-- Bounded graphical live-box probabilities are exactly the actual killed
row probabilities. The nonnegative condition excludes every cemetery value. -/
theorem bounded_observation_eq_pathLaw_box (E : BoundedPaths.Environment) (N B : ℕ)
    (x y : Fin (N+1) → ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ((NaturalIndependentPaths.law E.rates (N+1)).map
      (fun ω i => BirthDeathPaths.graphProcess E.rates (x i) (ω i)))
      (observation (safeBox B) t (fun i => (y i : ℤ))) =
    BoundedNoncolliding.pathLaw E false (fun i => some (x i))
      (DetStructures.Path.JointEvent (BoundedKarlinMcGregor.SafeBox B) t (fun i => some (y i))) := by
  rw [bounded_graphical_row_law]
  have hm : Measurable (fun ω : BoundedNoncolliding.Sample N => fun i (u : ℝ≥0) =>
      PoissonSkeleton.embed (BoundedNoncolliding.process u ω i)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun u =>
      (measurable_of_countable PoissonSkeleton.embed).comp
        ((measurable_pi_apply i).comp (BoundedNoncolliding.process_measurable N u))
  rw [Measure.map_apply hm (measurableSet_observation _ t _)]
  congr 1
  ext ω
  have hf : IsRightContinuous (fun u : ℝ => fun i =>
      PoissonSkeleton.embed (BoundedNoncolliding.process u ω i)) := by
    intro u
    apply continuousWithinAt_pi.mpr
    intro i
    exact (continuous_of_discreteTopology : Continuous PoissonSkeleton.embed).continuousAt.comp_continuousWithinAt
      (((continuous_apply i).continuousAt).comp_continuousWithinAt
        ((BoundedNoncolliding.process_cadlag ω).isRightContinuous u))
  rw [Set.mem_preimage, observation_iff _ _ hf t ht]
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨he, hs⟩
    refine ⟨?_, fun u hu hut => (safeBox_embed_iff B _).mp (hs u hu hut)⟩
    funext i
    apply PoissonSkeleton.embed_injective
    exact congrFun he i
  · rintro ⟨he, hs⟩
    refine ⟨?_, fun u hu hut => (safeBox_embed_iff B _).mpr (hs u hu hut)⟩
    change (fun i => PoissonSkeleton.embed (DetStructures.Path.timeState t ω i)) = _
    simp only [he, PoissonSkeleton.embed_some]


/-- Finite-driver noncollision and the actual bounded live-box event have
the same probability whenever the terminal row belongs to the box. -/
theorem bounded_finite_observation_eq_box (E : BoundedPaths.Environment) (N B : ℕ)
    (x y : Fin (N+1) → ℕ) (hy : ∀ i, (y i : ℤ) ∈ box B) (t : ℝ) (ht : 0 ≤ t) :
    ((NaturalIndependentPaths.law E.rates (N+1)).map
      (paths E.rates (box B) (fun i => (x i : ℤ))))
      (killedObservation t (fun i => (y i : ℤ))) =
    BoundedNoncolliding.pathLaw E false (fun i => some (x i))
      (DetStructures.Path.JointEvent (BoundedKarlinMcGregor.SafeBox B) t (fun i => some (y i))) := by
  rw [← bounded_observation_eq_pathLaw_box E N B x y t ht]
  have hm : Measurable (fun ω : NaturalIndependentPaths.Sample (N+1) =>
      fun i => BirthDeathPaths.graphProcess E.rates (x i) (ω i)) :=
    Measurable.of_eval fun i =>
      (BirthDeathPaths.graphProcess_measurable E.rates (x i)).comp (measurable_pi_apply i)
  rw [Measure.map_apply (paths_measurable _ _ _) (measurableSet_killedObservation t _),
    Measure.map_apply hm (measurableSet_observation _ t _)]
  apply measure_congr
  filter_upwards [ae_window_observation E.rates E.positive E.halfLine E.naturalHalfLine x B t ht _ hy] with ω hω
  exact propext hω.symm

                                                                        
def chamberNaturals {R : Rates} {n : ℕ} (x : Chamber R.lattice n) : Fin n → ℕ :=
  fun i => (x.val i).val.toNat

/-- Literal integer coordinates, with no coordinate reordering. -/
def chamberIntegers {R : Rates} {n : ℕ} (x : Chamber R.lattice n) : Fin n → ℤ :=
  fun i => (x.val i).val

theorem chamberNaturals_cast {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice n) :
    (fun i => (chamberNaturals x i : ℤ)) = chamberIntegers x := by
  funext i
  exact Int.toNat_of_nonneg (by simpa [InLattice, hL] using (x.val i).property)

/-- Finite-driver endpoint/noncollision probabilities are the actual finite
killed-generator entries, proved through locality and live-box path transport. -/
theorem finite_observation_eq_finiteKilled {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (N B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x y : Chamber R.lattice (N+1)) (hy : ∀ i, chamberIntegers y i ∈ box B) :
    ((NaturalIndependentPaths.law R (N+1)).map
      (paths R (box B) (fun i => (chamberNaturals x i : ℤ)) ))
      (killedObservation t (chamberIntegers y)) = ENNReal.ofReal (finiteKilled R false B t x y) := by
  let E := BoundedRateLocalization.environment R hR hL (B+1)
  let x' := UnboundedKarlinMcGregor.halfLineChamber hL x
  let y' := UnboundedKarlinMcGregor.halfLineChamber hL y
  rw [paths_law_eq_localized hR hL B (B+1) (by omega)]
  rw [← chamberNaturals_cast hL y]
  rw [bounded_finite_observation_eq_box E N B (chamberNaturals x) (chamberNaturals y)
    (by intro i; rw [congrFun (chamberNaturals_cast hL y) i]; exact hy i) t ht]
  rw [UnboundedKarlinMcGregor.finiteKilled_eq_localized R hL false (N+1) B (B+1) le_rfl]
  exact (BoundedKarlinMcGregor.ofReal_finiteKilled_eq_pathLaw_box E false N B t ht x' y').symm

/-- The empty independent family has killed endpoint mass one. -/
theorem killedPathLaw_empty (R : Rates) (x : Fin 0 → ℕ) (t : ℝ) (y : Fin 0 → ℤ) :
    NaturalIndependentPaths.killedPathLaw R x t {f | f t.toNNReal = y} = 1 := by
  have he : {f : ℝ≥0 → Fin 0 → ℤ | f t.toNNReal = y} = Set.univ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [he, NaturalIndependentPaths.killedPathLaw_mass]
  have hs : NaturalIndependentPaths.survival R x t = Set.univ := by
    ext ω
    simp only [NaturalIndependentPaths.survival, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨?_, fun _ _ _ => ?_⟩ <;> intro i <;> exact Fin.elim0 i
  rw [hs, measure_univ]

/-- Actual unbounded independent graphical killed paths satisfy the original
Karlin--McGregor determinant law, including the empty family and time zero.
No desired path/kernel identity is an assumption. -/
theorem killedPathLaw_eq_kmDet {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    NaturalIndependentPaths.killedPathLaw R (chamberNaturals x) t
      {f | f t.toNNReal = chamberIntegers y} = ENNReal.ofReal (kmDet R false t x y) := by
  cases n with
  | zero => simp only [killedPathLaw_empty, kmDet, Matrix.det_isEmpty, ENNReal.ofReal_one]
  | succ N =>
    have hfinite := finite_killedObservation_tendsto R hR hL hN (chamberNaturals x) t ht (chamberIntegers y)
    have hdet := ENNReal.continuous_ofReal.tendsto (kmDet R false t x y) |>.comp
      (UnboundedKarlinMcGregor.finiteKilled_tendsto hR hL false (N+1) t ht x y)
    have hevent : (fun B : ℕ => ((NaturalIndependentPaths.law R (N+1)).map
        (paths R (box B) (fun i => (chamberNaturals x i : ℤ)) ))
        (killedObservation t (chamberIntegers y))) =ᶠ[atTop]
        (fun B => ENNReal.ofReal (finiteKilled R false B t x y)) := by
      let C := Finset.univ.sup (chamberNaturals y)
      filter_upwards [eventually_ge_atTop C] with B hB
      apply finite_observation_eq_finiteKilled hR hL N B t ht x y
      intro i
      have hi : chamberNaturals y i ≤ B := (Finset.le_sup (Finset.mem_univ i)).trans hB
      have hc := congrFun (chamberNaturals_cast hL y) i
      have hn := Int.natCast_nonneg (chamberNaturals y i)
      apply Finset.mem_Icc.mpr
      constructor <;> omega
    exact tendsto_nhds_unique hfinite (hdet.congr' hevent.symm)

#print axioms safeBox_embed_iff
#print axioms bounded_graphical_row_law
#print axioms bounded_observation_eq_pathLaw_box
#print axioms bounded_finite_observation_eq_box
#print axioms finite_observation_eq_finiteKilled
#print axioms killedPathLaw_eq_kmDet
end KM.Graphical.UnboundedKilledPaths
