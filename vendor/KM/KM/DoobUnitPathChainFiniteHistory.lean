module

public import KM.DoobUnitPathChain
public import KM.NaturalDoobPathFDD

/-! The glued unit path law and prescribed finite-horizon laws agree on the
whole closed horizon when the horizon laws have the specified semigroup
cylinders. The checked grid combinatorics are imported from the original
Doob construction. All measure inputs appear explicitly in the theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Set Finset Preorder
open scoped ENNReal NNReal BigOperators
namespace KM.DoobUnitPathChainFiniteHistory
open KM.DoobUnitPathChain
open KM.NaturalDoobPathFDD
  (gridEdges gridTimes gridStates gridTimes_last gridTimes_monotone grid_fdd_product
    gridTimes_contains gridStates_surjective fractionalTime fractionalTime_lt_one floor_add_fractionalTime)

variable {α : Type*} [TopologicalSpace (Option α)]

/-- Live-state cylinder in the inherited evaluation sigma algebra. -/
def cylinder {m : ℕ} (times : Fin m → ℝ≥0) (a : Fin m → α) : Set (Segment α) :=
  {f | ∀ i, PathSpace.eval (times i) f = some (a i)}

variable [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]

theorem measurableSet_cylinder {m : ℕ} (times : Fin m → ℝ≥0) (a : Fin m → α) :
    MeasurableSet (cylinder times a) := by
  simp only [cylinder,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton (some (a i))).preimage (PathSpace.measurable_eval (times i))

omit [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] in
theorem grid_event_iff {m : ℕ} (u : Fin (m+1) → ℝ≥0) (a : ℕ → Fin (m+1) → α)
    (g : ℝ → Option α) (ω : Sample α)
    (hc : ∀ (k : ℕ) (j : Fin (m+1)), g ((k : ℝ)+(u j : ℝ)) = PathSpace.eval (u j) (ω k))
    (k : ℕ) :
    (∀ l, g (gridTimes u k l) = some (gridStates a k l)) ↔
      ω ∈ samplePrefix (fun i => cylinder u (a i)) k := by
  induction k with
  | zero =>
    change (∀ j : Fin (m+1), _) ↔ (∀ i : Fin 1, ∀ j : Fin (m+1), _)
    rw [Fin.forall_fin_one]
    apply forall_congr'
    intro j
    change g (u j) = some (a 0 j) ↔ PathSpace.eval (u j) (ω 0) = some (a 0 j)
    have he : g (u j) = PathSpace.eval (u j) (ω 0) := by
      simpa only [Nat.cast_zero,zero_add] using hc 0 j
    rw [he]
  | succ k ih =>
    rw [samplePrefix_succ]
    change (∀ l : Fin ((gridEdges m k+1)+(m+1)),
      g ((Fin.append (m := gridEdges m k+1) (n := m+1) (gridTimes u k) (fun j => (k+1 : ℕ)+u j) l : ℝ≥0) : ℝ) =
        some (Fin.append (gridStates a k) (a (k+1)) l)) ↔ _
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right,NNReal.coe_add,NNReal.coe_natCast,
      Set.mem_ofPred_eq]
    apply and_congr
    · exact ih
    · change (∀ j, g (((k+1 : ℕ) : ℝ)+(u j : ℝ)) = some (a (k+1) j)) ↔
        ∀ j, PathSpace.eval (u j) (ω (k+1)) = some (a (k+1) j)
      exact forall_congr' (fun j => by rw [hc (k+1) j])

variable [DiscreteTopology (Option α)] [Countable α]
variable (H : ℝ≥0 → α → Measure (Segment α))
  (hp : ∀ T x, IsProbabilityMeasure (H T x))
  (hi : ∀ x, ∀ᵐ f ∂H 1 x, PathSpace.eval 0 f = some x)
  (hl : ∀ (T : ℝ≥0) x, ∀ᵐ f ∂H T x, LiveThrough T f)
  (P : ℝ → α → α → ℝ)
  (hnn : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ P t x y)
  (hfdd : ∀ (T : ℝ≥0) (x : α) (m : ℕ) (u : Fin (m+1) → ℝ≥0), Monotone u →
    u (Fin.last m) ≤ T → ∀ a : Fin (m+1) → α,
    H T x (cylinder u a) = ENNReal.ofReal
      (DetStructures.fdd P (DetStructures.delta x) (fun j => (u j : ℝ)) a))

include hnn

omit [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]
  [MeasurableSingletonClass (Option α)] [DiscreteTopology (Option α)] [Countable α] in
private theorem fdd_nonneg {m : ℕ} (x : α) (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (a : Fin (m+1) → α) :
    0 ≤ DetStructures.fdd P (DetStructures.delta x) (fun j => (u j : ℝ)) a := by
  rw [DetStructures.Path.fdd_delta]
  apply mul_nonneg (hnn _ (u 0).2 x (a 0))
  apply Finset.prod_nonneg
  intro j _
  exact hnn _ (sub_nonneg.mpr (by exact_mod_cast hu j.castSucc_le_succ)) _ _

include hi hl hnn hfdd

/-- The cylinder comparison is first established on the explicit grid of
closed unit segments. Both sides have the prescribed ordered FDD. -/
theorem grid_cylinder_mass_eq {m : ℕ}
    (x : α) (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (hend : u (Fin.last m) = 1) (a : ℕ → Fin (m+1) → α) (k : ℕ) :
    (pathLaw (H 1) (hp 1) x) (cylinder (gridTimes u k) (gridStates a k)) =
      H (k+1 : ℕ) x (cylinder (gridTimes u k) (gridStates a k)) := by
  have htime (j : Fin (m+1)) : (u j : ℝ) ≤ 1 := by
    exact_mod_cast (hu (Fin.le_last j)).trans_eq hend
  have he : (pathLaw (H 1) (hp 1) x) (cylinder (gridTimes u k) (gridStates a k)) =
      trajectoryLaw (H 1) (hp 1) x (samplePrefix (fun i => cylinder u (a i)) k) := by
    rw [pathLaw,Measure.map_apply UnitSegmentGlue.pathMap_measurable
      (measurableSet_cylinder _ _)]
    apply measure_congr
    filter_upwards [ae_closed_unit (H 1) (hp 1) hi (hl 1) x] with ω hω
    apply propext
    exact grid_event_iff u a _ ω (fun i j => hω i (u j) (u j).2 (htime j)) k
  have hcell (y : α) (j : ℕ) := hfdd 1 y m u hu hend.le (a j)
  rw [he,samplePrefix_mass (H 1) (hp 1) x (fun i => cylinder u (a i))
    (fun _ => measurableSet_cylinder _ _) (fun i => a i (Fin.last m))
    (fun i _ h => by simpa only [hend,NNReal.coe_one] using h (Fin.last m)),
    hfdd (k+1 : ℕ) x (gridEdges m k) (gridTimes u k) (gridTimes_monotone u hu hend k)
      (gridTimes_last u hend k).le (gridStates a k),
    grid_fdd_product _ _ u hend a k]
  simp_rw [hcell]
  rw [ENNReal.ofReal_mul (fdd_nonneg P hnn x u hu (a 0)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => fdd_nonneg P hnn (a i (Fin.last m)) u hu (a (i+1)))]

theorem grid_eval_law_eq {m : ℕ}
    (x : α) (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (hend : u (Fin.last m) = 1) (k : ℕ) :
    (pathLaw (H 1) (hp 1) x).map (fun f => fun l => PathSpace.eval (gridTimes u k l) f) =
      (H (k+1 : ℕ) x).map (fun f => fun l => PathSpace.eval (gridTimes u k l) f) := by
  have hm : Measurable (fun f : Segment α => fun l => PathSpace.eval (gridTimes u k l) f) :=
    Measurable.of_eval fun l => PathSpace.measurable_eval _
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hm (measurableSet_singleton v),Measure.map_apply hm (measurableSet_singleton v)]
  by_cases hv : ∀ l, v l ≠ none
  · have hex (l : Fin (gridEdges m k+1)) : ∃ y : α, v l = some y := by
      cases he : v l with
      | none => exact (hv l he).elim
      | some w => exact ⟨w,rfl⟩
    choose y hy using hex
    obtain ⟨a,ha⟩ := gridStates_surjective (m := m) k y
    have he : (fun f => fun l => PathSpace.eval (gridTimes u k l) f) ⁻¹' {v} =
        cylinder (gridTimes u k) (gridStates a k) := by
      ext f
      change (fun l => PathSpace.eval (gridTimes u k l) f) = v ↔ ∀ l, _
      simp only [funext_iff]
      apply forall_congr'
      intro l
      have hal : gridStates a k l = y l := congrFun ha l
      rw [hal,hy l]
    rw [he]
    exact grid_cylinder_mass_eq H hp hi hl P hnn hfdd x u hu hend a k
  · obtain ⟨l,hl'⟩ := not_forall.mp hv
    have hnone : v l = none := not_not.mp hl'
    have ht : (gridTimes u k l : ℝ) ≤ ((k+1 : ℕ) : ℝ≥0) := by
      have ht' := ((gridTimes_monotone u hu hend k) (Fin.le_last l)).trans_eq (gridTimes_last u hend k)
      exact_mod_cast ht'
    have hsub : (fun f => fun l => PathSpace.eval (gridTimes u k l) f) ⁻¹' {v} ⊆
        {f : Segment α | PathSpace.eval (gridTimes u k l) f = none} := by
      intro f hf
      exact (congrFun hf l).trans hnone
    have hzG : (pathLaw (H 1) (hp 1) x) {f | PathSpace.eval (gridTimes u k l) f = none} = 0 := by
      have h := (ae_path_live (H 1) (hp 1) hi (hl 1) x).mono
        (fun _ h => h (gridTimes u k l) (gridTimes u k l).2)
      simpa only [not_not] using ae_iff.mp h
    have hzH : H (k+1 : ℕ) x {f | PathSpace.eval (gridTimes u k l) f = none} = 0 := by
      have h := (hl (k+1 : ℕ) x).mono
        (fun _ h => h (gridTimes u k l) (gridTimes u k l).2 ht)
      simpa only [not_not] using ae_iff.mp h
    exact (measure_mono_null hsub hzG).trans (measure_mono_null hsub hzH).symm

/-- Every finite labelled observation vector is a projection of a single
closed unit grid. The grid horizon includes all observation times. -/
theorem finite_eval_eq_some_horizon (x : α) {ι : Type*} [Fintype ι] (times : ι → ℝ≥0) :
    ∃ k : ℕ, (∀ i, times i ≤ (k+1 : ℕ)) ∧
      (pathLaw (H 1) (hp 1) x).map (fun f => fun i => PathSpace.eval (times i) f) =
        (H (k+1 : ℕ) x).map (fun f => fun i => PathSpace.eval (times i) f) := by
  let K : ℕ := Finset.univ.sup (fun i => ⌊(times i : ℝ)⌋₊)
  let s : Finset ℝ≥0 := insert 1 (Finset.univ.image fun i => fractionalTime (times i))
  have hs1 : (1 : ℝ≥0) ∈ s := Finset.mem_insert_self _ _
  have hsB (v : s) : v.val ≤ 1 := by
    rcases Finset.mem_insert.mp v.property with he | he
    · exact he.le
    · obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp he
      rw [← hi']
      exact (fractionalTime_lt_one (times i)).le
  have hsne : s.Nonempty := ⟨1,hs1⟩
  obtain ⟨m,hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hsne)
  let e : Fin (m+1) ≃o s := s.orderIsoOfFin hcard
  let u : Fin (m+1) → ℝ≥0 := fun j => (e j).val
  have hu : Monotone u := fun i j hij => e.monotone hij
  have hend : u (Fin.last m) = 1 := by
    apply le_antisymm (hsB (e (Fin.last m)))
    let j := e.symm ⟨1,hs1⟩
    have hj : u j = 1 := by simp only [u,j,OrderIso.apply_symm_apply]
    rw [← hj]
    exact hu (Fin.le_last j)
  have hcover (i : ι) : ∃ l : Fin (gridEdges m K+1), gridTimes u K l = times i := by
    have hf : fractionalTime (times i) ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    let j := e.symm ⟨fractionalTime (times i),hf⟩
    have hj : u j = fractionalTime (times i) := by simp only [u,j,OrderIso.apply_symm_apply]
    obtain ⟨l,hl'⟩ := gridTimes_contains u K ⌊(times i : ℝ)⌋₊
      (Finset.le_sup (f := fun i => ⌊(times i : ℝ)⌋₊) (Finset.mem_univ i)) j
    exact ⟨l,hl'.trans (by rw [hj,floor_add_fractionalTime])⟩
  choose L hLtime using hcover
  have hbound (i : ι) : times i ≤ (K+1 : ℕ) := by
    rw [← hLtime i]
    exact (gridTimes_monotone u hu hend K (Fin.le_last _)).trans_eq (gridTimes_last u hend K)
  refine ⟨K,hbound,?_⟩
  let project : (Fin (gridEdges m K+1) → Option α) → ι → Option α := fun v i => v (L i)
  have hp' : Measurable project := Measurable.of_eval fun i => measurable_pi_apply (L i)
  have hg : Measurable (fun f : Segment α => fun l => PathSpace.eval (gridTimes u K l) f) :=
    Measurable.of_eval fun l => PathSpace.measurable_eval _
  have h := congrArg (fun μ : Measure (Fin (gridEdges m K+1) → Option α) => μ.map project)
    (grid_eval_law_eq H hp hi hl P hnn hfdd x u hu hend K)
  rw [Measure.map_map hp' hg,Measure.map_map hp' hg] at h
  have he : project ∘ (fun f : Segment α => fun l => PathSpace.eval (gridTimes u K l) f) =
      (fun f => fun i => PathSpace.eval (times i) f) := by
    funext f i
    change PathSpace.eval (gridTimes u K (L i)) f = PathSpace.eval (times i) f
    rw [hLtime i]
  rw [he] at h
  exact h

theorem pathLaw_fdd {m : ℕ}
    (x : α) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) (a : Fin (m+1) → α) :
    (pathLaw (H 1) (hp 1) x) (cylinder times a) =
      ENNReal.ofReal (DetStructures.fdd P (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  obtain ⟨k,hbound,he⟩ := finite_eval_eq_some_horizon H hp hi hl P hnn hfdd x times
  let v : Fin (m+1) → Option α := fun j => some (a j)
  have hm : Measurable (fun f : Segment α => fun j => PathSpace.eval (times j) f) :=
    Measurable.of_eval fun j => PathSpace.measurable_eval _
  have h := congrArg (fun μ : Measure (Fin (m+1) → Option α) => μ {v}) he
  rw [Measure.map_apply hm (measurableSet_singleton v),Measure.map_apply hm (measurableSet_singleton v)] at h
  have hset : (fun f => fun j => PathSpace.eval (times j) f) ⁻¹' {v} = cylinder times a := by
    ext f
    exact funext_iff
  rw [hset] at h
  rw [h]
  exact hfdd (k+1 : ℕ) x m times hmono (hbound (Fin.last m)) a


omit hi hl hnn hfdd [DiscreteTopology (Option α)] in
theorem eval_law_eq_of_live_cylinders (μ ν : Measure (Segment α))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (T : ℝ≥0)
    (hμ : ∀ᵐ f ∂μ, LiveThrough T f) (hν : ∀ᵐ f ∂ν, LiveThrough T f)
    (hc : ∀ (m : ℕ) (ts : Fin (m+1) → ℝ≥0), Monotone ts → ts (Fin.last m) ≤ T →
      ∀ a : Fin (m+1) → α, μ (cylinder ts a) = ν (cylinder ts a))
    {ι : Type*} [Fintype ι] (times : ι → ℝ≥0) (hT : ∀ i, times i ≤ T) :
    μ.map (fun f => fun i => PathSpace.eval (times i) f) =
      ν.map (fun f => fun i => PathSpace.eval (times i) f) := by
  let I := insert (0 : ℝ≥0) (Finset.univ.image times)
  have hI : I.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have hIbound (u : I) : u.val ≤ T := by
    rcases Finset.mem_insert.mp u.property with h0 | htime
    · rw [h0]
      exact zero_le
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp htime
      rw [← hi]
      exact hT i
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
  let e : Fin (m+1) ≃o I := I.orderIsoOfFin hm
  let ts : Fin (m+1) → ℝ≥0 := fun j => (e j).val
  let eval (f : Segment α) (j : Fin (m+1)) := PathSpace.eval (ts j) f
  have hmeas : Measurable eval := Measurable.of_eval fun j => PathSpace.measurable_eval (ts j)
  have hsorted : μ.map eval = ν.map eval := by
    apply Measure.ext_of_singleton
    intro v
    rw [Measure.map_apply hmeas (measurableSet_singleton v),
      Measure.map_apply hmeas (measurableSet_singleton v)]
    by_cases hv : ∀ j, v j ≠ none
    · have hex (j : Fin (m+1)) : ∃ y : α, v j = some y := by
        cases he : v j with
        | none => exact (hv j he).elim
        | some y => exact ⟨y,rfl⟩
      choose a ha using hex
      have he : eval ⁻¹' {v} = cylinder ts a := by
        ext f
        change (fun i => PathSpace.eval (ts i) f) = v ↔ ∀ i, PathSpace.eval (ts i) f = some (a i)
        simp only [funext_iff,ha]
      rw [he]
      exact hc m ts (fun i j hij => e.monotone hij) (hIbound (e (Fin.last m))) a
    · obtain ⟨j,hj⟩ := not_forall.mp hv
      have hnone : v j = none := not_not.mp hj
      have hsub : eval ⁻¹' {v} ⊆ {f | PathSpace.eval (ts j) f = none} := by
        intro f hf
        exact (congrFun hf j).trans hnone
      have hμ0 : μ {f | PathSpace.eval (ts j) f = none} = 0 := by
        have hm' := hμ.mono fun _ h => h (ts j) (ts j).2 (hIbound (e j))
        simpa only [not_not] using ae_iff.mp hm'
      have hν0 : ν {f | PathSpace.eval (ts j) f = none} = 0 := by
        have hm' := hν.mono fun _ h => h (ts j) (ts j).2 (hIbound (e j))
        simpa only [not_not] using ae_iff.mp hm'
      exact (measure_mono_null hsub hμ0).trans (measure_mono_null hsub hν0).symm
  let L (i : ι) : Fin (m+1) := e.symm
    ⟨times i,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let project (v : Fin (m+1) → Option α) (i : ι) := v (L i)
  have hm' : Measurable project := Measurable.of_eval fun i => measurable_pi_apply (L i)
  have he : project ∘ eval = (fun f : Segment α => fun i => PathSpace.eval (times i) f) := by
    funext f i
    change PathSpace.eval (ts (L i)) f = PathSpace.eval (times i) f
    simp only [ts,L,OrderIso.apply_symm_apply]
  have h := congrArg (fun μ : Measure (Fin (m+1) → Option α) => μ.map project) hsorted
  rw [Measure.map_map hm' hmeas,Measure.map_map hm' hmeas,he] at h
  exact h

/-- Any finite observation vector below the prescribed horizon agrees with
that horizon law. The observations may repeat or appear in any order. -/
theorem pathLaw_finite_eval_eq_horizon (x : α) (T : ℝ≥0)
    {ι : Type*} [Fintype ι] (times : ι → ℝ≥0) (hT : ∀ i, times i ≤ T) :
    (pathLaw (H 1) (hp 1) x).map (fun f => fun i => PathSpace.eval (times i) f) =
      (H T x).map (fun f => fun i => PathSpace.eval (times i) f) := by
  let := hp T x
  have hμ : ∀ᵐ f ∂pathLaw (H 1) (hp 1) x, LiveThrough T f :=
    (ae_path_live (H 1) (hp 1) hi (hl 1) x).mono fun _ h t ht _ => h t ht
  apply eval_law_eq_of_live_cylinders _ _ T hμ (hl T x) _ times hT
  intro m ts hmono hb a
  exact (pathLaw_fdd H hp hi hl P hnn hfdd x ts hmono a).trans (hfdd T x m ts hmono hb a).symm

/-- Equality of measures on the entire closed horizon evaluation space,
including time zero and the terminal time. -/
theorem pathLaw_restriction_eq_horizon (x : α) (T : ℝ≥0) :
    (pathLaw (H 1) (hp 1) x).map (restrictPath T) = (H T x).map (restrictPath T) := by
  let μ := (pathLaw (H 1) (hp 1) x).map (restrictPath T)
  let ν := (H T x).map (restrictPath T)
  let := hp T x
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (restrictPath_measurable T).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (restrictPath_measurable T).aemeasurable).mpr inferInstance
  have hfinite (I : Finset (Set.Icc (0 : ℝ) (T : ℝ))) : μ.map I.restrict = ν.map I.restrict := by
    dsimp [μ,ν]
    rw [Measure.map_map (Finset.measurable_restrict _) (restrictPath_measurable T),
      Measure.map_map (Finset.measurable_restrict _) (restrictPath_measurable T)]
    let times : I → ℝ≥0 := fun i => ⟨i.val.val,i.val.property.1⟩
    exact pathLaw_finite_eval_eq_horizon H hp hi hl P hnn hfdd x T times
      (fun i => by exact_mod_cast i.val.property.2)
  change μ = ν
  apply ext_of_generate_finite (measurableCylinders (fun _ : Set.Icc (0 : ℝ) (T : ℝ) =>
    Option α)) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hA
    rw [MeasureTheory.cylinder,← Measure.map_apply (Finset.measurable_restrict _) hB,
      ← Measure.map_apply (Finset.measurable_restrict _) hB,hfinite]
  · exact measure_univ.trans measure_univ.symm

#print axioms grid_cylinder_mass_eq
#print axioms grid_eval_law_eq
#print axioms finite_eval_eq_some_horizon
#print axioms pathLaw_fdd
#print axioms pathLaw_finite_eval_eq_horizon
#print axioms pathLaw_restriction_eq_horizon
end KM.DoobUnitPathChainFiniteHistory
