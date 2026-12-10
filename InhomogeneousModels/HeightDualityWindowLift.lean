module

public import InhomogeneousModels.HeightDualityBirthWindowBounds
public import InhomogeneousModels.HeightDualityWindowCylinders
public import InhomogeneousModels.HeightDualityPathMeasureExt

/-! Live square-window tests determine the full path law when every queried
array is stable almost surely. The reduction uses countable partition columns;
no uncountable intersection of path regularity events is required. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

local instance : MeasurableSingletonClass FiniteColumn := ⟨fun _ => trivial⟩

/-- Stable observations identify the complete columns with a live finite atom. -/
theorem observe_live_iff_columns {K R : ℕ} (x : InfiniteArray) (hx : Stable x)
    (w : Window K R R) :
    observe le_rfl (x.truncate (K+R))=some w ↔ columnsOnArray K x=w.cols := by
  let sx : StableArray := ⟨x,hx⟩
  rw [observe_truncate_eq_observeStable (K:=K) (L:=R) (D:=R) le_rfl sx,
    observeStable_eq_some_iff,columnsOnArray_of_stable K sx,funext_iff]
  rfl

def columnsHistory {τ : Type*} {m : ℕ} (K : ℕ) (times : Fin (m+1) → τ)
    (ω : τ → InfiniteArray) : Fin (m+1) → ColumnFamily K :=
  fun j => columnsOnArray K (ω (times j))

theorem measurable_columnsHistory {τ : Type*} {m : ℕ} (K : ℕ) (times : Fin (m+1) → τ) :
    Measurable (columnsHistory K times) :=
  Measurable.of_eval (fun j => (measurable_columnsOnArray K).comp (measurable_pi_apply (times j)))

/-- Equality of live square-window atoms implies equality of all finite joint
column observations. Stability is only assumed separately at each time. -/
theorem columnsHistory_law_eq_of_live_square_cylinders {τ : Type*} [LinearOrder τ]
    (μ ν : Measure (τ → InfiniteArray))
    (hμ : ∀ t, ∀ᵐ ω ∂μ, Stable (ω t)) (hν : ∀ t, ∀ᵐ ω ∂ν, Stable (ω t))
    (hwin : ∀ (K R m : ℕ) (times : Fin (m+1) → τ) (w : Fin (m+1) → Window K R R),
      Monotone times → μ (cylinder times (fun j => some (w j))) =
        ν (cylinder times (fun j => some (w j))))
    (K m : ℕ) (times : Fin (m+1) → τ) (htimes : Monotone times) :
    μ.map (columnsHistory K times) = ν.map (columnsHistory K times) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_columnsHistory K times) (measurableSet_singleton a),
    Measure.map_apply (measurable_columnsHistory K times) (measurableSet_singleton a)]
  have hpre : columnsHistory K times ⁻¹' {a} =
      {ω | ∀ j, columnsOnArray K (ω (times j))=a j} := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,columnsHistory,funext_iff]
  rw [hpre]
  have hsμ : ∀ᵐ ω ∂μ, ∀ j : Fin (m+1), Stable (ω (times j)) :=
    ae_all_iff.mpr (fun j => hμ (times j))
  have hsν : ∀ᵐ ω ∂ν, ∀ j : Fin (m+1), Stable (ω (times j)) :=
    ae_all_iff.mpr (fun j => hν (times j))
  by_cases hex : ∃ ω : τ → InfiniteArray, (∀ j : Fin (m+1), Stable (ω (times j))) ∧
      ∀ j, columnsOnArray K (ω (times j))=a j
  · obtain ⟨rep,hrep,ha⟩ := hex
    let xs : Fin (m+1) → StableArray := fun j => ⟨rep (times j),hrep j⟩
    obtain ⟨L,D,hLD⟩ := finiteFamily_bounded xs K
    choose w hw using hLD
    let R := max L D
    let ws : Fin (m+1) → Window K R R := fun j =>
      (w j).enlarge (le_max_left L D) (le_max_right L D)
    have hcols (j : Fin (m+1)) : (ws j).cols=a j := by
      funext i
      have he := (observeStable_eq_some_iff (xs j) (w j)).1 (hw j) i
      have haj := ha j
      rw [columnsOnArray_of_stable K (xs j)] at haj
      exact he.symm.trans (congrFun haj i)
    have heμ : {ω | ∀ j, columnsOnArray K (ω (times j))=a j} =ᵐ[μ]
        cylinder times (fun j => some (ws j)) := by
      filter_upwards [hsμ] with ω hω
      apply propext
      change (∀ j, columnsOnArray K (ω (times j))=a j) ↔
        ∀ j, observe le_rfl ((ω (times j)).truncate (K+R))=some (ws j)
      apply forall_congr'
      intro j
      rw [observe_live_iff_columns _ (hω j),hcols j]
    have heν : {ω | ∀ j, columnsOnArray K (ω (times j))=a j} =ᵐ[ν]
        cylinder times (fun j => some (ws j)) := by
      filter_upwards [hsν] with ω hω
      apply propext
      change (∀ j, columnsOnArray K (ω (times j))=a j) ↔
        ∀ j, observe le_rfl ((ω (times j)).truncate (K+R))=some (ws j)
      apply forall_congr'
      intro j
      rw [observe_live_iff_columns _ (hω j),hcols j]
    exact (measure_congr heμ).trans ((hwin K R m times ws htimes).trans (measure_congr heν).symm)
  · have hnμ : {ω | ∀ j, columnsOnArray K (ω (times j))=a j} =ᵐ[μ] ∅ := by
      filter_upwards [hsμ] with ω hω
      apply propext
      change (∀ j, columnsOnArray K (ω (times j))=a j) ↔ False
      exact iff_false_intro (fun h => hex ⟨ω,hω,h⟩)
    have hnν : {ω | ∀ j, columnsOnArray K (ω (times j))=a j} =ᵐ[ν] ∅ := by
      filter_upwards [hsν] with ω hω
      apply propext
      change (∀ j, columnsOnArray K (ω (times j))=a j) ↔ False
      exact iff_false_intro (fun h => hex ⟨ω,hω,h⟩)
    rw [measure_congr hnμ,measure_congr hnν,measure_empty,measure_empty]

/-- Reconstruct a finite particle prefix from its first N column partitions. -/
def columnsRaw (N : ℕ) (c : ColumnFamily N) : RawArray N :=
  fun n i => i.val+(c ⟨i.val,by have := i.isLt; have := n.isLt; omega⟩).value (n.val-i.val)

def decodeColumns (N : ℕ) (c : ColumnFamily N) : Array N :=
  if hc : Legal (columnsRaw N c) then ⟨columnsRaw N c,hc⟩ else packed N

theorem decodeColumns_of_stable (N : ℕ) (x : InfiniteArray) (hx : Stable x) :
    decodeColumns N (columnsOnArray N x)=x.truncate N := by
  let sx : StableArray := ⟨x,hx⟩
  have he : columnsRaw N (columnsOnArray N x)=(x.truncate N).val := by
    rw [columnsOnArray_of_stable N sx]
    funext n i
    exact (particle_eq_column_at x n.val i).symm
  unfold decodeColumns
  rw [he,dite_eq_left (x.truncate N).property]

/-- The full finite-depth cylinders are determined by live square-window tests. -/
theorem depth_cylinders_eq_of_live_square_cylinders {τ : Type*} [LinearOrder τ]
    (μ ν : Measure (τ → InfiniteArray))
    (hμ : ∀ t, ∀ᵐ ω ∂μ, Stable (ω t)) (hν : ∀ t, ∀ᵐ ω ∂ν, Stable (ω t))
    (hwin : ∀ (K R m : ℕ) (times : Fin (m+1) → τ) (w : Fin (m+1) → Window K R R),
      Monotone times → μ (cylinder times (fun j => some (w j))) =
        ν (cylinder times (fun j => some (w j))))
    (N m : ℕ) (times : Fin (m+1) → τ) (states : Fin (m+1) → Array N) (htimes : Monotone times) :
    μ {ω | ∀ j, (ω (times j)).truncate N=states j} =
      ν {ω | ∀ j, (ω (times j)).truncate N=states j} := by
  let obs : (τ → InfiniteArray) → (Fin (m+1) → Array N) := fun ω j => (ω (times j)).truncate N
  have hobs : Measurable obs := Measurable.of_eval fun j =>
    (measurable_truncateArray N).comp (measurable_pi_apply (times j))
  let dec : (Fin (m+1) → ColumnFamily N) → (Fin (m+1) → Array N) := fun c j => decodeColumns N (c j)
  have hdec : Measurable dec := measurable_of_countable _
  have heμ : obs =ᵐ[μ] dec ∘ columnsHistory N times := by
    have hs : ∀ᵐ ω ∂μ, ∀ j : Fin (m+1), Stable (ω (times j)) := ae_all_iff.mpr (fun j => hμ (times j))
    filter_upwards [hs] with ω hω
    funext j
    exact (decodeColumns_of_stable N (ω (times j)) (hω j)).symm
  have heν : obs =ᵐ[ν] dec ∘ columnsHistory N times := by
    have hs : ∀ᵐ ω ∂ν, ∀ j : Fin (m+1), Stable (ω (times j)) := ae_all_iff.mpr (fun j => hν (times j))
    filter_upwards [hs] with ω hω
    funext j
    exact (decodeColumns_of_stable N (ω (times j)) (hω j)).symm
  have hm : μ.map obs=ν.map obs := by
    rw [Measure.map_congr heμ,Measure.map_congr heν,
      ← Measure.map_map hdec (measurable_columnsHistory N times),
      ← Measure.map_map hdec (measurable_columnsHistory N times),
      columnsHistory_law_eq_of_live_square_cylinders μ ν hμ hν hwin N m times htimes]
  have he : obs ⁻¹' {states}={ω | ∀ j, (ω (times j)).truncate N=states j} := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,obs,funext_iff]
  rw [← he,← Measure.map_apply hobs (measurableSet_singleton states),hm,
    Measure.map_apply hobs (measurableSet_singleton states)]

/-- Full arbitrary-time array laws are determined by ordered live square-window
atom tests, assuming only fixed-time stable support. -/
theorem pathMeasure_eq_of_live_square_cylinders {τ : Type*} [LinearOrder τ] [Inhabited τ]
    (μ ν : Measure (τ → InfiniteArray)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ t, ∀ᵐ ω ∂μ, Stable (ω t)) (hν : ∀ t, ∀ᵐ ω ∂ν, Stable (ω t))
    (hwin : ∀ (K R m : ℕ) (times : Fin (m+1) → τ) (w : Fin (m+1) → Window K R R),
      Monotone times → μ (cylinder times (fun j => some (w j))) =
        ν (cylinder times (fun j => some (w j)))) : μ=ν :=
  arrayPathMeasure_eq_of_depth_cylinders μ ν
    (depth_cylinders_eq_of_live_square_cylinders μ ν hμ hν hwin)

end InhomogeneousModels.HeightDualityBirthWindow
