module

public import InhomogeneousModels.HeightDualityDiscreteWindowPath
public import InhomogeneousModels.HeightDualityMeasurableColumns
public import Mathlib.MeasureTheory.Measure.Continuity

                                                                              
                                                                            
                                                                      
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityDiscreteWindowStability
open HeightDuality HeightDualityBirthWindow

/-- First K column partitions fit in the finite square M×M. This predicate is
defined for every legal infinite array, including those outside IA*. -/
def SquareLive (K M : ℕ) (x : InfiniteArray) : Prop :=
  ∀ i : Fin K, columnValue x i.val M = 0 ∧ columnValue x i.val 0 ≤ M

def squareObservation (K M : ℕ) (x : InfiniteArray) : Option (Window K M M) :=
  observe le_rfl (x.truncate (K+M))

theorem measurable_squareObservation (K M : ℕ) : Measurable (squareObservation K M) :=
  (measurable_of_countable (observe (K:=K) (L:=M) (D:=M) (N:=K+M) le_rfl)).comp
    (measurable_truncateArray (K+M))

theorem measurableSet_squareLive (K M : ℕ) : MeasurableSet {x : InfiniteArray | SquareLive K M x} := by
  simp only [SquareLive,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_eq_fun (measurable_columnValue i.val M) measurable_const).inter
      (measurableSet_le (measurable_columnValue i.val 0) measurable_const))

theorem squareObservation_live_iff (K M : ℕ) (x : InfiniteArray) :
    squareObservation K M x ≠ none ↔ SquareLive K M x := by
  have he : Fits (K:=K) (L:=M) (x.truncate (K+M)) M ↔ SquareLive K M x := by
    constructor <;> intro h i
    · have hi := h i
      rw [finiteValue_truncate _ _ _ _ (by have := i.isLt; omega),
        finiteValue_truncate _ _ _ _ (by have := i.isLt; omega)] at hi
      exact hi
    · have hi := h i
      rw [finiteValue_truncate _ _ _ _ (by have := i.isLt; omega),
        finiteValue_truncate _ _ _ _ (by have := i.isLt; omega)]
      exact hi
  unfold squareObservation
  rw [ne_eq,observe_eq_none_iff,not_not]
  exact he

theorem squareLive_mono (K : ℕ) (x : InfiniteArray) {M P : ℕ} (hMP : M ≤ P)
    (h : SquareLive K M x) : SquareLive K P x := by
  intro i
  have ht := columnValue_antitone x i.val hMP
  rw [(h i).1] at ht
  exact ⟨Nat.eq_zero_of_le_zero ht, (h i).2.trans hMP⟩

/-- Every source-stable first-column family fits some finite square, and the
converse recovers exactly Definition2.38 without an extra boundary condition. -/
theorem stable_iff_squareLive (x : InfiniteArray) : Stable x ↔ ∀ K : ℕ, ∃ M : ℕ, SquareLive K M x := by
  constructor
  · intro hx K
    let z : StableArray := ⟨x,hx⟩
    let M := ∑ i : Fin K, ((column z i.val).cutoff 0+(column z i.val).value 0)
    refine ⟨M,fun i => ?_⟩
    have hsum : (column z i.val).cutoff 0+(column z i.val).value 0 ≤ M :=
      Finset.single_le_sum (f := fun j : Fin K => (column z j.val).cutoff 0+(column z j.val).value 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have he := (column z i.val).lt_cutoff_iff 0 M
    change columnValue x i.val M = 0 ∧ columnValue x i.val 0 ≤ M
    change (column z i.val).value M = 0 ∧ (column z i.val).value 0 ≤ M
    omega
  · intro h
    apply (stable_iff_column_zero x).2
    intro i
    obtain ⟨M,hM⟩ := h (i+1)
    exact ⟨M,(hM ⟨i,by omega⟩).1⟩

/-- Equality of finite live atoms through a bijection gives equality of total
live probability; overflow masses need not be supplied as a separate premise. -/
theorem live_probability_eq_of_atoms {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) {K M : ℕ}
    (X : Ω → Option (Window K M M)) (Y : Ξ → Option (Window K M M))
    (hX : Measurable X) (hY : Measurable Y)
    (hatom : ∀ w : Window K M M, μ {ω | X ω = some w} = ν {η | Y η = some w.transpose}) :
    μ {ω | X ω ≠ none} = ν {η | Y η ≠ none} := by
  have hcoverX : {ω | X ω ≠ none} = ⋃ w : Window K M M, {ω | X ω = some w} := by
    ext ω
    cases he : X ω <;> simp [he]
  have hcoverY : {η | Y η ≠ none} = ⋃ w : Window K M M, {η | Y η = some w} := by
    ext η
    cases he : Y η <;> simp [he]
  have hdX : Pairwise (fun u v : Window K M M => Disjoint {ω | X ω = some u} {ω | X ω = some v}) := by
    intro u v huv
    exact (Set.disjoint_singleton.mpr (fun h => huv (Option.some.inj h))).preimage X
  have hdY : Pairwise (fun u v : Window K M M => Disjoint {η | Y η = some u} {η | Y η = some v}) := by
    intro u v huv
    exact (Set.disjoint_singleton.mpr (fun h => huv (Option.some.inj h))).preimage Y
  rw [hcoverX,hcoverY,measure_iUnion hdX (fun w => hX (measurableSet_singleton (some w))),
    measure_iUnion hdY (fun w => hY (measurableSet_singleton (some w)))]
  simp_rw [hatom]
  exact (Window.transposeEquiv (K:=K) (L:=M) (D:=M)).tsum_eq (fun w => ν {η | Y η = some w})

/-- Fixed-time IA* transfer from exactly the source square-window transpose
atom laws. The two actual probability spaces may be different. -/
theorem stable_ae_transfer_of_square_atoms {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → InfiniteArray) (Y : Ξ → InfiniteArray) (hX : Measurable X) (hY : Measurable Y)
    (hstable : ∀ᵐ η ∂ν, Stable (Y η))
    (hatom : ∀ K M (w : Window K M M),
      μ {ω | squareObservation K M (X ω) = some w} =
      ν {η | squareObservation K M (Y η) = some w.transpose}) :
    ∀ᵐ ω ∂μ, Stable (X ω) := by
  have hgood : ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ M : ℕ, SquareLive K M (X ω) := by
    rw [ae_all_iff]
    intro K
    let SX (M : ℕ) : Set Ω := {ω | SquareLive K M (X ω)}
    let SY (M : ℕ) : Set Ξ := {η | SquareLive K M (Y η)}
    have hmonoX : Monotone SX := fun M P hMP ω hω => squareLive_mono K (X ω) hMP hω
    have hmonoY : Monotone SY := fun M P hMP η hη => squareLive_mono K (Y η) hMP hη
    have hmass (M : ℕ) : μ (SX M) = ν (SY M) := by
      have h := live_probability_eq_of_atoms μ ν
        (fun ω => squareObservation K M (X ω)) (fun η => squareObservation K M (Y η))
        ((measurable_squareObservation K M).comp hX) ((measurable_squareObservation K M).comp hY) (hatom K M)
      simpa only [squareObservation_live_iff] using h
    have hνlive : ∀ᵐ η ∂ν, η ∈ ⋃ M : ℕ, SY M := by
      filter_upwards [hstable] with η hη
      obtain ⟨M,hM⟩ := (stable_iff_squareLive (Y η)).1 hη K
      exact Set.mem_iUnion.mpr ⟨M,hM⟩
    have hmX : MeasurableSet (⋃ M : ℕ, SX M) :=
      MeasurableSet.iUnion (fun M => hX (measurableSet_squareLive K M))
    have hmY : MeasurableSet (⋃ M : ℕ, SY M) :=
      MeasurableSet.iUnion (fun M => hY (measurableSet_squareLive K M))
    have hνone : ν (⋃ M : ℕ, SY M) = 1 := (mem_ae_iff_prob_eq_one hmY).1 hνlive
    have hμlive : μ (⋃ M : ℕ, SX M) = 1 := by
      calc
        _ = ⨆ M : ℕ, μ (SX M) := hmonoX.measure_iUnion
        _ = ⨆ M : ℕ, ν (SY M) := by simp_rw [hmass]
        _ = ν (⋃ M : ℕ, SY M) := hmonoY.measure_iUnion.symm
        _ = 1 := hνone
    have h := (mem_ae_iff_prob_eq_one hmX).2 hμlive
    filter_upwards [h] with ω hω
    obtain ⟨M,hM⟩ := Set.mem_iUnion.mp hω
    exact ⟨M,hM⟩
  filter_upwards [hgood] with ω hω
  exact (stable_iff_squareLive (X ω)).2 hω

/-- Countable integer observations turn the fixed-time transfer into the
simultaneous support assertion required in Proposition2.43. -/
theorem stable_paths_ae_transfer_of_square_atoms
    (μ ν : Measure (ℕ → InfiniteArray)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hstable : ∀ᵐ η ∂ν, ∀ t : ℕ, Stable (η t))
    (hatom : ∀ t K M (w : Window K M M),
      μ {ω | squareObservation K M (ω t) = some w} =
      ν {η | squareObservation K M (η t) = some w.transpose}) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, Stable (ω t) := by
  rw [ae_all_iff]
  intro t
  apply stable_ae_transfer_of_square_atoms μ ν (fun ω => ω t) (fun η => η t)
    (measurable_pi_apply t) (measurable_pi_apply t) ?_ (hatom t)
  filter_upwards [hstable] with η hη
  exact hη t

end InhomogeneousModels.HeightDualityDiscreteWindowStability
