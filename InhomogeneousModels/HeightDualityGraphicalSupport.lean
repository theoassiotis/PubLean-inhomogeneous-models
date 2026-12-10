module

public import InhomogeneousModels.HeightDualityClocks
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The probabilistic stopping criterion from §11, stated for explicit
independent dominating diagonal triggers. Connecting these triggers to a
particular graphical process remains a separate construction obligation. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal
namespace InhomogeneousModels.HeightDuality

/-- A legal column is eventually packed exactly when it has one packed particle. -/
theorem stable_iff_column_zero (x : InfiniteArray) :
    Stable x ↔ ∀ i : ℕ, ∃ r : ℕ, columnValue x i r = 0 := by
  constructor
  · intro hx i
    obtain ⟨N,hN⟩ := (stable_iff_all x).1 hx i
    refine ⟨N,?_⟩
    have he := hN (i+N) (by omega) (by omega)
    simp only [columnValue,he,Nat.sub_self]
  · intro hx i _
    obtain ⟨r,hr⟩ := hx i
    refine ⟨i+r, fun n hin hn => ?_⟩
    have he := columnValue_antitone x i (show r ≤ n-i by omega)
    rw [hr] at he
    have hp := particle_eq_column_at x n ⟨i,by omega⟩
    change x.data n ⟨i,by omega⟩ = i + columnValue x i (n-i) at hp
    omega

/-- Stability passes backwards under coordinatewise increasing dynamics. -/
theorem stable_of_le {x y : InfiniteArray}
    (hle : ∀ n (i : Fin (n+1)), x.data n i ≤ y.data n i) (hy : Stable y) : Stable x := by
  intro i hi
  obtain ⟨N,hN⟩ := hy i hi
  refine ⟨N,fun n hin hn => ?_⟩
  have he := hN n hin hn
  have hl := hle n ⟨i,by omega⟩
  have hb := index_le_particle x n ⟨i,by omega⟩
  change i ≤ x.data n ⟨i,by omega⟩ at hb
  omega

/-- Independent diagonal triggers with uniformly subunit success probability
cannot all occur in any infinite tail. -/
theorem measure_tail_all_triggers_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Set Ω) (hA : iIndepSet A μ)
    (p : ℝ≥0∞) (hp : p < 1) (hbound : ∀ n, μ (A n) ≤ p) (N : ℕ) :
    μ (⋂ n : ℕ, A (N+n)) = 0 := by
  have hshift : iIndepSet (fun n : ℕ => A (N+n)) μ :=
    hA.precomp (g := fun n : ℕ => N+n) (fun _ _ h => Nat.add_left_cancel h)
  have hb (m : ℕ) : μ (⋂ n : ℕ, A (N+n)) ≤ p^m := by
    calc
      _ ≤ μ (⋂ n ∈ Finset.range m, A (N+n)) := measure_mono (by
        intro ω hω
        simp only [Set.mem_iInter] at hω ⊢
        exact fun n _ => hω n)
      _ = ∏ n ∈ Finset.range m, μ (A (N+n)) := hshift.meas_biInter _
      _ ≤ ∏ _n ∈ Finset.range m, p := Finset.prod_le_prod' (fun _ _ => hbound _)
      _ = p^m := by simp
  apply le_antisymm ?_ bot_le
  exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) (Eventually.of_forall hb)

/-- Almost surely there is a nonringing diagonal after every prescribed
initial boundary. This is the source's fixed-time tail estimate. -/
theorem ae_exists_untriggered_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Set Ω) (hA : iIndepSet A μ)
    (p : ℝ≥0∞) (hp : p < 1) (hbound : ∀ n, μ (A n) ≤ p) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∃ r : ℕ, N ≤ r ∧ ω ∉ A r := by
  have hz := measure_tail_all_triggers_eq_zero μ A hA p hp hbound N
  have hg : ∀ᵐ ω ∂μ, ω ∉ ⋂ n : ℕ, A (N+n) := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using hz
  filter_upwards [hg] with ω hω
  by_contra hn
  push_neg at hn
  apply hω
  simp only [Set.mem_iInter]
  intro n
  exact hn (N+n) (by omega)

/-- Fixed-time stability follows from the exact graphical trigger implication.
A(i,r) is a dominating event that at least one of the first i+1 clocks on
shifted diagonal r has rung; independence is only required across diagonals. -/
theorem stable_ae_of_independent_triggers {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → InfiniteArray) (A : ℕ → ℕ → Set Ω)
    (N : ℕ → ℕ) (p : ℕ → ℝ≥0∞) (hp : ∀ i, p i < 1)
    (hA : ∀ i, iIndepSet (A i) μ) (hbound : ∀ i r, μ (A i r) ≤ p i)
    (htrigger : ∀ ω i r, N i ≤ r → 0 < columnValue (X ω) i r → ω ∈ A i r) :
    ∀ᵐ ω ∂μ, Stable (X ω) := by
  have hall : ∀ᵐ ω ∂μ, ∀ i : ℕ, ∃ r : ℕ, N i ≤ r ∧ ω ∉ A i r := by
    rw [ae_all_iff]
    intro i
    exact ae_exists_untriggered_tail μ (A i) (hA i) (p i) (hp i) (hbound i) (N i)
  filter_upwards [hall] with ω hω
  apply (stable_iff_column_zero (X ω)).2
  intro i
  obtain ⟨r,hr,hn⟩ := hω i
  refine ⟨r,?_⟩
  by_contra hz
  exact hn (htrigger ω i r hr (Nat.pos_of_ne_zero hz))

/-- Countably many cofinal horizons and coordinate monotonicity upgrade the
fixed-time statement to simultaneous stability at every time, as in §11. -/
theorem stable_all_times_ae_of_cofinal {Ω τ : Type*} [MeasurableSpace Ω] [Preorder τ]
    (μ : Measure Ω) (X : Ω → τ → InfiniteArray) (horizon : ℕ → τ)
    (hcofinal : ∀ t, ∃ m, t ≤ horizon m)
    (hmono : ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → ∀ n (i : Fin (n+1)),
      (X ω s).data n i ≤ (X ω t).data n i)
    (hstable : ∀ m, ∀ᵐ ω ∂μ, Stable (X ω (horizon m))) :
    ∀ᵐ ω ∂μ, ∀ t, Stable (X ω t) := by
  have hs : ∀ᵐ ω ∂μ, ∀ m, Stable (X ω (horizon m)) := by
    rw [ae_all_iff]
    exact hstable
  filter_upwards [hmono,hs] with ω hm hs t
  obtain ⟨m,ht⟩ := hcofinal t
  exact stable_of_le (hm t (horizon m) ht) (hs m)

end InhomogeneousModels.HeightDuality
