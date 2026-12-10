module
public import DetStructures.Correlations.Series
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Genuine finite coordinate cutoffs of a countable square-array probability. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter
namespace DetStructures.CorrelationReduction

def boundedBy {N : ℕ} (B : ℕ) (a : State N) : Prop := ∀ r i, a r i < B

def cutoffSum {N : ℕ} (f : State N → ℝ) (B : ℕ) : ℝ :=
  ∑ a : FiniteBox N B, f (unbox a)

theorem cutoffSum_eq_tsum {N : ℕ} (f : State N → ℝ) (B : ℕ) :
    cutoffSum f B = ∑' a : State N, if boundedBy B a then f a else 0 := by
  let g : State N → ℝ := fun a => if boundedBy B a then f a else 0
  have hz (a : State N) (ha : a ∉ Set.range (@unbox N B)) : g a = 0 := by
    apply ite_eq_right
    exact fun h => ha ((mem_range_unbox a).mpr h)
  have he (a : FiniteBox N B) : g (unbox a) = f (unbox a) := by
    exact ite_eq_left (fun r i => (a r i).isLt)
  have hs := ((unbox_injective N B).hasSum_iff hz).mp (hasSum_fintype (g ∘ unbox))
  change cutoffSum f B = ∑' a, g a
  rw [hs.tsum_eq]
  simp only [Function.comp_apply, he]
  rfl

theorem eventually_bounded {N : ℕ} (a : State N) : ∀ᶠ B : ℕ in atTop, boundedBy B a := by
  let C := (∑ r, ∑ i, a r i) + 1
  filter_upwards [eventually_ge_atTop C] with B hB
  intro r i
  have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (a r j)) (Finset.mem_univ i)
  have hr := Finset.single_le_sum (fun s _ => Nat.zero_le (∑ j, a s j)) (Finset.mem_univ r)
  dsimp only [C] at hB
  omega

theorem cutoffSum_tendsto {N : ℕ} {f w : State N → ℝ}
    (hw : Summable w) (hf : ∀ a, ‖f a‖ ≤ w a) :
    Tendsto (cutoffSum f) atTop (𝓝 (∑' a, f a)) := by
  have he : cutoffSum f = fun B => ∑' a : State N, if boundedBy B a then f a else 0 :=
    funext (cutoffSum_eq_tsum f)
  rw [he]
  apply tendsto_tsum_of_dominated_convergence hw
  · intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_bounded a] with B hB
    exact (ite_eq_left hB).symm
  · apply Eventually.of_forall
    intro B a
    by_cases hb : boundedBy B a
    · simpa only [ite_eq_left hb] using hf a
    · simp only [ite_eq_right hb, norm_zero]
      exact (norm_nonneg (f a)).trans (hf a)

def cutoffMass {N : ℕ} (w : State N → ℝ) (B : ℕ) : ℝ := cutoffSum w B

def cutoffProbability {N : ℕ} (w : State N → ℝ) (P : State N → Prop) (B : ℕ) : ℝ :=
  cutoffSum (fun a => if P a then w a else 0) B / cutoffMass w B

theorem cutoffMass_tendsto_one {N : ℕ} {w : State N → ℝ} (hw : CountingProbability w) :
    Tendsto (cutoffMass w) atTop (𝓝 1) := by
  change Tendsto (cutoffSum w) atTop (𝓝 1)
  simpa only [hw.2.2] using
    cutoffSum_tendsto hw.2.1 (fun a => le_of_eq (Real.norm_of_nonneg (hw.1 a)))

theorem cutoffMass_eventually_pos {N : ℕ} {w : State N → ℝ} (hw : CountingProbability w) :
    ∀ᶠ B in atTop, 0 < cutoffMass w B :=
  (cutoffMass_tendsto_one hw).eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))

theorem cutoffProbability_tendsto {N : ℕ} {w : State N → ℝ}
    (hw : CountingProbability w) (P : State N → Prop) :
    Tendsto (cutoffProbability w P) atTop (𝓝 (∑' a, if P a then w a else 0)) := by
  have hnum := cutoffSum_tendsto hw.2.1 (f := fun a => if P a then w a else 0) (by
    intro a
    by_cases h : P a <;> simp [h, Real.norm_of_nonneg (hw.1 a), hw.1 a])
  have hden := cutoffMass_tendsto_one hw
  change Tendsto (fun B => cutoffSum (fun a => if P a then w a else 0) B / cutoffMass w B)
    atTop (𝓝 _)
  have hh := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at hh
  apply hh.congr'
  exact Eventually.of_forall fun B => rfl

end DetStructures.CorrelationReduction
