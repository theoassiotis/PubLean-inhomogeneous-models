module

public import KM.Graphical.BlockRawDomination
public import Mathlib.Data.List.Chain

/-! On every concrete finite raw history, a terminal live state implies
liveness at all preceding observations. This makes terminal survival and
the live-grid restriction equivalent in the finite-grid domination bound. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawNoResurrection
open BlockRawHistory BlockRawDomination

variable {α : Type*}

theorem history_support_absorbing (P : ℝ≥0 → Option α → PMF (Option α))
    (hNone : ∀ t, P t none = PMF.pure none) (x : Option α) (ts : List ℝ≥0)
    (ys : List (Option α)) (hy : ys ∈ (historyPMF P x ts).support) :
    List.IsChain (fun z w => z = none → w = none) (x::ys) := by
  induction ts generalizing x ys with
  | nil =>
    have he : ys = [] := by simpa [historyPMF] using hy
    subst ys
    exact List.isChain_singleton _
  | cons t ts ih =>
    obtain ⟨y, hy0, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨zs, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    apply List.isChain_cons_cons.mpr
    refine ⟨?_, ih y zs hz⟩
    intro hx
    subst x
    simpa only [hNone, PMF.mem_support_pure_iff] using hy0

theorem absorbing_chain_terminal_live (x : Option α) (ys : List (Option α))
    (hc : List.IsChain (fun z w : Option α => z = none → w = none) (x::ys))
    (hl : ys.getLastD x ≠ none) : x ≠ none ∧ ∀ y ∈ ys, y ≠ none := by
  induction ys generalizing x with
  | nil => exact ⟨hl, by simp⟩
  | cons y ys ih =>
    have hchain := List.isChain_cons_cons.mp hc
    have he : (y::ys).getLastD x = ys.getLastD y := by cases ys <;> rfl
    rw [he] at hl
    obtain ⟨hy, hys⟩ := ih y hchain.2 hl
    refine ⟨fun hx => hy (hchain.1 hx), ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hys z hz

theorem getLastD_live (x : Option α) (ys : List (Option α)) (hx : x ≠ none)
    (hy : ∀ y ∈ ys, y ≠ none) : ys.getLastD x ≠ none := by
  induction ys generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    have he : (y::ys).getLastD x = ys.getLastD y := by cases ys <;> rfl
    rw [he]
    exact ih y (hy y (by simp)) (fun z hz => hy z (by simp [hz]))

/-- The finite probability of hitting and being live at the terminal time
is exactly the live-grid restriction of the same hitting event. -/
theorem hit_survival_eq_live_grid (P : ℝ≥0 → Option α → PMF (Option α))
    (hNone : ∀ t, P t none = PMF.pure none) (a : α) (ts : List ℝ≥0)
    (hit : List (Option α) → Option α → Prop) (hist : List (Option α)) :
    probability (historyPMF P (some a) ts)
        (fun ys => hitsOn hit hist (some a) ys ∧ surviving (fun z => z ≠ none) (some a) ys) =
      probability (historyPMF P (some a) ts)
        (fun ys => hitsOn hit hist (some a) ys ∧ ∀ y ∈ ys, y ≠ none) := by
  unfold probability expect
  apply tsum_congr
  intro ys
  by_cases hy : ys ∈ (historyPMF P (some a) ts).support
  · have he : surviving (fun z => z ≠ none) (some a) ys ↔ ∀ y ∈ ys, y ≠ none := by
      refine ⟨fun h => (absorbing_chain_terminal_live _ _ (history_support_absorbing P hNone _ _ _ hy) h).2,
        fun h => getLastD_live _ _ (Option.some_ne_none a) h⟩
    simp only [he]
    split_ifs <;> rfl
  · have hz := (PMF.apply_eq_zero_iff _ _).mpr hy
    simp [hz]

end KM.Graphical.BlockRawNoResurrection
