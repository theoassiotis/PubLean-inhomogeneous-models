module

public import DetStructures.Statements
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.Order.Cadlag

/-! Deterministic interpolation of an infinite update history at locally finite
epochs. The probability law of the epochs is supplied by the separate actual
exponential-clock construction, rather than assumed in these deterministic
lemmas. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open Filter Set
open scoped Topology
namespace DetStructures.Path

/-- Number of updates performed by time `t`; totalised at zero if the epochs
never exceed `t`. Epoch zero denotes the initial state. -/
def epochCount (S : ℕ → ℝ) (t : ℝ) : ℕ :=
  if h : ∃ n, t < S (n + 1) then Nat.find h else 0

theorem epochCount_lt_next (S : ℕ → ℝ) (t : ℝ)
    (h : ∃ n, t < S (n + 1)) : t < S (epochCount S t + 1) := by
  simpa only [epochCount, dite_eq_left h] using Nat.find_spec h

theorem epochCount_eq_of_between (S : ℕ → ℝ) (hS : StrictMono S)
    (t : ℝ) (n : ℕ) (hlo : S n ≤ t) (hhi : t < S (n + 1)) :
    epochCount S t = n := by
  have hex : ∃ k, t < S (k + 1) := ⟨n, hhi⟩
  rw [epochCount, dite_eq_left hex, Nat.find_eq_iff]
  refine ⟨hhi, ?_⟩
  intro k hk
  exact not_lt_of_ge ((hS.monotone (by omega : k + 1 ≤ n)).trans hlo)

theorem epochCount_epoch (S : ℕ → ℝ) (hS : StrictMono S) (n : ℕ) :
    epochCount S (S n) = n :=
  epochCount_eq_of_between S hS (S n) n le_rfl (hS (Nat.lt_succ_self n))

theorem epochCount_lower (S : ℕ → ℝ) (t : ℝ)
    (h0 : S 0 ≤ t) (h : ∃ n, t < S (n + 1)) :
    S (epochCount S t) ≤ t := by
  rw [epochCount, dite_eq_left h]
  by_cases hz : Nat.find h = 0
  · simpa [hz] using h0
  · have hm : Nat.find h - 1 < Nat.find h := by omega
    have hn := Nat.find_min h hm
    have he : Nat.find h - 1 + 1 = Nat.find h := by omega
    rw [he] at hn
    exact le_of_not_gt hn

theorem epochCount_mono (S : ℕ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (ht : ∃ n, t < S (n + 1)) : epochCount S s ≤ epochCount S t := by
  have hs : ∃ n, s < S (n + 1) :=
    ⟨epochCount S t, hst.trans_lt (epochCount_lt_next S t ht)⟩
  rw [epochCount, dite_eq_left hs]
  exact Nat.find_min' hs (hst.trans_lt (epochCount_lt_next S t ht))

/-- The interpolated history takes the post-update value at each epoch. -/
def interpolate {α : Type*} (S : ℕ → ℝ) (Z : ℕ → α) (t : ℝ) : α :=
  Z (epochCount S t)

theorem interpolate_epoch {α : Type*} (S : ℕ → ℝ) (Z : ℕ → α)
    (hS : StrictMono S) (n : ℕ) : interpolate S Z (S n) = Z n := by
  simp only [interpolate, epochCount_epoch S hS]

/-- Checking every real time is exactly checking every update through the
terminal clock count, including time zero and the terminal update. -/
theorem interpolate_survival_iff {α : Type*} (safe : α → Prop)
    (S : ℕ → ℝ) (Z : ℕ → α) (hS : StrictMono S) (h0 : S 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) (hex : ∃ n, t < S (n + 1)) :
    (∀ s, 0 ≤ s → s ≤ t → safe (interpolate S Z s)) ↔
      ∀ n, n ≤ epochCount S t → safe (Z n) := by
  constructor
  · intro h n hn
    have hlo : 0 ≤ S n := by rw [← h0]; exact hS.monotone (Nat.zero_le n)
    have hhi : S n ≤ t := (hS.monotone hn).trans
      (epochCount_lower S t (h0 ▸ ht) hex)
    simpa only [interpolate_epoch S Z hS n] using h (S n) hlo hhi
  · intro h s hs hst
    exact h _ (epochCount_mono S hst hex)

theorem epochCount_eq_zero_of_lt (S : ℕ → ℝ) {t : ℝ} (ht : t < S 1) :
    epochCount S t = 0 := by
  have h : ∃ n, t < S (n + 1) := ⟨0, ht⟩
  rw [epochCount, dite_eq_left h, Nat.find_eq_zero]
  exact ht

theorem epochCount_eq_right (S : ℕ → ℝ) {t u : ℝ}
    (hex : ∃ n, t < S (n + 1)) (htu : t ≤ u)
    (hu : u < S (epochCount S t + 1)) : epochCount S u = epochCount S t := by
  have hux : ∃ n, u < S (n + 1) := ⟨epochCount S t, hu⟩
  rw [epochCount, dite_eq_left hux, Nat.find_eq_iff]
  refine ⟨hu, ?_⟩
  intro k hk hku
  have hkt : k < Nat.find hex := by simpa only [epochCount, dite_eq_left hex] using hk
  exact Nat.find_min hex hkt (htu.trans_lt hku)

/-- Every interpolated history is càdlàg when epochs start at zero, increase
strictly and have no finite accumulation point. This is a path property, not
merely an assertion about its one-time distributions. -/
theorem interpolate_isCadlag {α : Type*} [TopologicalSpace α]
    (S : ℕ → ℝ) (Z : ℕ → α) (hS : StrictMono S) (h0 : S 0 = 0)
    (hex : ∀ t : ℝ, ∃ n, t < S (n + 1)) : IsCadlag (interpolate S Z) := by
  constructor
  · intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (epochCount_lt_next S t (hex t))] with u hu
    exact (congrArg Z (epochCount_eq_right S (hex t) hu.1.le hu.2)).symm
  · intro t
    by_cases ht : t ≤ 0
    · refine ⟨Z 0, tendsto_const_nhds.congr' ?_⟩
      have hfirst : t < S 1 := ht.trans_lt (by simpa [h0] using hS (by omega : 0 < 1))
      have hmem : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
      filter_upwards [hmem] with u hu
      exact (congrArg Z (epochCount_eq_zero_of_lt S (hu.trans hfirst))).symm
    · have ht0 : 0 ≤ t := (lt_of_not_ge ht).le
      let n := epochCount S t
      have hlo : S n ≤ t := epochCount_lower S t (h0 ▸ ht0) (hex t)
      by_cases he : S n = t
      · have hn : 0 < n := by
          by_contra hn
          have : n = 0 := by omega
          simp only [this, h0] at he
          exact ht he.symm.le
        refine ⟨Z (n - 1), tendsto_const_nhds.congr' ?_⟩
        have hprev : S (n - 1) < t := by rw [← he]; exact hS (by omega)
        filter_upwards [Ioo_mem_nhdsLT hprev] with u hu
        have hnext : n - 1 + 1 = n := by omega
        have hc := epochCount_eq_of_between S hS u (n - 1) hu.1.le
          (by simpa only [hnext, he] using hu.2)
        exact (congrArg Z hc).symm
      · have hlt : S n < t := lt_of_le_of_ne hlo he
        refine ⟨Z n, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
        have hc := epochCount_eq_of_between S hS u n hu.1.le
          (hu.2.trans (epochCount_lt_next S t (hex t)))
        exact (congrArg Z hc).symm

end DetStructures.Path
