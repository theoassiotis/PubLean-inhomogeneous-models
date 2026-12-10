module

public import KM.Graphical.BlockRawHistory
public import Mathlib.Data.Finset.Sort

/-! The raw Markov histories indexed by actual finite sets of physical times.
The increasing sort determines durations, and the probability is transported
to the function carrier on that finite set. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawFiniteLaw
open BlockRawKernel BlockRawHistory

variable {α : Type*}

def durations (s : ℝ≥0) : List ℝ≥0 → List ℝ≥0
  | [] => []
  | t :: ts => (t-s) :: durations t ts

@[simp] theorem durations_length (s : ℝ≥0) (ts : List ℝ≥0) :
    (durations s ts).length = ts.length := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => simp [durations, ih]

theorem durations_erase (s : ℝ≥0) (ts : List ℝ≥0) (i : ℕ)
    (hs : ∀ t ∈ ts, s ≤ t) (ht : ts.Pairwise (· ≤ ·)) :
    durations s (ts.eraseIdx i) = eraseDuration i (durations s ts) := by
  induction i generalizing s ts with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases ts with
      | nil => rfl
      | cons u ts =>
        simp only [List.eraseIdx_cons_zero, durations, eraseDuration]
        congr 1
        rw [add_comm]
        exact (tsub_add_tsub_cancel ((List.pairwise_cons.mp ht).1 u (by simp))
          (hs t (by simp))).symm
  | succ i ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [List.eraseIdx_cons_succ, durations, eraseDuration]
      rw [ih t ts ((List.pairwise_cons.mp ht).1) (List.pairwise_cons.mp ht).2]

def decode (x : α) : List ℝ≥0 → List α → ℝ≥0 → α
  | [], _, _ => x
  | _ :: _, [], _ => x
  | t :: ts, y :: ys, q => if q = t then y else decode x ts ys q

theorem decode_erase (x : α) (ts : List ℝ≥0) (ys : List α) (i : ℕ)
    (hn : ts.Nodup) (hlen : ys.length = ts.length) (q : ℝ≥0)
    (hq : q ∈ ts.eraseIdx i) :
    decode x ts ys q = decode x (ts.eraseIdx i) (ys.eraseIdx i) q := by
  induction i generalizing ts ys with
  | zero =>
    cases ts with
    | nil => simp at hq
    | cons t ts =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        have hqt : q ≠ t := by
          intro he
          subst q
          exact (List.nodup_cons.mp hn).1 hq
        simp [decode, hqt]
  | succ i ih =>
    cases ts with
    | nil => simp at hq
    | cons t ts =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        by_cases hqt : q = t
        · simp [decode, hqt]
        · simp only [List.eraseIdx_cons_succ, decode, hqt, ite_false]
          apply ih ts ys (List.nodup_cons.mp hn).2 (by simpa using hlen)
          simpa [List.eraseIdx_cons_succ, hqt] using hq

theorem historyPMF_support_length (P : ℝ≥0 → α → PMF α) (x : α)
    (ts : List ℝ≥0) (ys : List α) (hy : ys ∈ (historyPMF P x ts).support) :
    ys.length = ts.length := by
  induction ts generalizing x ys with
  | nil => simpa [historyPMF] using hy
  | cons t ts ih =>
    obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨zs, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    simpa using congrArg Nat.succ (ih y zs hz)

theorem pmf_map_congr (p : PMF α) {β : Type*} (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  apply PMF.ext
  intro b
  simp only [PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz := (PMF.apply_eq_zero_iff p a).mpr ha
    simp [hz]

/-- The actual finite-dimensional probability on the selected physical times. -/
def finitePMF (P : ℝ≥0 → α → PMF α) (x : α) (I : Finset ℝ≥0) : PMF (I → α) :=
  (historyPMF P x (durations 0 I.sort)).map fun ys i => decode x I.sort ys i.val

private theorem sort_erase (I : Finset ℝ≥0) (q : ℝ≥0) :
    (I.erase q).sort = I.sort.erase q := by
  have hn := (I.sort_nodup (· ≤ ·)).erase q
  have hfin : (I.sort.erase q).toFinset = I.erase q := by
    ext t
    by_cases ht : t = q
    · subst t
      simp [(I.sort_nodup (· ≤ ·)).not_mem_erase]
    · simp [List.mem_erase_of_ne ht, ht]
  rw [← hfin]
  exact (List.toFinset_sort (· ≤ ·) hn).mpr ((I.pairwise_sort (· ≤ ·)).erase q)

/-- Deleting a physical time projects the finite probability exactly. -/
theorem finitePMF_erase (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (I : Finset ℝ≥0) (q : ℝ≥0) :
    (finitePMF P x I).map (Finset.restrict₂ (π := fun _ : ℝ≥0 => α) (Finset.erase_subset q I)) =
      finitePMF P x (I.erase q) := by
  let i := I.sort.idxOf q
  have he : I.sort.eraseIdx i = (I.erase q).sort := by
    rw [List.eraseIdx_idxOf_eq_erase, sort_erase]
  have hd : durations 0 (I.erase q).sort = eraseDuration i (durations 0 I.sort) := by
    rw [← he, durations_erase 0 (I.sort (· ≤ ·)) i (fun t _ => t.2) (I.pairwise_sort (· ≤ ·))]
  unfold finitePMF
  rw [hd, ← historyPMF_erase P hcomp x _ i, PMF.map_comp, PMF.map_comp]
  apply pmf_map_congr
  intro ys hy
  funext t
  change decode x I.sort ys t.val = decode x (I.erase q).sort (ys.eraseIdx i) t.val
  rw [← he]
  apply decode_erase x (I.sort (· ≤ ·)) ys i (I.sort_nodup (· ≤ ·))
  · simpa using historyPMF_support_length P x (durations 0 (I.sort (· ≤ ·))) ys hy
  · rw [he]
    exact Finset.mem_sort (· ≤ ·) |>.mpr t.property

/-- All finite-time probabilities form a projective family. -/
theorem finitePMF_projective (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (I J : Finset ℝ≥0) (hJI : J ⊆ I) :
    (finitePMF P x I).map (Finset.restrict₂ (π := fun _ : ℝ≥0 => α) hJI) =
      finitePMF P x J := by
  induction I using Finset.strongInductionOn generalizing J
  rename_i I ih
  by_cases hIJ : I ⊆ J
  · have he := Finset.Subset.antisymm hIJ hJI
    subst J
    have hf : Finset.restrict₂ (π := fun _ : ℝ≥0 => α) hJI = id := rfl
    rw [hf, PMF.map_id]
  · obtain ⟨q, hqI, hqJ⟩ := Finset.not_subset.mp hIJ
    have hJE : J ⊆ I.erase q := by
      intro t ht
      exact Finset.mem_erase.mpr ⟨fun he => hqJ (he ▸ ht), hJI ht⟩
    calc
      _ = ((finitePMF P x I).map
          (Finset.restrict₂ (π := fun _ : ℝ≥0 => α) (Finset.erase_subset q I))).map
            (Finset.restrict₂ (π := fun _ : ℝ≥0 => α) hJE) := by
        rw [PMF.map_comp]
        rfl
      _ = (finitePMF P x (I.erase q)).map
            (Finset.restrict₂ (π := fun _ : ℝ≥0 => α) hJE) := by
        rw [finitePMF_erase P hcomp]
      _ = _ := ih (I.erase q) (Finset.erase_ssubset hqI) J hJE
theorem decode_map {β : Type*} (f : α → β) (x : α) (ts : List ℝ≥0) (ys : List α) (q : ℝ≥0) :
    decode (f x) ts (ys.map f) q = f (decode x ts ys q) := by
  induction ts generalizing ys with
  | nil => rfl
  | cons t ts ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, decode]
      by_cases h : q = t <;> simp [h, ih]

/-- Applying a state projection at every selected time preserves the actual
finite probabilities whenever the transition rows intertwine by that map. -/
theorem finitePMF_map {β : Type*} (P : ℝ≥0 → α → PMF α) (Q : ℝ≥0 → β → PMF β)
    (f : α → β) (hPQ : ∀ t x, (P t x).map f = Q t (f x))
    (x : α) (I : Finset ℝ≥0) :
    (finitePMF P x I).map (fun z i => f (z i)) = finitePMF Q (f x) I := by
  unfold finitePMF
  rw [PMF.map_comp, ← historyPMF_map P Q f hPQ, PMF.map_comp]
  congr 1
  funext ys i
  exact (decode_map f x (I.sort (· ≤ ·)) ys i.val).symm

end KM.Graphical.BlockRawFiniteLaw
