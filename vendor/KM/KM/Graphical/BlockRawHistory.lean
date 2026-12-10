module

public import KM.Graphical.BlockRawKernel

/-! Actual finite-history probabilities of the raw two-level process,
including histories after killing. Their lower histories have exactly the
killed Karlin–McGregor transition probabilities. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawHistory
open BlockKernels BlockRawKernel

variable {α β : Type*}

/-- Sample the successive states at the prescribed nonnegative durations.
The initial state is fixed and is excluded from the returned finite list. -/
def historyPMF (P : ℝ≥0 → α → PMF α) (x : α) : List ℝ≥0 → PMF (List α)
  | [] => PMF.pure []
  | t :: ts => (P t x).bind fun y => (historyPMF P y ts).map (List.cons y)

@[simp] theorem historyPMF_nil (P : ℝ≥0 → α → PMF α) (x : α) :
    historyPMF P x [] = PMF.pure [] := rfl

theorem historyPMF_map (P : ℝ≥0 → α → PMF α) (Q : ℝ≥0 → β → PMF β)
    (f : α → β) (hPQ : ∀ t x, (P t x).map f = Q t (f x)) (x : α)
    (ts : List ℝ≥0) :
    (historyPMF P x ts).map (List.map f) = historyPMF Q (f x) ts := by
  induction ts generalizing x with
  | nil => simp [historyPMF, PMF.pure_map]
  | cons t ts ih =>
    simp only [historyPMF, PMF.map_bind]
    rw [← hPQ, PMF.bind_map]
    congr 1
    funext y
    rw [PMF.map_comp]
    have he : List.map f ∘ List.cons y = List.cons (f y) ∘ List.map f := by
      funext L
      rfl
    rw [he, ← PMF.map_comp, ih]
    rfl

theorem map_cons_apply (p : PMF (List α)) (x y : α) (L : List α) :
    (p.map (List.cons x)) (y :: L) = if y = x then p L else 0 := by
  rw [PMF.map_apply]
  by_cases h : y = x
  · subst y
    simp only [List.cons.injEq, true_and]
    rw [tsum_eq_single L]
    · simp
    · intro K hK
      simp [Ne.symm hK]
  · simp [List.cons.injEq, h]

@[simp] theorem historyPMF_cons_mass (P : ℝ≥0 → α → PMF α) (x y : α)
    (t : ℝ≥0) (ts : List ℝ≥0) (L : List α) :
    historyPMF P x (t :: ts) (y :: L) = P t x y * historyPMF P y ts L := by
  rw [historyPMF, PMF.bind_apply]
  simp_rw [map_cons_apply]
  rw [tsum_eq_single y]
  · simp
  · intro z hz
    simp [Ne.symm hz]

/-- Remove an observation by joining its two neighboring durations. At the
last observation the trailing duration is simply discarded. -/
def eraseDuration : ℕ → List ℝ≥0 → List ℝ≥0
  | _, [] => []
  | 0, [_] => []
  | 0, s :: t :: ts => (s+t) :: ts
  | i+1, s :: ts => s :: eraseDuration i ts

/-- Every finite-history law projects to the law on any observation grid
obtained by deleting one time. The proof uses normalization and CK only. -/
theorem historyPMF_erase (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (ts : List ℝ≥0) (i : ℕ) :
    (historyPMF P x ts).map (fun L => L.eraseIdx i) =
      historyPMF P x (eraseDuration i ts) := by
  induction i generalizing x ts with
  | zero =>
    cases ts with
    | nil => simp [historyPMF, eraseDuration, PMF.pure_map]
    | cons s ts =>
      cases ts with
      | nil =>
        simp [historyPMF, eraseDuration, PMF.pure_map, PMF.map_bind, PMF.bind_const]
      | cons t ts =>
        simp only [historyPMF, eraseDuration, PMF.map_bind]
        have he (y : α) : (fun L : List α => L.eraseIdx 0) ∘ List.cons y = id := by
          funext L
          rfl
        simp only [PMF.map_comp, ← Function.comp_assoc, he, Function.id_comp]
        rw [← PMF.bind_bind, hcomp]
  | succ i ih =>
    cases ts with
    | nil => simp [historyPMF, eraseDuration, PMF.pure_map]
    | cons s ts =>
      simp only [historyPMF, eraseDuration, PMF.map_bind]
      congr 1
      funext y
      rw [PMF.map_comp]
      have he : (fun L : List α => L.eraseIdx (i+1)) ∘ List.cons y =
          List.cons y ∘ (fun L : List α => L.eraseIdx i) := by
        funext L
        exact List.eraseIdx_cons_succ
      rw [he, ← PMF.map_comp, ih]

/-- The complete Up finite-history probability, including cemetery states. -/
def upHistory (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (UpState R n)) (ts : List ℝ≥0) : PMF (List (Option (UpState R n))) :=
  historyPMF (upRow R hA) a ts

/-- The complete Same finite-history probability, including cemetery states. -/
def sameHistory (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (SameState R n)) (ts : List ℝ≥0) : PMF (List (Option (SameState R n))) :=
  historyPMF (sameRow R hA) a ts

/-- The exact lower-row law on every finite observation history. -/
theorem upHistory_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (UpState R n)) (ts : List ℝ≥0) :
    (upHistory R hA a ts).map (List.map (Option.map UpState.y)) =
      historyPMF (lowerRow R hA true) (a.map UpState.y) ts :=
  historyPMF_map _ _ _ (upRow_lower R hA) a ts

theorem sameHistory_lower (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (SameState R n)) (ts : List ℝ≥0) :
    (sameHistory R hA a ts).map (List.map (Option.map SameState.y)) =
      historyPMF (lowerRow R hA false) (a.map SameState.y) ts :=
  historyPMF_map _ _ _ (sameRow_lower R hA) a ts

theorem upHistory_erase (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (UpState R n)) (ts : List ℝ≥0) (i : ℕ) :
    (upHistory R hA a ts).map (fun L => L.eraseIdx i) =
      upHistory R hA a (eraseDuration i ts) :=
  historyPMF_erase _ (upRow_bind R hA) a ts i

theorem sameHistory_erase (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : Option (SameState R n)) (ts : List ℝ≥0) (i : ℕ) :
    (sameHistory R hA a ts).map (fun L => L.eraseIdx i) =
      sameHistory R hA a (eraseDuration i ts) :=
  historyPMF_erase _ (sameRow_bind R hA) a ts i

end KM.Graphical.BlockRawHistory
