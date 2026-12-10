module

public import KM.Dynamics
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-! Deterministic finite graphical skeleton for §2.2. The event list is
chronological and contains actual site/direction arrows. No random infinite
flow or all-real-time endpoint convention is asserted here. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace KM.Graphical.FiniteArrows

/-- One nearest-neighbour arrow on the bilateral lattice. -/
structure Arrow where
  site : ℤ
  direction : KM.Direction
  deriving DecidableEq

/-- An arrow moves exactly the particle standing at its source. -/
def update (a : Arrow) (x : ℤ) : ℤ :=
  if x = a.site then
    match a.direction with
    | .right => x + 1
    | .left => x - 1
  else x

theorem update_monotone (a : Arrow) : Monotone (update a) := by
  intro x y hxy
  cases a with
  | mk z dir =>
    cases dir <;> simp only [update] <;> split_ifs <;> omega

/-- Follow a finite list in chronological order, using the same arrows for
all starting points. -/
def run : List Arrow → ℤ → ℤ
  | [], x => x
  | a :: as, x => run as (update a x)

@[simp] theorem run_nil (x : ℤ) : run [] x = x := rfl
@[simp] theorem run_cons (a : Arrow) (as : List Arrow) (x : ℤ) :
    run (a :: as) x = run as (update a x) := rfl

theorem run_append (as bs : List Arrow) (x : ℤ) :
    run (as ++ bs) x = run bs (run as x) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, run_cons, ih]

theorem run_monotone (as : List Arrow) : Monotone (run as) := by
  induction as with
  | nil => exact monotone_id
  | cons a as ih => exact ih.comp (update_monotone a)

/-- Equality after a prefix persists through every common suffix. -/
theorem permanent_coalescence (as bs : List Arrow) {x y : ℤ}
    (hmeet : run as x = run as y) : run (as ++ bs) x = run (as ++ bs) y := by
  simp only [run_append, hmeet]

/-- The inverse-cut arrow, with the source shift of §2.2:
up at a becomes down at a; down at a becomes up at a-1. -/
def dualArrow (a : Arrow) : Arrow :=
  match a.direction with
  | .right => ⟨a.site, .left⟩
  | .left => ⟨a.site - 1, .right⟩

/-- Exact forward/backward noncrossing for one arrow, including its jump. -/
theorem update_le_iff (a : Arrow) (x y : ℤ) :
    update a x ≤ y ↔ x ≤ update (dualArrow a) y := by
  cases a with
  | mk z dir =>
    cases dir <;> simp only [dualArrow, update] <;> split_ifs <;> omega

@[simp] theorem dualArrow_right (x : ℤ) :
    dualArrow ⟨x, .right⟩ = ⟨x, .left⟩ := rfl

/-- Original down arrows at x+1 give dual up arrows at x. -/
@[simp] theorem dualArrow_left_succ (x : ℤ) :
    dualArrow ⟨x + 1, .left⟩ = ⟨x, .right⟩ := by
  simp [dualArrow]

/-- The backward inverse follows the shifted arrows in reverse order. -/
def dualRun (as : List Arrow) : ℤ → ℤ := run (as.reverse.map dualArrow)

@[simp] theorem dualRun_nil (y : ℤ) : dualRun [] y = y := rfl

@[simp] theorem dualRun_cons (a : Arrow) (as : List Arrow) (y : ℤ) :
    dualRun (a :: as) y = update (dualArrow a) (dualRun as y) := by
  simp [dualRun, List.reverse_cons, run_append, run]

/-- Reversing time reverses the order of composition. -/
theorem dualRun_append (as bs : List Arrow) (y : ℤ) :
    dualRun (as ++ bs) y = dualRun as (dualRun bs y) := by
  simp [dualRun, List.reverse_append, List.map_append, run_append]

/-- Noncrossing for arbitrary finite chronological arrow lists. -/
theorem run_le_iff (as : List Arrow) (x y : ℤ) :
    run as x ≤ y ↔ x ≤ dualRun as y := by
  induction as generalizing x y with
  | nil => rfl
  | cons a as ih =>
    rw [run_cons, ih, update_le_iff, dualRun_cons]

theorem dualRun_monotone (as : List Arrow) : Monotone (dualRun as) :=
  run_monotone _

/-- The integer inverse cut is nonempty, bounded, and actually attained. -/
theorem inverseCut_isGreatest (as : List Arrow) (y : ℤ) :
    IsGreatest {x : ℤ | run as x ≤ y} (dualRun as y) := by
  refine ⟨(run_le_iff as _ y).mpr le_rfl, ?_⟩
  intro x hx
  exact (run_le_iff as x y).mp hx

/-- The literal supremum from the source, on the bilateral lattice. -/
def inverseCut (as : List Arrow) (y : ℤ) : ℤ := sSup {x : ℤ | run as x ≤ y}

theorem inverseCut_eq_dualRun (as : List Arrow) (y : ℤ) :
    inverseCut as y = dualRun as y :=
  (inverseCut_isGreatest as y).csSup_eq

/-- The actual finite trajectory after each number of processed events. -/
def trace (as : List Arrow) (x : ℤ) (n : ℕ) : ℤ := run (as.take n) x

theorem trace_monotone (as : List Arrow) (n : ℕ) :
    Monotone (fun x => trace as x n) := run_monotone _

/-- Two paths sharing this event list cannot separate after meeting. -/
theorem trace_coalescence (as : List Arrow) {x y : ℤ} {n m : ℕ}
    (hnm : n ≤ m) (hmeet : trace as x n = trace as y n) :
    trace as x m = trace as y m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  unfold trace at *
  rw [List.take_add]
  exact permanent_coalescence _ _ hmeet

/-- Every right arrow actually merges the two adjacent starting sites. -/
theorem right_arrow_coalesces (z : ℤ) :
    update ⟨z, .right⟩ z = update ⟨z, .right⟩ (z + 1) := by
  simp [update]

/-- Every left arrow actually merges the two adjacent starting sites. -/
theorem left_arrow_coalesces (z : ℤ) :
    update ⟨z, .left⟩ (z - 1) = update ⟨z, .left⟩ z := by
  simp [update]

/-- Original half-line arrows have nonnegative sources and no down arrow
at zero. This is a numerical condition on the actual finite event list. -/
def OriginalHalfLineArrow (a : Arrow) : Prop :=
  0 ≤ a.site ∧ (a.direction = .left → 0 < a.site)

theorem update_nonneg (a : Arrow) (ha : OriginalHalfLineArrow a)
    {x : ℤ} (hx : 0 ≤ x) : 0 ≤ update a x := by
  cases a with
  | mk z dir =>
    cases dir <;> simp_all [OriginalHalfLineArrow, update] <;> split_ifs <;> omega

theorem run_nonneg (as : List Arrow)
    (ha : ∀ a ∈ as, OriginalHalfLineArrow a) {x : ℤ} (hx : 0 ≤ x) :
    0 ≤ run as x := by
  induction as generalizing x with
  | nil => exact hx
  | cons a as ih =>
    exact ih (fun b hb => ha b (List.mem_cons_of_mem a hb))
      (update_nonneg a (ha a List.mem_cons_self) hx)

theorem update_fixes_negative (a : Arrow) (ha : 0 ≤ a.site)
    {x : ℤ} (hx : x < 0) : update a x = x := by
  have hne : x ≠ a.site := by omega
  simp [update, hne]

theorem run_fixes_negative (as : List Arrow)
    (ha : ∀ a ∈ as, 0 ≤ a.site) {x : ℤ} (hx : x < 0) : run as x = x := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    rw [run_cons, update_fixes_negative a (ha a List.mem_cons_self) hx]
    exact ih (fun b hb => ha b (List.mem_cons_of_mem a hb)) hx

/-- The shifted dual arrows have nonnegative sources. A left arrow at zero
is now allowed, and sends live zero to the absorbing state -1. -/
theorem dualArrow_site_nonneg (a : Arrow) (ha : OriginalHalfLineArrow a) :
    0 ≤ (dualArrow a).site := by
  cases a with
  | mk z dir =>
    cases dir <;> simp_all [OriginalHalfLineArrow, dualArrow]
    omega

theorem dualRun_cemetery (as : List Arrow)
    (ha : ∀ a ∈ as, OriginalHalfLineArrow a) : dualRun as (-1) = -1 := by
  apply run_fixes_negative
  · intro a ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
    exact dualArrow_site_nonneg b (ha b (List.mem_reverse.mp hb))
  · norm_num

/-- Neither a finite dual trajectory nor its inverse cut can cross below
the absorbing state when started at a live site or at the cemetery. -/
theorem dualRun_ge_cemetery (as : List Arrow)
    (ha : ∀ a ∈ as, OriginalHalfLineArrow a) {y : ℤ} (hy : -1 ≤ y) :
    -1 ≤ dualRun as y := by
  rw [← dualRun_cemetery as ha]
  exact dualRun_monotone as hy

/-- The source inverse cut over live half-line sites. The value for the
empty cut is explicitly -1; it is not the default `sSup ∅` for integers. -/
def halfLineInverseCut (as : List Arrow) (y : ℤ) : ℤ :=
  if {x : ℤ | 0 ≤ x ∧ run as x ≤ y}.Nonempty then
    sSup {x : ℤ | 0 ≤ x ∧ run as x ≤ y}
  else -1

theorem liveCut_nonempty_iff (as : List Arrow) (y : ℤ) :
    {x : ℤ | 0 ≤ x ∧ run as x ≤ y}.Nonempty ↔ 0 ≤ dualRun as y := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact hx.trans ((run_le_iff as x y).mp hxy)
  · intro hy
    exact ⟨dualRun as y, hy, (run_le_iff as _ y).mpr le_rfl⟩

/-- Exact half-line cut formula, including the explicitly empty case. -/
theorem halfLineInverseCut_eq_max (as : List Arrow) (y : ℤ) :
    halfLineInverseCut as y = max (-1) (dualRun as y) := by
  by_cases h : 0 ≤ dualRun as y
  · have hgreat : IsGreatest {x : ℤ | 0 ≤ x ∧ run as x ≤ y} (dualRun as y) := by
      refine ⟨⟨h, (run_le_iff as _ y).mpr le_rfl⟩, ?_⟩
      intro x hx
      exact (run_le_iff as x y).mp hx.2
    rw [halfLineInverseCut, ite_eq_left ((liveCut_nonempty_iff as y).mpr h),
      hgreat.csSup_eq, max_eq_right (by omega)]
  · have hempty := not_congr (liveCut_nonempty_iff as y) |>.mpr h
    rw [halfLineInverseCut, ite_eq_right hempty, max_eq_left (by omega)]

/-- For admissible original half-line arrows, the reversed shifted map
is exactly the live inverse cut with the source cemetery convention. -/
theorem halfLineInverseCut_eq_dualRun (as : List Arrow)
    (ha : ∀ a ∈ as, OriginalHalfLineArrow a) {y : ℤ} (hy : -1 ≤ y) :
    halfLineInverseCut as y = dualRun as y := by
  rw [halfLineInverseCut_eq_max, max_eq_right (dualRun_ge_cemetery as ha hy)]

/-- The original up arrow from the wall becomes the dual absorption arrow. -/
theorem dual_wall_absorption : update (dualArrow ⟨0, .right⟩) 0 = -1 := by
  simp [update]

/-- The same dual arrow leaves the cemetery fixed. -/
theorem dual_wall_cemetery : update (dualArrow ⟨0, .right⟩) (-1) = -1 := by
  simp [update]

end KM.Graphical.FiniteArrows
