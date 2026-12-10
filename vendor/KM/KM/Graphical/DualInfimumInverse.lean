module

public import KM.Graphical.DualInfimumProper

                                                                          
                                                                         
                                                                        
                                                                       
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace KM.Graphical.DualInfimumInverse
open InfiniteFlow NaturalNonnegativeFlow NaturalProperFlow NaturalInverseCut
open FiniteFlow FiniteArrows
open DualInfiniteFlow (primalArrow)

/-- One primal inverse arrow is the left adjoint of its dual arrow. -/
theorem update_ge_iff (a : Arrow) (x y : ℤ) :
    y ≤ update a x ↔ update (primalArrow a) y ≤ x := by
  rcases a with ⟨z, d⟩
  cases d <;> simp only [primalArrow, update] <;> split_ifs <;> omega

/-- Follow the actual primal-arrow reflections in reverse event order. -/
def primalRun (as : List Arrow) (y : ℤ) : ℤ := run (as.reverse.map primalArrow) y

@[simp] theorem primalRun_cons (a : Arrow) (as : List Arrow) (y : ℤ) :
    primalRun (a::as) y = update (primalArrow a) (primalRun as y) := by
  simp [primalRun, List.reverse_cons, run_append, run]

theorem run_ge_iff (as : List Arrow) (x y : ℤ) : y ≤ run as x ↔ primalRun as y ≤ x := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => rw [run_cons, ih, update_ge_iff, primalRun_cons]

/-- The literal integer infimum of the upper preimage for the actual dual
flow. A live threshold on the half-line will give a live least point. -/
def inverseCut (R : Rates) (s t : ℝ) (y : ℤ) (ω : Sample) : ℤ :=
  sInf {x : ℤ | y ≤ flow (dualRates R) s t x ω}

/-- The measurable stabilized construction uses the first integer after the
complementary lower cut of the same actual direct dual map. -/
def backward (R : Rates) (s t : ℝ) (y : ℤ) (ω : Sample) : ℤ :=
  DualInfiniteFlow.dualFlow (dualRates R) s t (y-1) ω + 1

theorem backward_measurable (R : Rates) (s t : ℝ) (y : ℤ) :
    Measurable (backward R s t y) :=
  (DualInfiniteFlow.dualFlow_measurable _ _ _ _).add_const 1

/-- The same dual-clock sample is used for the forward map and the inverse. -/
theorem order_backward {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (x y : ℤ) :
    y ≤ flow (dualRates R) s t x ω ↔ backward R s t y ω ≤ x := by
  have h := order_dualFlow hg s t hs hst x (y-1)
  unfold backward
  omega

theorem backward_isLeast {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    IsLeast {x : ℤ | y ≤ flow (dualRates R) s t x ω} (backward R s t y ω) :=
  ⟨(order_backward hg s t hs hst _ y).mpr le_rfl,
    fun x h => (order_backward hg s t hs hst x y).mp h⟩

theorem inverseCut_eq_backward {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    inverseCut R s t y ω = backward R s t y ω :=
  (backward_isLeast hg s t hs hst y).csInf_eq

/-- A nonnegative threshold cannot have a negative preimage on the half-line,
including the fixed cemetery label −1. -/
theorem backward_nonnegative {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (hL : R.lattice = .halfLine) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    {y : ℤ} (hy : 0 ≤ y) : 0 ≤ backward R s t y ω := by
  by_contra hn
  have hh := (order_backward hg s t hs hst (backward R s t y ω) y).mpr le_rfl
  rw [flow_negative_fixed (dualRates R) hL ω s t _ (lt_of_not_ge hn)] at hh
  omega

/-- The literal infimum on the paper's live lattice agrees with the signed
implementation for every live target, including zero at the wall. -/
theorem source_inverse_eq_backward {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : Site R.lattice) :
    sInf {x : ℤ | InLattice R.lattice x ∧ y.val ≤ flow (dualRates R) s t x ω} =
      backward R s t y.val ω := by
  have hg' := backward_isLeast hg s t hs hst y.val
  have hsite : InLattice R.lattice (backward R s t y.val ω) := by
    rcases y.property with hL|hy
    · exact Or.inl hL
    · by_cases hL : R.lattice = .halfLine
      · exact Or.inr (backward_nonnegative hg hL s t hs hst hy)
      · left
        cases h : R.lattice
        · exact (hL h).elim
        · rfl
  exact (show IsLeast {x : ℤ | InLattice R.lattice x ∧ y.val ≤ flow (dualRates R) s t x ω}
      (backward R s t y.val ω) from ⟨⟨hsite, hg'.1⟩, fun _ hx => hg'.2 hx.2⟩).csInf_eq

/-- Every negative half-line threshold, in particular cemetery −1, is
fixed by the signed infimum inverse. -/
theorem backward_negative_fixed {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (hL : R.lattice = .halfLine) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    {y : ℤ} (hy : y < 0) : backward R s t y ω = y := by
  apply le_antisymm
  · exact (order_backward hg s t hs hst y y).mp (by
      rw [flow_negative_fixed (dualRates R) hL ω s t y hy])
  · by_contra h
    have hh := (order_backward hg s t hs hst _ y).mpr le_rfl
    have hn : backward R s t y ω < 0 := (lt_of_not_ge h).trans hy
    rw [flow_negative_fixed (dualRates R) hL ω s t _ hn] at hh
    exact h hh

/-- The finite backward run from the actual dual clocks, using primal
arrows reflected in time and retaining the original dual-driver box. -/
def finiteBackward (R : Rates) (sites : Finset ℤ) (s t : ℝ) (y : ℤ) (ω : Sample) : ℤ :=
  primalRun ((siteEvents (dualRates R) sites s t ω).map Prod.snd) y

theorem finite_order (R : Rates) (sites : Finset ℤ) (s t : ℝ) (x y : ℤ) (ω : Sample) :
    y ≤ finite (dualRates R) sites s t x ω ↔ finiteBackward R sites s t y ω ≤ x := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  exact run_ge_iff _ x y

theorem finiteBackward_eq_iff (R : Rates) (sites : Finset ℤ) (s t : ℝ) (y z : ℤ)
    (ω : Sample) : finiteBackward R sites s t y ω = z ↔
      y ≤ finite (dualRates R) sites s t z ω ∧ finite (dualRates R) sites s t (z-1) ω < y := by
  rw [finite_order, ← not_le, finite_order]
  omega

                                                                   
                                                                
theorem eventually_finite_eq_backward {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ N : ℕ in atTop, finiteBackward R (box N) s t y ω = backward R s t y ω := by
  let z := backward R s t y ω
  have hz : y ≤ flow (dualRates R) s t z ω := (backward_isLeast hg s t hs hst y).1
  have hpred : flow (dualRates R) s t (z-1) ω < y := by
    by_contra hn
    have h := (order_backward hg s t hs hst (z-1) y).mp (le_of_not_gt hn)
    change z ≤ z-1 at h
    omega
  filter_upwards [eventually_finite_eq hg.1 s hs t z, eventually_finite_eq hg.1 s hs t (z-1)]
    with N hN hN'
  apply (finiteBackward_eq_iff R (box N) s t y z ω).mpr
  exact ⟨by rw [hN]; exact hz, by rw [hN']; exact hpred⟩

/-- Backward composition at physical interval cuts, on the one proper event. -/
theorem backward_comp {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (y : ℤ) :
    backward R s t y ω = backward R s u (backward R u t y ω) ω := by
  have he (x : ℤ) : backward R s t y ω ≤ x ↔
      backward R s u (backward R u t y ω) ω ≤ x := by
    rw [← order_backward hg s t hs (hsu.trans hut), ← order_backward hg s u hs hsu,
      flow_comp hg.1 hs hsu hut, order_backward hg u t (hs.trans hsu) hut]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem backward_monotone {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : Monotone (fun y => backward R s t y ω) := by
  intro y z hyz
  exact (order_backward hg s t hs hst _ y).mp
    (hyz.trans ((order_backward hg s t hs hst _ z).mpr le_rfl))

theorem backward_coalescence {R : Rates} {ω : Sample} (hg : ProperGood (dualRates R) ω)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) {x y : ℤ}
    (hm : backward R u t x ω = backward R u t y ω) :
    backward R s t x ω = backward R s t y ω := by
  rw [backward_comp hg hs hsu hut x, backward_comp hg hs hsu hut y, hm]

/-- Explicit chronological timed list for reversed primal arrows. -/
def primalEvents (R : Rates) (sites : Finset ℤ) (s t : ℝ) (ω : Sample) : List TimedArrow :=
  ((siteEvents (dualRates R) sites s t ω).reverse).map (fun a => (-a.1, primalArrow a.2))

theorem primalEvents_sorted (R : Rates) (sites : Finset ℤ) (s t : ℝ) (ω : Sample) :
    (primalEvents R sites s t ω).Pairwise (fun a b => a.1 ≤ b.1) :=
  ((siteEvents_sorted (dualRates R) sites s t ω).reverse).map _ (fun _ _ h => neg_le_neg h)

theorem finiteBackward_eq_run_primalEvents (R : Rates) (sites : Finset ℤ) (s t : ℝ)
    (y : ℤ) (ω : Sample) : finiteBackward R sites s t y ω =
      run ((primalEvents R sites s t ω).map Prod.snd) y := by
  simp only [finiteBackward, primalRun, primalEvents, List.map_reverse, List.map_map,
    Function.comp_def]

/-- The reversed arrows are actual primal clocks under the checked
law-preserving shifted time reversal of the clock field. -/
theorem primalEvents_actual (R : Rates) (hR : PositiveRates R) (sites : Finset ℤ)
    (s t : ℝ) (ω : Sample) {a : TimedArrow}
    (ha : a ∈ primalEvents R sites s t (dualSample ω)) :
    -t ≤ a.1 ∧ a.1 < -s ∧ ArrowAt R ω a.2.site a.2.direction a.1 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  have hw := (mem_siteEvents_iff (dualRates R) sites s t (dualSample ω) e).mp
    (List.mem_reverse.mp he)
  exact ⟨neg_le_neg hw.2.2.1, neg_lt_neg hw.2.1,
    DualInfiniteFlow.primalArrow_actual R hR ω e.2 e.1 hw.2.2.2⟩

/-- All interval cuts, attained infima, and actual finite backward-run
stabilizations hold on the same event for both source lattices. -/
theorem ae_admissible_inverse (R : Rates) (hA : AdmissibleRates R) :
    ∀ᵐ ω ∂law (dualRates R), ProperGood (dualRates R) ω ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ y : ℤ,
      inverseCut R s t y ω = backward R s t y ω) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ y : ℤ, ∀ᶠ N : ℕ in atTop,
      finiteBackward R (box N) s t y ω = backward R s t y ω) := by
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
  exact ⟨hg, fun s t hs hst y => inverseCut_eq_backward hg s t hs hst y,
    fun s t hs hst y => eventually_finite_eq_backward hg s t hs hst y⟩

#print axioms update_ge_iff
#print axioms inverseCut_eq_backward
#print axioms source_inverse_eq_backward
#print axioms backward_negative_fixed
#print axioms ae_admissible_inverse
end KM.Graphical.DualInfimumInverse
