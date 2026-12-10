module
public import KM.Graphical.NaturalGraphicalFDD
/-! Actual common-start coalescing family for positive natural reflecting
half-line rates. All paths use the same independent channel clocks. This
module makes no all-start composition or negative-start marginal claim. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalCoalescingFamily
open FiniteFlow InfiniteFlow FiniteGraphicalLaw FiniteLyapunov NaturalGraphicalStabilization

/-- Actual common-start family driven by the original shared clock field. -/
def familyMap (R : Rates) : Sample → (ℝ≥0 → ℕ → ℤ) :=
  fun ω t n => flow R 0 t n ω

theorem familyMap_measurable (R : Rates) : Measurable (familyMap R) :=
  Measurable.of_eval fun t => Measurable.of_eval fun n => flow_measurable R 0 t n

def familyLaw (R : Rates) : Measure (ℝ≥0 → ℕ → ℤ) := (law R).map (familyMap R)

instance familyLaw_probability (R : Rates) : IsProbabilityMeasure (familyLaw R) := by
  unfold familyLaw
  infer_instance

/-- Coordinate trajectory law is exactly the constructed natural primal
path law, before any kernel or path-property identification. -/
theorem familyLaw_coordinate (R : Rates) (n : ℕ) :
    (familyLaw R).map (fun F => fun t => F t n)=NaturalGraphicalFDD.pathLaw R n := by
  have hm : Measurable (fun F : ℝ≥0 → ℕ → ℤ => fun t => F t n) :=
    Measurable.of_eval fun t => (measurable_pi_apply n).comp (measurable_pi_apply t)
  rw [familyLaw,Measure.map_map hm (familyMap_measurable R)]
  rfl

/-- One common event supplies a shared finite driver for every finite
collection of natural starts on every bounded nonnegative horizon. -/
def FamilyGood (R : Rates) (ω : Sample) : Prop := ForwardGood R ω ∧
  ∀ n K : ℕ, ∃ B : ℕ, ∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ (K : ℝ) →
    flow R 0 u n ω=finite R (box N) 0 u n ω

theorem ae_familyGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R, FamilyGood R ω := by
  have ha : ∀ᵐ ω ∂law R, ∀ n K : ℕ, ∃ B : ℕ, n ≤ B ∧
      (∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ (K : ℝ) → finite R (box N) 0 u n ω=finite R (box B) 0 u n ω) ∧
      (∀ u, 0 ≤ u → u ≤ (K : ℝ) → flow R 0 u n ω=finite R (box B) 0 u n ω) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun K =>
      ae_horizon_stabilization R hR hL hN K (Nat.cast_nonneg _) n
  filter_upwards [ae_forwardGood R hR hL hN,ha] with ω hg hω
  refine ⟨hg,?_⟩
  intro n K
  obtain ⟨B,_,hstab,hflow⟩ := hω n K
  refine ⟨B,?_⟩
  intro N hN u hu huK
  exact (hflow u hu huK).trans (hstab N hN u hu huK).symm

/-- Every time section of the actual family preserves initial order. -/
theorem family_monotone {R : Rates} {ω : Sample} (hg : FamilyGood R ω) (t : ℝ≥0) :
    Monotone (familyMap R ω t) := by
  intro n m hnm
  obtain ⟨K,hK⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨B,hB⟩ := hg.2 n K
  obtain ⟨C,hC⟩ := hg.2 m K
  change flow R 0 t n ω ≤ flow R 0 t m ω
  rw [hB (max B C) (le_max_left _ _) t t.2 hK.le,
    hC (max B C) (le_max_right _ _) t t.2 hK.le]
  exact finite_monotone R (box (max B C)) 0 t ω (by exact_mod_cast hnm)

/-- Once two actual common-start paths meet they remain together, at all
later nonnegative real times on this same probability-one event. -/
theorem family_permanent_coalescence {R : Rates} {ω : Sample} (hg : FamilyGood R ω)
    (u t : ℝ≥0) (hut : u ≤ t) (n m : ℕ)
    (hmeet : familyMap R ω u n=familyMap R ω u m) :
    familyMap R ω t n=familyMap R ω t m := by
  obtain ⟨K,hK⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨B,hB⟩ := hg.2 n K
  obtain ⟨C,hC⟩ := hg.2 m K
  have huK : (u : ℝ) ≤ K := (show (u : ℝ) ≤ t from hut).trans hK.le
  have hm : finite R (box (max B C)) 0 u n ω=finite R (box (max B C)) 0 u m ω := by
    rw [← hB (max B C) (le_max_left _ _) u u.2 huK,
      ← hC (max B C) (le_max_right _ _) u u.2 huK]
    exact hmeet
  change flow R 0 t n ω=flow R 0 t m ω
  rw [hB (max B C) (le_max_left _ _) t t.2 hK.le,
    hC (max B C) (le_max_right _ _) t t.2 hK.le,
    finite_comp hg.1.1 (box (max B C)) u.2 (show (u : ℝ) ≤ t from hut) n,
    finite_comp hg.1.1 (box (max B C)) u.2 (show (u : ℝ) ≤ t from hut) m]
  exact congrArg (fun z : ℤ => finite R (box (max B C)) (u : ℝ) (t : ℝ) z ω) hm

/-- Actual natural coalescing family properties on one source sample event.
Càdlàg is stated for each coordinate's actual real-time extension. -/
theorem ae_family_properties (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R,
      (∀ n : ℕ, familyMap R ω 0 n=(n : ℤ) ∧
        (∀ t : ℝ≥0, 0 ≤ familyMap R ω t n) ∧ IsCadlag (fun t : ℝ => flow R 0 t n ω)) ∧
      (∀ t : ℝ≥0, Monotone (familyMap R ω t)) ∧
      (∀ u t : ℝ≥0, u ≤ t → ∀ n m : ℕ,
        familyMap R ω u n=familyMap R ω u m → familyMap R ω t n=familyMap R ω t m) := by
  filter_upwards [ae_familyGood R hR hL hN] with ω hg
  refine ⟨?_,family_monotone hg,?_⟩
  · intro n
    exact ⟨flow_same_time R 0 n ω,fun t => NaturalGraphicalFDD.forward_flow_nonneg hR hL hg.1 n t,
      forward_flow_isCadlag hg.1 n⟩
  · intro u t hut n m hm
    exact family_permanent_coalescence hg u t hut n m hm

/-- Each coordinate of the actual joint family law has the full literal
source minimal-kernel finite-dimensional distributions. -/
theorem familyLaw_coordinate_fdd (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {k : ℕ}
    (times : Fin (k+1) → ℝ≥0) (ht : Monotone times) (a : Fin (k+1) → ℕ) (n : ℕ) :
    familyLaw R {F | ∀ i, F (times i) n=(a i : ℤ)}=
      ENNReal.ofReal (NaturalGraphicalFDD.fddWeight R times a n) := by
  have hm : MeasurableSet {F : ℝ≥0 → ℕ → ℤ | ∀ i, F (times i) n=(a i : ℤ)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply n).comp (measurable_pi_apply (times i))) measurable_const
  rw [familyLaw,Measure.map_apply (familyMap_measurable R) hm]
  exact NaturalGraphicalFDD.history_probability R hR hL hN times ht a n

end KM.Graphical.NaturalCoalescingFamily
