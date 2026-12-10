module

public import KM.Graphical.BlockRawHistory
public import KM.NaturalDoobSegments

/-! Countably sampled raw two-level processes. Ionescu–Tulcea constructs
an actual probability on all successive states, and the cemetery is
absorbing on one event of probability one. The continuous-time càdlàg
extension is a further regularity obligation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set Finset Preorder
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawSkeleton
open BlockKernels BlockRawKernel

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

abbrev Prefix (α : Type*) (k : ℕ) := Finset.Iic k → α

def last {k : ℕ} (p : Prefix α k) : α := p ⟨k, Finset.mem_Iic.mpr le_rfl⟩

def stepKernel (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0) (k : ℕ) :
    Kernel (Prefix α k) α where
  toFun p := (P (δ k) (last p)).toMeasure
  measurable' := (measurable_of_countable fun x => (P (δ k) x).toMeasure).comp
    (measurable_pi_apply _)

instance stepKernel_markov (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0) (k : ℕ) :
    IsMarkovKernel (stepKernel P δ k) := by
  constructor
  intro p
  change IsProbabilityMeasure ((P (δ k) (last p)).toMeasure)
  infer_instance

/-- Sample zero is the fixed initial state. Subsequent increments are `δ`. -/
def law (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0) (x : α) : Measure (ℕ → α) :=
  Kernel.trajMeasure (Measure.dirac x) (stepKernel P δ)

instance law_probability (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0) (x : α) :
    IsProbabilityMeasure (law P δ x) := by
  unfold law
  infer_instance

theorem law_map_zero (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0) (x : α) :
    (law P δ x).map (fun ω => ω 0) = Measure.dirac x :=
  NaturalDoobSegments.trajMeasure_map_zero _ _

theorem law_initial (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0) (x : α) :
    ∀ᵐ ω ∂law P δ x, ω 0 = x := by
  have h : ∀ᵐ y ∂Measure.dirac x, y = x := by simp
  rw [← law_map_zero P δ x] at h
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

/-- The full sampled past and next state have the prescribed kernel law. -/
theorem law_pair (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0) (x : α) (k : ℕ) :
    (law P δ x).map (frestrictLe k) ⊗ₘ stepKernel P δ k =
      (law P δ x).map (fun ω => (frestrictLe k ω, ω (k+1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

section Projection
variable {β : Type*} [MeasurableSpace β]

/-- A lower transition conditioned on the entire sampled pair prefix. -/
def projectedStepKernel (Q : ℝ≥0 → β → PMF β) (f : α → β)
    (δ : ℕ → ℝ≥0) (k : ℕ) : Kernel (Prefix α k) β where
  toFun p := (Q (δ k) (f (last p))).toMeasure
  measurable' := (measurable_of_countable fun x => (Q (δ k) (f x)).toMeasure).comp
    (measurable_pi_apply _)

theorem stepKernel_map (P : ℝ≥0 → α → PMF α) (Q : ℝ≥0 → β → PMF β)
    (f : α → β) (hf : Measurable f)
    (hPQ : ∀ t x, (P t x).map f = Q t (f x)) (δ : ℕ → ℝ≥0) (k : ℕ) :
    (stepKernel P δ k).map f = projectedStepKernel Q f δ k := by
  apply Kernel.ext
  intro p
  rw [Kernel.map_apply _ hf]
  change ((P (δ k) (last p)).toMeasure).map f = _
  rw [PMF.toMeasure_map f _ hf, hPQ]
  rfl

/-- The next projected state uses only the last projected state, even when
conditioned on every event of the complete sampled joint prefix. -/
theorem law_projected_next (P : ℝ≥0 → α → PMF α) (Q : ℝ≥0 → β → PMF β)
    (f : α → β) (hf : Measurable f)
    (hPQ : ∀ t x, (P t x).map f = Q t (f x))
    (δ : ℕ → ℝ≥0) (x : α) (k : ℕ) :
    (law P δ x).map (fun ω => (frestrictLe k ω, f (ω (k+1)))) =
      (law P δ x).map (frestrictLe k) ⊗ₘ projectedStepKernel Q f δ k := by
  rw [← stepKernel_map P Q f hf hPQ δ k, Measure.compProd_map hf,
    law_pair P δ x k, Measure.map_map]
  · rfl
  · exact measurable_id.prodMap hf
  · exact (measurable_frestrictLe k).prodMk (measurable_pi_apply (k+1))
end Projection

/-- Any state with a Dirac transition remains fixed forever once entered,
simultaneously over every sampled pair of times. -/
theorem law_absorbing (P : ℝ≥0 → α → PMF α) (δ : ℕ → ℝ≥0)
    (x z : α) (hz : ∀ t, P t z = PMF.pure z) :
    ∀ᵐ ω ∂law P δ x, ∀ i j : ℕ, i ≤ j → ω i = z → ω j = z := by
  have hstep : ∀ k : ℕ, ∀ᵐ ω ∂law P δ x, ω k = z → ω (k+1) = z := by
    intro k
    let E : Set (Prefix α k × α) := {p | last p.1 = z → p.2 = z}
    have hm : MeasurableSet E := by
      simp only [E, imp_iff_not_or, Set.ofPred_or]
      exact ((measurableSet_singleton z).preimage
        ((measurable_pi_apply _).comp measurable_fst)).compl.union
          ((measurableSet_singleton z).preimage measurable_snd)
    have hpair : ∀ᵐ p ∂((law P δ x).map (frestrictLe k) ⊗ₘ stepKernel P δ k), p ∈ E := by
      apply Measure.ae_compProd_of_ae_ae hm
      apply ae_of_all
      intro p
      change ∀ᵐ y ∂(P (δ k) (last p)).toMeasure, last p = z → y = z
      by_cases h : last p = z
      · rw [h, hz]
        simpa only [h, true_implies, PMF.toMeasure_pure] using
          (show ∀ᵐ y ∂Measure.dirac z, y = z by simp)
      · exact ae_of_all _ fun _ hh => (h hh).elim
    rw [law_pair P δ x k] at hpair
    exact ae_of_ae_map ((measurable_frestrictLe k).prodMk
      (measurable_pi_apply (k+1))).aemeasurable hpair
  filter_upwards [ae_all_iff.mpr hstep] with ω hω i j hij hi
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hij ih => exact hω j ih

/-- A complete raw Up process on any countable sequence of durations. -/
def upLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (UpState R n)) :
    Measure (ℕ → Option (UpState R n)) := law (upRow R hA) δ a

/-- A complete raw Same process on any countable sequence of durations. -/
def sameLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (SameState R n)) :
    Measure (ℕ → Option (SameState R n)) := law (sameRow R hA) δ a

instance upLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (UpState R n)) : IsProbabilityMeasure (upLaw R hA δ a) :=
  law_probability _ _ _

instance sameLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (SameState R n)) : IsProbabilityMeasure (sameLaw R hA δ a) :=
  law_probability _ _ _

theorem ae_upLaw_absorbing (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (UpState R n)) :
    ∀ᵐ ω ∂upLaw R hA δ a, ∀ i j : ℕ, i ≤ j → ω i = none → ω j = none :=
  law_absorbing _ _ _ _ (fun _ => rfl)

theorem ae_sameLaw_absorbing (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (SameState R n)) :
    ∀ᵐ ω ∂sameLaw R hA δ a, ∀ i j : ℕ, i ≤ j → ω i = none → ω j = none :=
  law_absorbing _ _ _ _ (fun _ => rfl)

instance lowerStateMeasurable (R : Rates) (n : ℕ) :
    MeasurableSpace (Option (Chamber R.lattice n)) := ⊤

instance lowerStateSingleton (R : Rates) (n : ℕ) :
    MeasurableSingletonClass (Option (Chamber R.lattice n)) := ⟨fun _ => trivial⟩

/-- The killed-dual lower row is Markov in the complete sampled Up past. -/
theorem upLaw_lower_next (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (UpState R n)) (k : ℕ) :
    (upLaw R hA δ a).map (fun ω => (frestrictLe k ω, (ω (k+1)).map UpState.y)) =
      (upLaw R hA δ a).map (frestrictLe k) ⊗ₘ
        projectedStepKernel (lowerRow R hA true) (Option.map UpState.y) δ k :=
  law_projected_next _ _ _ (measurable_of_countable _) (upRow_lower R hA) δ a k

/-- The original lower row is Markov in the complete sampled Same past. -/
theorem sameLaw_lower_next (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (δ : ℕ → ℝ≥0) (a : Option (SameState R n)) (k : ℕ) :
    (sameLaw R hA δ a).map (fun ω => (frestrictLe k ω, (ω (k+1)).map SameState.y)) =
      (sameLaw R hA δ a).map (frestrictLe k) ⊗ₘ
        projectedStepKernel (lowerRow R hA false) (Option.map SameState.y) δ k :=
  law_projected_next _ _ _ (measurable_of_countable _) (sameRow_lower R hA) δ a k

end KM.Graphical.BlockRawSkeleton
