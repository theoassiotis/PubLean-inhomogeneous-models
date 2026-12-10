module

public import KM.Graphical.BlockRawActualLower

/-! Discrete càdlàg paths visit finitely many states on compact intervals.
Applied to the actual killed lower row this gives the finite sets for the
local survival lower bounds in the two-level construction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal
namespace KM.Graphical.BlockRawRational

open AdmissibleKilledProcess BlockRawKernel

/-- Finite range on a compact interval in any discrete state space. -/
theorem cadlag_image_subset_finset {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (g : ℝ → α) (hg : IsCadlag g) (a b : ℝ) :
    ∃ F : Finset α, ∀ t ∈ Set.Icc a b, g t ∈ F := by
  classical
  have hlocal (t : ℝ) : ∃ l r y, l < t ∧ t < r ∧
      ∀ u ∈ Ioo l r, g u = y ∨ g u = g t := by
    obtain ⟨y, hy⟩ := hg.tendsto_nhdsLT t
    rw [nhds_discrete, tendsto_pure] at hy
    obtain ⟨l, hlt, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hy
    have hright := hg.isRightContinuous t
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hright
    obtain ⟨r, htr, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
    refine ⟨l, r, y, hlt, htr, fun u hu => ?_⟩
    rcases lt_trichotomy u t with h | rfl | h
    · exact Or.inl (hl ⟨hu.1, h⟩)
    · exact Or.inr rfl
    · exact Or.inr (hr ⟨h, hu.2⟩)
  choose l r y hl hr hval using hlocal
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover (fun t => Ioo (l t) (r t))
    (fun _ => isOpen_Ioo) (fun t _ => Set.mem_iUnion.2 ⟨t, hl t, hr t⟩)
  refine ⟨S.biUnion (fun t => {y t, g t}), ?_⟩
  intro t ht
  obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (hS ht)
  exact Finset.mem_biUnion.2 ⟨j, hj, by simpa using hval j t hmem⟩

/-- On each bounded horizon the rational killed lower trace takes values
in an almost surely finite set of live states, with the cemetery excluded. -/
theorem ae_lowerLaw_live_finiteRange {R : Rates} (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (a : Option (Chamber R.lattice n)) (T : ℝ) :
    ∀ᵐ f ∂law (lowerRow R hA dual) a, ∃ B : Finset (Chamber R.lattice n), ∀ q : ℚ,
      (q:ℝ) ∈ Set.Icc 0 T → ∀ b, f q = some b → b ∈ B := by
  rw [lowerLaw_eq_actualTrace hA dual]
  let F (f : PathSpace.Space (AdmissibleKilledProcess.State R n)) (q : ℚ) :=
    (PathSpace.eval (q:ℝ) f).map liveChamber
  have hm : Measurable F := Measurable.of_eval fun q =>
    (measurable_of_countable (f := Option.map liveChamber)).comp (PathSpace.measurable_eval q)
  have hB : MeasurableSet {f : ℚ → Option (Chamber R.lattice n) |
      ∃ B : Finset (Chamber R.lattice n), ∀ q : ℚ,
        (q:ℝ) ∈ Set.Icc 0 T → ∀ b, f q = some b → b ∈ B} := by
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    apply MeasurableSet.iUnion
    intro B
    apply MeasurableSet.iInter
    intro q
    apply MeasurableSet.iInter
    intro _
    apply MeasurableSet.iInter
    intro b
    by_cases hb : b ∈ B
    · convert MeasurableSet.univ using 1
      ext f
      simp [hb]
    · have hm : MeasurableSet {f : ℚ → Option (Chamber R.lattice n) | f q = some b} := by
        change MeasurableSet ((fun f : ℚ → Option (Chamber R.lattice n) => f q) ⁻¹' {some b})
        exact (measurable_pi_apply q) (measurableSet_singleton _)
      simp only [hb, imp_false]
      exact hm.compl
  change ∀ᵐ f ∂(AdmissibleKilledCemeteryMarkov.pathLaw R dual (a.map chamberLive)).map F,
    ∃ B : Finset (Chamber R.lattice n), ∀ q : ℚ, (q:ℝ) ∈ Set.Icc 0 T → ∀ b, f q = some b → b ∈ B
  apply (ae_map_iff hm.aemeasurable hB).2
  apply ae_of_all
  intro f
  obtain ⟨B, hB⟩ := cadlag_image_subset_finset f.val f.property 0 T
  classical
  let live (z : AdmissibleKilledProcess.State R n) : Finset (Chamber R.lattice n) :=
    match z.map liveChamber with
    | none => ∅
    | some b => {b}
  refine ⟨B.biUnion live, ?_⟩
  intro q hq b h
  refine Finset.mem_biUnion.2 ⟨PathSpace.eval (q:ℝ) f, hB _ hq, ?_⟩
  change (PathSpace.eval (q:ℝ) f).map liveChamber = some b at h
  simp [live, h]

end KM.Graphical.BlockRawRational
