module

public import InhomogeneousModels.BridgeScalarProbability

/-! The exact finite family and arbitrary chronological order in Definition
2.49. Every elementary factor appears once; no grouped factor replaces it. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators
namespace InhomogeneousModels.BridgeScalar
open BlockToeplitzBridge

/-- An ordering of the individual Bernoulli and geometric factors. -/
def sourceSteps {A B L : ℕ} (α : Fin A → ℝ) (β : Fin B → ℝ)
    (order : Fin L ≃ Fin A ⊕ Fin B) (r : ℕ) : DiscreteStep :=
  if hr : r<L then
    match order ⟨r,hr⟩ with
    | .inl i => .bernoulli (α i)
    | .inr i => .geometric (β i)
  else .bernoulli 0

/-- The chronological locations of precisely the high Bernoulli factors. -/
def sourceHighTimes {A B L : ℕ} (order : Fin L ≃ Fin A ⊕ Fin B)
    (H : Finset (Fin A)) : Finset ℕ := H.image (fun i => (order.symm (.inl i)).val)

theorem sourceHighTimes_subset {A B L : ℕ} (order : Fin L ≃ Fin A ⊕ Fin B)
    (H : Finset (Fin A)) : sourceHighTimes order H ⊆ Finset.range L := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  exact Finset.mem_range.mpr (order.symm (.inl i)).isLt

theorem sourceHighTimes_card {A B L : ℕ} (order : Fin L ≃ Fin A ⊕ Fin B)
    (H : Finset (Fin A)) : (sourceHighTimes order H).card = H.card := by
  apply Finset.card_image_of_injective
  intro i j hij
  have he := Fin.ext hij
  exact Sum.inl_injective (order.symm.injective he)

theorem sourceHighTimes_mem {A B L : ℕ} (order : Fin L ≃ Fin A ⊕ Fin B)
    (H : Finset (Fin A)) (r : Fin L) :
    r.val ∈ sourceHighTimes order H ↔ ∃i∈H, order r = .inl i := by
  constructor
  · intro hr
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hr
    refine ⟨i,hi,?_⟩
    have hh : order.symm (.inl i) = r := Fin.ext he
    rw [←hh,Equiv.apply_symm_apply]
  · rintro ⟨i,hi,he⟩
    apply Finset.mem_image.mpr
    refine ⟨i,hi,?_⟩
    have hh : order.symm (.inl i) = r := by rw [←he,Equiv.symm_apply_apply]
    exact congrArg Fin.val hh

theorem sourceSteps_bernoulli {A B L : ℕ} (α : Fin A → ℝ) (β : Fin B → ℝ)
    (order : Fin L ≃ Fin A ⊕ Fin B) (r : Fin L) (i : Fin A)
    (hr : order r = .inl i) : sourceSteps α β order r.val = .bernoulli (α i) := by
  simp only [sourceSteps, dite_eq_left r.isLt,hr]

theorem sourceSteps_geometric {A B L : ℕ} (α : Fin A → ℝ) (β : Fin B → ℝ)
    (order : Fin L ≃ Fin A ⊕ Fin B) (r : Fin L) (i : Fin B)
    (hr : order r = .inr i) : sourceSteps α β order r.val = .geometric (β i) := by
  simp only [sourceSteps, dite_eq_left r.isLt,hr]

variable {A B T : ℕ} {a : Rates} {c : ℝ} {α : Fin A → ℝ} {β : Fin B → ℝ}
    {t : Fin T → ℝ} {H : Finset (Fin A)}

theorem sourceSteps_admissible {L : ℕ} (hc : 0<c) (hc3 : c<1/3)
    (ha : CoreBounds a c) (h : Bounds c α β t H)
    (order : Fin L ≃ Fin A ⊕ Fin B) (r : ℕ) :
    (sourceSteps α β order r).admissible a := by
  by_cases hr : r<L
  · let j : Fin L := ⟨r,hr⟩
    rcases he : order j with i | i
    · rw [sourceSteps_bernoulli α β order j i he]
      exact bernoulli_admissible hc hc3 ha h i
    · rw [sourceSteps_geometric α β order j i he]
      exact geometric_admissible hc hc3 ha h i
  · simp only [sourceSteps,dite_eq_right hr,DiscreteStep.admissible]
    exact ⟨le_rfl,(inv_pos.mpr a.upper_pos).le⟩

theorem sourceSteps_positiveChoice {L : ℕ} (hc : 0<c) (hc3 : c<1/3)
    (ha : CoreBounds a c) (h : Bounds c α β t H)
    (order : Fin L ≃ Fin A ⊕ Fin B) (r : Fin L) :
    PositiveChoice a (sourceSteps α β order r.val) (r.val∈sourceHighTimes order H) := by
  rcases he : order r with i | i
  · rw [sourceSteps_bernoulli α β order r i he]
    refine ⟨h.1 i,bernoulli_strict_upper hc hc3 ha h i,?_⟩
    intro hr
    obtain ⟨j,hj,he'⟩ := (sourceHighTimes_mem order H r).mp hr
    have hij : i=j := Sum.inl_injective (he.symm.trans he')
    subst j
    exact high_positive hc hc3 h i hj
  · rw [sourceSteps_geometric α β order r i he]
    refine ⟨h.2.1 i,?_⟩
    intro hr
    obtain ⟨j,_,he'⟩ := (sourceHighTimes_mem order H r).mp hr
    cases he.symm.trans he'

theorem sourceSteps_geometricBound {L : ℕ} {R : ℝ} (hβR : ∀ i, β i*R < 1)
    (order : Fin L ≃ Fin A ⊕ Fin B) (r : ℕ) {b : ℝ}
    (he : sourceSteps α β order r = .geometric b) : b*R < 1 := by
  by_cases hr : r < L
  · let j : Fin L := ⟨r,hr⟩
    rcases hj : order j with i | i
    · rw [sourceSteps_bernoulli α β order j i hj] at he
      cases he
    · rw [sourceSteps_geometric α β order j i hj] at he
      cases he
      exact hβR i
  · simp [sourceSteps, hr] at he

/-- On any common admissible contour the determinant bridge is the
normalized independent path weight with strip nonintersection imposed. -/
theorem source_bridge_probability_at {R : ℝ} {C : Contour}
    (hc : 0<c) (hc3 : c<1/3) (ha : CoreBounds a c) (h : Bounds c α β t H)
    (hR : a.spread < R) (hβR : ∀ i, β i*R < 1) (hC : RateContour a R C)
    (m N : ℕ) (order : Fin (m+2) ≃ Fin A ⊕ Fin B) :
    HolomorphicPrefix R (bridgeSymbols (sourceSteps α β order)) (m+1) ∧
    Positivity a C (bridgeSymbols (sourceSteps α β order)) N H.card m ∧
    DetStructures.CountingProbability
      (mass a C (bridgeSymbols (sourceSteps α β order)) N H.card m) ∧
    IsProbabilityMeasure (law a C (bridgeSymbols (sourceSteps α β order)) N H.card m) := by
  have hs := sourceSteps_admissible hc hc3 ha h order
  have hg (r : ℕ) (_hr : r≤m+1) (b : ℝ) (he : sourceSteps α β order r = .geometric b) :
      b*R ≤ 1 := (sourceSteps_geometricBound hβR order r he).le
  have hh : chosenCount (sourceHighTimes order H) (m+2) = H.card := by
    rw [chosenCount_eq_card (sourceHighTimes_subset order H),sourceHighTimes_card]
  have hp : ∀r,r≤m+1 → PositiveChoice a (sourceSteps α β order r)
      (r∈sourceHighTimes order H) := by
    intro r hr
    exact sourceSteps_positiveChoice hc hc3 ha h order ⟨r,by omega⟩
  have hf := bridgeSymbols_holomorphic (sourceSteps α β order) m (fun r _ => hs r) hg
  have hpos : Positivity a C (bridgeSymbols (sourceSteps α β order)) N H.card m := by
    simpa only [hh] using discrete_bridge_positivity hR hC _ (sourceHighTimes order H)
      N m (fun r _ => hs r) hg hp
  exact ⟨hf,hpos,mass_countingProbability hR hC N _ m hf hpos,
    law_probability hR hC N _ m hf hpos⟩

/-- Under exactly the positive-c source parameter bounds, one common contour
window gives strict positivity and an actual bridge probability measure.
The terminal displacement is the number M of designated high factors. -/
theorem source_bridge_probability (hc : 0<c) (hc3 : c<1/3)
    (ha : CoreBounds a c) (h : Bounds c α β t H) (m N : ℕ)
    (order : Fin (m+2) ≃ Fin A ⊕ Fin B) :
    ∃R:ℝ, a.spread<R ∧ ∀C:Contour, RateContour a R C →
      HolomorphicPrefix R (bridgeSymbols (sourceSteps α β order)) (m+1) ∧
      Positivity a C (bridgeSymbols (sourceSteps α β order)) N H.card m ∧
      DetStructures.CountingProbability
        (mass a C (bridgeSymbols (sourceSteps α β order)) N H.card m) ∧
      IsProbabilityMeasure (law a C (bridgeSymbols (sourceSteps α β order)) N H.card m) := by
  obtain ⟨R,hR,hβR⟩ := exists_halfPlane hc hc3 ha h
  exact ⟨R,hR,fun _ hC => source_bridge_probability_at hc hc3 ha h hR hβR hC m N order⟩

end InhomogeneousModels.BridgeScalar
