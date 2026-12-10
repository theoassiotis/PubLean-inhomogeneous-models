module

public import InhomogeneousModels.BridgeScalarParametersEndpoint

/-! The endpoint-core equivalence is a theorem about arbitrarily nearby
positive-c witnesses; it does not choose an interpretation for c=0 in the
source reciprocal bound. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.BridgeScalar

variable {A B T : ℕ}

theorem core_zero_iff (a : Rates) : CoreBounds a 0 ↔ ∀ x, a.atSite x=1 := by
  constructor
  · intro h x
    have hl := a.lower_le x
    have hu := a.le_upper x
    dsimp [CoreBounds] at h
    linarith [h.1,h.2]
  · intro h
    have he : a.atSite = fun _ => (1 : ℝ) := funext h
    have hr : Set.range a.atSite = {1} := by rw [he]; simp
    simp [CoreBounds,Rates.lower,Rates.upper,hr]

theorem core_of_zero {a : Rates} (h : CoreBounds a 0) {c : ℝ} (hc : 0 ≤ c) :
    CoreBounds a c := by
  dsimp [CoreBounds] at h ⊢
  constructor <;> linarith [h.1,h.2]

/-- Exact equivalence including the rate field: endpoint core a≡1 plus
natural strict finite bounds iff the FULL source hypotheses have positive
c witnesses arbitrarily close to zero. No witness is chosen or exported. -/
theorem endpoint_core_iff_arbitrarily_small_positive (a : Rates)
    (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ) (H : Finset (Fin A)) :
    (CoreBounds a 0 ∧ EndpointBounds α β t H) ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < ε ∧ c < 1/3 ∧
        CoreBounds a c ∧ Bounds c α β t H := by
  constructor
  · rintro ⟨ha,h⟩ ε hε
    obtain ⟨c,hc,hcε,hc3,hb⟩ :=
      (endpoint_iff_arbitrarily_small_positive α β t H).mp h ε hε
    exact ⟨c,hc,hcε,hc3,core_of_zero ha hc.le,hb⟩
  · intro h
    have ha : CoreBounds a 0 := by
      constructor
      · by_contra hn
        have hl : a.lower < 1 := by simpa using hn
        obtain ⟨c,hc,hcε,_,hb,_⟩ := h ((1-a.lower)/2) (by linarith)
        dsimp [CoreBounds] at hb
        linarith [hb.1]
      · by_contra hn
        have hu : 1 < a.upper := by simpa using hn
        obtain ⟨c,hc,hcε,_,hb,_⟩ := h ((a.upper-1)/2) (by linarith)
        dsimp [CoreBounds] at hb
        linarith [hb.2]
    refine ⟨ha,(endpoint_iff_arbitrarily_small_positive α β t H).mpr ?_⟩
    intro ε hε
    obtain ⟨c,hc,hcε,hc3,_,hb⟩ := h ε hε
    exact ⟨c,hc,hcε,hc3,hb⟩

end InhomogeneousModels.BridgeScalar
