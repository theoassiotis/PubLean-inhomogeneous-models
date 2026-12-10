module

public import InhomogeneousModels.EdgeIntervalAdapters
public import InhomogeneousModels.EdgeProofAssembly
public import InhomogeneousModels.EdgeAutonomyContinuous
public import InhomogeneousModels.EdgeAutonomyDiscreteEvolution
public import InhomogeneousModels.EdgeLinkPathLeft
public import InhomogeneousModels.MixedPackedLawFinite

/-! The edge formulas (111)–(115), assembled for the actual array
transitions and all scalar interval contours. -/
@[expose] public section

open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

private theorem edge_conclusions_contour_iff {a : Rates} {C D : Contour} {f : ℂ → ℂ}
    (hT : toeplitz a C f = toeplitz a D f) (P : (N : ℕ) → Array N → Array N → ℝ) :
    (SignedEdges a C f ∧ EdgeTransitions a C f P) ↔
      (SignedEdges a D f ∧ EdgeTransitions a D f P) := by
  have hr (n : ℕ) : rightFormula a C f (N := n) = rightFormula a D f := by
    funext x y
    simp only [rightFormula, hT]
  have hl (n : ℕ) : leftFormula a C f (N := n) = leftFormula a D f := by
    funext x y
    simp only [leftFormula, hT]
  have hrs (n : ℕ) : rightSignedFormula a C f (N := n) = rightSignedFormula a D f := by
    funext x z
    simp only [rightSignedFormula, hT]
  have hls (n : ℕ) : leftSignedFormula a C f (N := n) = leftSignedFormula a D f := by
    funext x z
    simp only [leftSignedFormula, hT]
  have hm (n : ℕ) : rowMinor a C f (N := n) = rowMinor a D f := by
    funext x y
    simp only [rowMinor, hT]
  simp only [SignedEdges, EdgeTransitions, hr, hl, hrs, hls, hm]

/-- The literal Theorem 9.6 follows from the two weighted Figure 12
path correspondences. All other inputs are supplied in this proof. -/
theorem theorem96_of_linkDeterminants
    (hRight : EdgeLinkPath.RightHatPathIdentity) (hLeft : EdgeLinkPath.LeftHatPathIdentity) :
    Theorem96 := by
  constructor
  · intro a steps hsteps s t hst
    obtain ⟨R, D, hR, hD, hcontour, hf, hreal, hU, hG, htransfer⟩ :=
      exists_discrete_edge_interval_data a steps hsteps s t hst
    refine ⟨⟨D, hcontour⟩, fun C hC => ?_⟩
    apply (edge_conclusions_contour_iff (funext fun x => funext (htransfer C hC x)) _).mpr
    exact signedEdges_and_transitions_of_linkDeterminants (a.spread_nonneg.trans_lt hR) hD hf hreal
      hRight hLeft (fun N => arrayDiscrete (N := N) a steps s t)
      (fun N => rightEdgeDiscrete (N := N) a steps s t)
      (fun N => leftEdgeDiscrete (N := N) a steps s t)
      (fun N z => DiscreteArrayProcess.arrayAdvance_countingProbability a steps hsteps N s (t - s) z)
      (fun _ x => rightEdgeDiscrete_countingProbability a steps hsteps s t x)
      (fun _ x => leftEdgeDiscrete_countingProbability a steps hsteps s t x)
      (fun _ z y => arrayDiscrete_right_lumping a steps hsteps s t z y)
      (fun _ z y => arrayDiscrete_left_lumping a steps hsteps s t z y)
      (fun n => hU (n + 1)) hG
  · intro a s t hst
    obtain ⟨R, D, hR, hD, hcontour, hf, hreal, hU, hG, htransfer⟩ :=
      exists_continuous_edge_interval_data a s t hst
    refine ⟨⟨D, hcontour⟩, fun C hC => ?_⟩
    apply (edge_conclusions_contour_iff (funext fun x => funext (htransfer C hC x)) _).mpr
    have ht : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
    exact signedEdges_and_transitions_of_linkDeterminants (a.spread_nonneg.trans_lt hR) hD hf hreal
      hRight hLeft (fun N => arrayContinuous N a s t)
      (fun N => rightEdgeBirth (N := N) a ((t : ℝ) - s))
      (fun N => leftEdgeBirth (N := N) a ((t : ℝ) - s))
      (fun _ z => MixedPackedLaw.arrayBirth_countingProbability a ⟨(t : ℝ) - s, ht⟩ z)
      (fun _ x => rightEdgeBirth_countingProbability a _ ht x)
      (fun _ x => leftEdgeBirth_countingProbability a _ ht x)
      (fun _ z y => arrayBirth_right_lumping a _ ht z y)
      (fun _ z y => arrayBirth_left_lumping a _ ht z y)
      (fun n => hU (n + 1)) hG

/-- The actual arbitrary-start edge transition law follows by taking the
probability part of Theorem 9.6. -/
theorem theorem95_of_theorem96 (h : Theorem96) : Theorem95 := by
  constructor
  · intro a steps hsteps s t hst
    obtain ⟨hex, hdata⟩ := h.1 a steps hsteps s t hst
    exact ⟨hex, fun C hC => (hdata C hC).2⟩
  · intro a s t hst
    obtain ⟨hex, hdata⟩ := h.2 a s t hst
    exact ⟨hex, fun C hC => (hdata C hC).2⟩

/-- Theorem 9.6, with the exact source links and arbitrary-start hypotheses. -/
theorem theorem96 : Theorem96 :=
  theorem96_of_linkDeterminants proposition92_right proposition92_left

/-- Theorem 9.5. -/
theorem theorem95 : Theorem95 := theorem95_of_theorem96 theorem96

/-- The explicit Section 9 version of Theorem 2.32. -/
abbrev Theorem232 : Prop := Theorem96

theorem theorem232 : Theorem232 := theorem96

end InhomogeneousModels
