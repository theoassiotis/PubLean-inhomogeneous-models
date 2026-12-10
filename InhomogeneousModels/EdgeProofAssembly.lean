module

public import InhomogeneousModels.EdgeLinkInverse
public import InhomogeneousModels.EdgeLinkPath
public import InhomogeneousModels.EdgeSignedDeterminants
public import InhomogeneousModels.EdgeSignedTerminalMoments

@[expose] public section

open Set
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

private theorem real_difference_terminal (c : ℕ → ℝ) (F : ℕ → ℕ → ℂ)
    (hF : ∀ x y, F x y = (F x y).re) (k x y : ℕ) :
    compose (kernelPower (EdgeLinkInverse.differenceKernel (fun z => (c z : ℂ))) k) F x y =
      ((compose (kernelPower (EdgeLinkInverse.differenceKernel (fun z => (c z : ℂ))) k) F x y).re : ℂ) := by
  induction k generalizing x with
  | zero => simpa only [kernelPower, EdgeLinkInverse.compose_delta_left] using hF x y
  | succ k ih =>
    simp only [EdgeLinkInverse.compose_differencePower_succ]
    rw [ih x, ih (x + 1), ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem terminal_weight_cast {n : ℕ} (a : Rates) (F : Fin (n + 1) → ℕ → ℂ)
    (hF : ∀ i x, F i x = (F i x).re) (z : Array (n + 1)) :
    Matrix.det (fun i j : Fin (n + 1) => F i ((topRow z).val j)) * gibbsWeight a z =
      (VirtualArrayCorrelations.weight a (fun i x => (F i x).re) z : ℂ) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => (F i ((topRow z).val j)).re
  have hD : (M.det : ℂ) = (Matrix.of (fun i j : Fin (n + 1) =>
      ((F i ((topRow z).val j)).re : ℂ))).det := Complex.ofRealHom.map_det M
  have hM : (fun i j : Fin (n + 1) => F i ((topRow z).val j)) =
      Matrix.of (fun i j : Fin (n + 1) => ((F i ((topRow z).val j)).re : ℂ)) := by
    funext i j
    exact hF i _
  change _ = Complex.ofReal (M.det * (gibbsWeight a z).re)
  rw [Complex.ofReal_mul, hD, ← hM, gibbsWeight_eq_real, Complex.ofReal_re]

private theorem right_edge_pushforward {n : ℕ} (w : Array (n + 1) → ℝ) (y : W (n + 1)) :
    edgeMarginal rightEdge w y.val = DetStructures.countingPushforward rightEdgeState w y := by
  unfold edgeMarginal DetStructures.countingPushforward
  apply tsum_congr
  intro z
  have h : rightEdgeState z = y ↔ rightEdge z = y.val := Subtype.ext_iff
  simp only [h]

private theorem left_edge_pushforward {n : ℕ} (w : Array (n + 1) → ℝ) (y : WeakW (n + 1)) :
    edgeMarginal leftEdge w y.val = DetStructures.countingPushforward leftEdgeState w y := by
  unfold edgeMarginal DetStructures.countingPushforward
  apply tsum_congr
  intro z
  have h : leftEdgeState z = y ↔ leftEdge z = y.val := Subtype.ext_iff
  simp only [h]

private theorem stochastic_of_countingProbability {S : Type*} {Q : S → S → ℝ}
    (hQ : ∀ x, DetStructures.CountingProbability (Q x)) : Stochastic (fun x y => (Q x y : ℂ)) := by
  intro x
  simp only [Complex.ofReal_re]
  exact ⟨fun y => ⟨trivial, (hQ x).1 y⟩, (hQ x).2.2 ▸ (hQ x).2.1.hasSum⟩

/-- Theorem 9.5 and Theorem 9.6 for a single interval, conditional on the
Figure 12 link identities. The remaining data are the actual autonomous
projections and the fixed-top Gibbs evolution for this interval. -/
theorem signedEdges_and_transitions_of_linkDeterminants {a : Rates} {R : ℝ} {C : Contour} {f : ℂ → ℂ}
    (hR : 0 < R) (hC : RateContour a R C) (hf : DifferentiableOn ℂ f (halfPlane R))
    (hF : RealScalarKernel a C f)
    (hRight : EdgeLinkPath.RightHatPathIdentity) (hLeft : EdgeLinkPath.LeftHatPathIdentity)
    (P : (N : ℕ) → Array N → Array N → ℝ)
    (rightKernel : (N : ℕ) → W N → W N → ℝ) (leftKernel : (N : ℕ) → WeakW N → WeakW N → ℝ)
    (hP : ∀ N z, DetStructures.CountingProbability (P N z))
    (hRightKernel : ∀ N x, DetStructures.CountingProbability (rightKernel N x))
    (hLeftKernel : ∀ N x, DetStructures.CountingProbability (leftKernel N x))
    (hRightLumping : ∀ N z y, DetStructures.countingPushforward rightEdgeState (P N z) y = rightKernel N (rightEdgeState z) y)
    (hLeftLumping : ∀ N z y, DetStructures.countingPushforward leftEdgeState (P N z) y = leftKernel N (leftEdgeState z) y)
    (hU : ∀ n, Stochastic (rowTransition a C f (N := n + 1)))
    (hG : ∀ n (v : W (n + 1)) (z : Array (n + 1)),
      HasSum (fun q => arrayGibbsFibre a v q * P (n + 1) q z)
        ((rowTransition a C f v (topRow z)).re * arrayGibbsFibre a (topRow z) z)) :
    SignedEdges a C f ∧ EdgeTransitions a C f P := by
  have hRight' (n : ℕ) (v y : W (n + 1)) : hatEdgeProjection a rightEdgeState v y = forwardRightHat a v y := by
    rw [← (hRight a n v y).tsum_eq]
    unfold hatEdgeProjection EdgeLinkPath.fibreWeight
    apply tsum_congr
    intro z
    have he : rightEdgeState z = y ↔ rightEdge z = y.val := Subtype.ext_iff
    simp only [he]
  have hLeft' (n : ℕ) (v : W (n + 1)) (y : WeakW (n + 1)) :
      hatEdgeProjection a leftEdgeState v y = forwardLeftHat a v y := by
    rw [← (hLeft a n v y).tsum_eq]
    unfold hatEdgeProjection EdgeLinkPath.fibreWeight
    apply tsum_congr
    intro z
    have he : leftEdgeState z = y ↔ leftEdge z = y.val := Subtype.ext_iff
    simp only [he]
  have hr (n : ℕ) (x : W (n + 1)) :
      SignedArrayLaw (rightSignedFormula a C f x) ∧
      ∀ y : W (n + 1), (rightKernel (n + 1) x y : ℂ) = rightFormula a C f x y ∧
        (edgeMarginal rightEdge (fun z => (rightSignedFormula a C f x z).re) y.val : ℂ) =
          rightFormula a C f x y := by
    obtain ⟨V, hV⟩ := EdgeLinkInverse.inverseRightHat_finiteSupport a x
    have hinv (y : W (n + 1)) : HasSum (fun v => inverseRightHat a x v * hatEdgeProjection a rightEdgeState v y)
        (delta x y : ℂ) := by simpa only [hRight' n] using proposition94_right a x y
    obtain ⟨hT, hE⟩ := signedComposition_projects_to_edge a C f rightEdgeState (P (n + 1)) (rightKernel (n + 1))
      (hP _) (hRightKernel _) (hRightLumping _) (hU n) (hG n) (inverseRightHat a) x V hV (fun y => by
        convert hinv y using 1
        by_cases hxy : x = y <;> simp [delta, hxy])
    simp only [signedComposition_right_eq_rightSignedFormula] at hT hE
    let F (i : Fin (n + 1)) (u : ℕ) :=
      compose (kernelPower (psiRightInv a) (n - i.val)) (toeplitz a C f) (x.val i) u
    have hreal (i : Fin (n + 1)) (u : ℕ) : F i u = (F i u).re := by
      simpa only [F, EdgeLinkInverse.differenceKernel_right] using
        real_difference_terminal a.atSite (toeplitz a C f) hF (n - i.val) (x.val i) u
    have hweight (z : Array (n + 1)) : rightSignedFormula a C f x z =
        (VirtualArrayCorrelations.weight a (fun i u => (F i u).re) z : ℂ) :=
      terminal_weight_cast a F hreal z
    have ht : HasSum (VirtualArrayCorrelations.weight a (fun i u => (F i u).re)) 1 := by
      simpa only [hweight, Complex.ofReal_re] using hT
    refine ⟨?_, fun y => ?_⟩
    · have hfun : rightSignedFormula a C f x = fun z =>
          (VirtualArrayCorrelations.weight a (fun i u => (F i u).re) z : ℂ) := funext hweight
      rw [hfun]
      exact VirtualArrayCorrelations.signedArrayLaw_of_moments a _
        (fun i d => rightSignedTerminal_moment_summable hR hC hf (n - i.val) (x.val i) d) ht
    · have hd := rightSignedFormula_edgeDeterminant x y (fun v => hRight' n v y)
        (rightSignedFormula_real a C f (hU n) x) (rightSignedFormula_summable_abs_re a C f (hU n) x)
      exact ⟨(congrArg Complex.ofReal ((right_edge_pushforward _ y).trans (hE y))).symm.trans hd, hd⟩
  have hl (n : ℕ) (x : WeakW (n + 1)) :
      SignedArrayLaw (leftSignedFormula a C f x) ∧
      ∀ y : WeakW (n + 1), (leftKernel (n + 1) x y : ℂ) = leftFormula a C f x y ∧
        (edgeMarginal leftEdge (fun z => (leftSignedFormula a C f x z).re) y.val : ℂ) =
          leftFormula a C f x y := by
    obtain ⟨V, hV⟩ := EdgeLinkInverse.inverseLeftHat_finiteSupport a x
    have hinv (y : WeakW (n + 1)) : HasSum (fun v => inverseLeftHat a x v * hatEdgeProjection a leftEdgeState v y)
        (delta x y : ℂ) := by simpa only [hLeft' n] using proposition94_left a x y
    obtain ⟨hT, hE⟩ := signedComposition_projects_to_edge a C f leftEdgeState (P (n + 1)) (leftKernel (n + 1))
      (hP _) (hLeftKernel _) (hLeftLumping _) (hU n) (hG n) (inverseLeftHat a) x V hV (fun y => by
        convert hinv y using 1
        by_cases hxy : x = y <;> simp [delta, hxy])
    simp only [signedComposition_left_eq_leftSignedFormula] at hT hE
    let F (i : Fin (n + 1)) (u : ℕ) :=
      compose (kernelPower (psiLeftInv a) i.val) (toeplitz a C f) (x.val i) u
    have hreal (i : Fin (n + 1)) (u : ℕ) : F i u = (F i u).re := by
      simpa only [F, Complex.ofReal_neg, EdgeLinkInverse.differenceKernel_left] using
        real_difference_terminal (fun u => -a.atSite u) (toeplitz a C f) hF i.val (x.val i) u
    have hweight (z : Array (n + 1)) : leftSignedFormula a C f x z =
        (VirtualArrayCorrelations.weight a (fun i u => (F i u).re) z : ℂ) :=
      terminal_weight_cast a F hreal z
    have ht : HasSum (VirtualArrayCorrelations.weight a (fun i u => (F i u).re)) 1 := by
      simpa only [hweight, Complex.ofReal_re] using hT
    have hm (i : Fin (n + 1)) (d : ℕ) : Summable (fun u : ℕ => |(F i u).re| * (u + 1 : ℝ) ^ d) :=
      leftSignedTerminal_moment_summable hR hC hf i.val (x.val i) d
    refine ⟨?_, fun y => ?_⟩
    · have hfun : leftSignedFormula a C f x = fun z =>
          (VirtualArrayCorrelations.weight a (fun i u => (F i u).re) z : ℂ) := funext hweight
      rw [hfun]
      exact VirtualArrayCorrelations.signedArrayLaw_of_moments a _ hm ht
    · have hm' (i : Fin (n + 1)) (d : ℕ) : Summable (fun u : ℕ => ‖F i u‖ * (u + 1 : ℝ) ^ d) :=
        (hm i d).congr (fun u => by rw [hreal i u, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re])
      have hd := leftSignedFormula_edgeDeterminant x y (fun v => hLeft' n v y)
        (leftSignedFormula_real a C f (hU n) x) (leftSignedFormula_summable_abs_re a C f (hU n) x) hm'
      exact ⟨(congrArg Complex.ofReal ((left_edge_pushforward _ y).trans (hE y))).symm.trans hd, hd⟩
  constructor
  · intro n
    exact ⟨fun x => ⟨(hr n x).1, signedComposition_right_eq_rightSignedFormula a C f x,
      fun y => ((hr n x).2 y).2⟩,
      fun x => ⟨(hl n x).1, signedComposition_left_eq_leftSignedFormula a C f x,
        fun y => ((hl n x).2 y).2⟩⟩
  · intro n
    refine ⟨(edgeTransitions_legal_lifts n).1, (edgeTransitions_legal_lifts n).2, ?_, ?_, ?_, ?_⟩
    · have he : (fun x y => (rightKernel (n + 1) x y : ℂ)) = rightFormula a C f :=
        funext (fun x => funext (fun y => ((hr n x).2 y).1))
      rw [← he]
      exact stochastic_of_countingProbability (hRightKernel _)
    · have he : (fun x y => (leftKernel (n + 1) x y : ℂ)) = leftFormula a C f :=
        funext (fun x => funext (fun y => ((hl n x).2 y).1))
      rw [← he]
      exact stochastic_of_countingProbability (hLeftKernel _)
    · intro x y z h
      rw [right_edge_pushforward, hRightLumping, show rightEdgeState z = x from Subtype.ext h]
      exact ((hr n x).2 y).1
    · intro x y z h
      rw [left_edge_pushforward, hLeftLumping, show leftEdgeState z = x from Subtype.ext h]
      exact ((hl n x).2 y).1

end InhomogeneousModels
