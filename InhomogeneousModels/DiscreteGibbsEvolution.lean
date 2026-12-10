module

public import InhomogeneousModels.ArrayGibbsComposition
public import InhomogeneousModels.DiscreteArrayProcess
public import InhomogeneousModels.DiscreteSpectralContours
public import DetStructures.Uniformization.Semigroup

@[expose] public section

open Set
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

theorem rowTransition_discrete_contour_eq {a : Rates} {C I D J : Contour}
    {steps : ℕ → DiscreteStep} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hDJ : CorrelationContours a D J (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (ht : t ≤ h) {n : ℕ} (x y : W n) :
    rowTransition a C (discreteSymbol steps s t) x y =
      rowTransition a D (discreteSymbol steps s t) x y := by
  unfold rowTransition rowMinor
  congr 2
  ext i j
  simpa only [one_mul] using toeplitz_entire_mul_discreteSymbol_contour_eq hCI hDJ
    (s := s) ht (f := fun _ => 1) (differentiable_const 1) (x.val i) (y.val j)

/-- The actual killed finite-history weights and (12) agree after the
positive harmonic transform, for every Figure 4 contour. -/
theorem rowTransition_eq_discrete_advance {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) {C I : Contour} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hst : s ≤ t) (ht : t ≤ h) {n : ℕ} (x y : W n) :
    rowTransition a C (discreteSymbol steps s t) x y =
      ((rowH a n y / rowH a n x * KilledDiscrete.advance a steps s (t - s) x y : ℝ) : ℂ) := by
  obtain ⟨R, D, J, ρ, hR, hD, hgeom, hDJ, _, _, _⟩ := exists_discrete_spectral_contours a steps hsteps h
  have hw : KilledDiscrete.HolomorphicWindow R steps s (t - s) := by
    intro k hk β hβ
    apply hgeom k _ β hβ
    simp only [Finset.mem_Ico, zero_add, Nat.add_sub_of_le hst] at hk ⊢
    exact ⟨Nat.zero_le _, hk.2.trans_le ht⟩
  have hm : rowMinor a D (discreteSymbol steps s t) x y =
      (KilledDiscrete.advance a steps s (t - s) x y : ℂ) := by
    simpa only [Nat.add_sub_of_le hst] using
      KilledDiscrete.rowMinor_discreteSymbol_window hR hD steps hsteps s (t - s) hw x y
  rw [rowTransition_discrete_contour_eq hCI hDJ ht, rowTransition_eq_rowHKernel, rowHKernel, hm]
  push_cast
  rfl

/-- The real form of the discrete row transition for counting kernels. -/
def discreteRowTransitionReal (a : Rates) (C : Contour) (steps : ℕ → DiscreteStep) (s t : ℕ)
    {n : ℕ} (x y : W n) : ℝ :=
  (rowTransition a C (discreteSymbol steps s t) x y).re

theorem discreteRowTransitionReal_countingProbability {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) {C I : Contour} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hst : s ≤ t) (ht : t ≤ h) {n : ℕ} (x : W n) :
    DetStructures.CountingProbability (discreteRowTransitionReal a C steps s t x) :=
  let hp := discrete_rowTransition_stochastic a steps hsteps h C I hCI hst ht n x
  ⟨fun y => (hp.1 y).2, hp.2.summable, hp.2.tsum_eq⟩

theorem rowTransition_eq_ofReal_discreteRowTransitionReal
    {a : Rates} {steps : ℕ → DiscreteStep} (hsteps : ∀ i, (steps i).admissible a)
    {C I : Contour} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hst : s ≤ t) (ht : t ≤ h) {n : ℕ} (x y : W n) :
    rowTransition a C (discreteSymbol steps s t) x y =
      (discreteRowTransitionReal a C steps s t x y : ℂ) :=
  ((discrete_rowTransition_stochastic a steps hsteps h C I hCI hst ht n x).1 y).1

theorem discreteRowTransitionReal_same {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) {C I : Contour} {h s : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hs : s ≤ h) {n : ℕ} (x y : W n) :
    discreteRowTransitionReal a C steps s s x y = delta x y := by
  unfold discreteRowTransitionReal
  rw [rowTransition_eq_discrete_advance hsteps hCI le_rfl hs, Complex.ofReal_re,
    Nat.sub_self, KilledDiscrete.advance]
  by_cases hxy : x = y
  · subst y
    simp [delta, rowH_ne_zero a x]
  · simp [delta, hxy]

theorem discreteRowTransitionReal_one {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) {C I : Contour} {h s : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hs : s + 1 ≤ h) {n : ℕ} (x y : W n) :
    discreteRowTransitionReal a C steps s (s + 1) x y = discreteRowKernel a (steps s) x y := by
  have hadv : KilledDiscrete.advance a steps s 1 x y = KilledDiscrete.killedMass a (steps s) x.val y.val := by
    rw [KilledDiscrete.advance, compose, tsum_eq_single y]
    · rw [KilledDiscrete.advance]
      simp [delta]
    · intro z hz
      rw [KilledDiscrete.advance]
      simp [delta, hz]
  unfold discreteRowTransitionReal
  rw [rowTransition_eq_discrete_advance hsteps hCI (Nat.le_succ _) hs, Complex.ofReal_re,
    show s.succ - s = 1 by omega, hadv]
  rfl

theorem discreteRowTransitionReal_compose {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) {C I : Contour} {h r s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ h) {n : ℕ} (x y : W n) :
    compose (discreteRowTransitionReal a C steps r s) (discreteRowTransitionReal a C steps s t) x y =
      discreteRowTransitionReal a C steps r t x y := by
  apply Complex.ofReal_injective
  unfold compose
  rw [Complex.ofReal_tsum]
  push_cast
  simp_rw [← rowTransition_eq_ofReal_discreteRowTransitionReal hsteps hCI hrs (hst.trans ht),
    ← rowTransition_eq_ofReal_discreteRowTransitionReal hsteps hCI hst ht,
    ← rowTransition_eq_ofReal_discreteRowTransitionReal hsteps hCI (hrs.trans hst) ht]
  exact discrete_rowTransition_compose hsteps hCI hrs hst ht x y


/-- The Gibbs fibre intertwines the actual discrete array transition over
a finite schedule segment with the row operator (12). -/
theorem discrete_gibbs_fibre_advance_hasSum {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) (hlink : ∀ i, DiscreteTwoLevelLink a (steps i))
    {C I : Contour} {h s k : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hk : s + k ≤ h) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * arrayAdvance a steps s k q z)
      (discreteRowTransitionReal a C steps s (s + k) y (topRow z) *
        arrayGibbsFibre a (topRow z) z) := by
  induction k generalizing y z with
  | zero =>
    simp only [Nat.add_zero, arrayAdvance]
    rw [discreteRowTransitionReal_same hsteps hCI (by simpa only [Nat.add_zero] using hk)]
    exact arrayGibbsFibre_delta_hasSum a y z
  | succ k ih =>
    let t := s + k
    let Q := discreteRowTransitionReal a C steps s t (n := n + 1)
    let R := discreteRowTransitionReal a C steps t (t + 1) (n := n + 1)
    let P := arrayAdvance a steps s k (N := n + 1)
    let S := (steps t).arrayMass a (N := n + 1)
    have ht : t + 1 ≤ h := by dsimp [t]; omega
    have hst : s ≤ t := Nat.le_add_right s k
    have hP := DiscreteArrayProcess.arrayAdvance_countingProbability a steps hsteps (n + 1) s k
    have hS (q : Array (n + 1)) : DetStructures.CountingProbability (S q) :=
      ⟨(steps t).arrayMass_nonneg a (hsteps t) q,
        (DiscreteStep.arrayMass_hasSum a (steps t) (hsteps t) q).summable,
        (DiscreteStep.arrayMass_hasSum a (steps t) (hsteps t) q).tsum_eq⟩
    have hQ := discreteRowTransitionReal_countingProbability hsteps hCI hst (Nat.le_of_succ_le ht) (n := n + 1)
    have hstep (w : W (n + 1)) (b : Array (n + 1)) :
        HasSum (fun r => arrayGibbsFibre a w r * S r b)
          (R w (topRow b) * arrayGibbsFibre a (topRow b) b) := by
      simpa only [S, R, discreteRowTransitionReal_one hsteps hCI ht] using
        discrete_gibbs_fibre_step_hasSum a (steps t) (hsteps t) (hlink t) w b
    have hbase (w : W (n + 1)) (r : Array (n + 1)) :
        HasSum (fun q => arrayGibbsFibre a w q * P q r)
          (Q w (topRow r) * arrayGibbsFibre a (topRow r) r) :=
      ih (by dsimp [t] at ht; omega) w r
    have hh := arrayGibbsFibre_compose_hasSum a hP hS hQ hbase hstep y z
    simpa only [P, S, Q, R, t, arrayAdvance, Nat.add_succ,
      discreteRowTransitionReal_compose hsteps hCI hst (Nat.le_succ _) ht] using hh

theorem discrete_gibbs_fibre_interval_hasSum {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ i, (steps i).admissible a) (hlink : ∀ i, DiscreteTwoLevelLink a (steps i))
    {C I : Contour} {h s t : ℕ}
    (hCI : CorrelationContours a C I (bernoulliParameters steps 0 h) (geometricParameters steps 0 h))
    (hst : s ≤ t) (ht : t ≤ h) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * arrayDiscrete a steps s t q z)
      (discreteRowTransitionReal a C steps s t y (topRow z) * arrayGibbsFibre a (topRow z) z) := by
  have hw := discrete_gibbs_fibre_advance_hasSum hsteps hlink hCI
    (s := s) (k := t - s) (by rwa [Nat.add_sub_of_le hst]) y z
  simpa only [arrayDiscrete, Nat.add_sub_of_le hst] using hw

end InhomogeneousModels
