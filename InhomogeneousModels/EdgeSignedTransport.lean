module

public import InhomogeneousModels.EdgeSignedComposition
public import InhomogeneousModels.DiscreteGibbs
public import DetStructures.Uniformization.Lumping

@[expose] public section

open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- The weighted Gibbs tower pushed to a typed edge chamber, before the
harmonic normalization. This is the left side of (107) and (108). -/
def hatEdgeProjection {E : Type*} (a : Rates) {n : ℕ} (π : Array (n + 1) → E)
    (v : W (n + 1)) (y : E) : ℂ :=
  ∑' z, if π z = y then hatTower a v z else 0

/-- The normalized link from the top row to an edge, as in Proposition 9.1. -/
def edgeFibre {E : Type*} (a : Rates) {n : ℕ} (π : Array (n + 1) → E)
    (v : W (n + 1)) : E → ℝ :=
  DetStructures.countingPushforward π (arrayGibbsFibre a v)

theorem edgeFibre_countingProbability {E : Type*} (a : Rates) {n : ℕ}
    (π : Array (n + 1) → E) (v : W (n + 1)) :
    DetStructures.CountingProbability (edgeFibre a π v) :=
  DetStructures.countingPushforward_countingProbability π (arrayGibbsFibre_countingProbability a v)

private theorem hatTower_eq_real_fibre (a : Rates) {n : ℕ} (v : W (n + 1)) (z : Array (n + 1)) :
    hatTower a v z = ((rowH a (n + 1) v * arrayGibbsFibre a v z : ℝ) : ℂ) := by
  have hf : (arrayGibbsFibre a v z : ℂ) =
      hatTower a v z / (rowH a (n + 1) v : ℂ) := by
    unfold arrayGibbsFibre
    rw [← detArrayFibre_eq_hatTower, Complex.ofReal_re]
  rw [Complex.ofReal_mul, hf]
  field_simp [rowH_cast_ne_zero a v]

theorem hatEdgeProjection_eq_rowH_edgeFibre {E : Type*} (a : Rates) {n : ℕ}
    (π : Array (n + 1) → E) (v : W (n + 1)) (y : E) :
    hatEdgeProjection a π v y = ((rowH a (n + 1) v * edgeFibre a π v y : ℝ) : ℂ) := by
  unfold hatEdgeProjection edgeFibre DetStructures.countingPushforward
  rw [← tsum_mul_left, Complex.ofReal_tsum]
  apply tsum_congr
  intro z
  by_cases hz : π z = y
  · simp [hz, hatTower_eq_real_fibre]
  · simp [hz]

private theorem projected_mixture {A B C : Type*} (π : B → C) (p : A → B → ℝ)
    {V : Finset A} (c : A → ℝ) (hp : ∀ v, DetStructures.CountingProbability (p v)) (y : C) :
    DetStructures.countingPushforward π (fun z => ∑ v ∈ V, c v * p v z) y =
      ∑ v ∈ V, c v * DetStructures.countingPushforward π (p v) y := by
  have hs (v : A) : Summable (fun z : B => if π z = y then p v z else 0) := by
    apply (hp v).2.1.of_nonneg_of_le
    · intro z; split_ifs; exacts [(hp v).1 z, le_rfl]
    · intro z; split_ifs; exacts [le_rfl, (hp v).1 z]
  unfold DetStructures.countingPushforward
  have he (z : B) : (if π z = y then ∑ v ∈ V, c v * p v z else 0) =
      ∑ v ∈ V, c v * (if π z = y then p v z else 0) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun v _ => (hs v).mul_left (c v))]
  simp_rw [tsum_mul_left]

private theorem transport_probability_fibre {E : Type*} (a : Rates) {n : ℕ}
    (π : Array (n + 1) → E) (P : Array (n + 1) → Array (n + 1) → ℝ) (Q : E → E → ℝ)
    (hP : ∀ z, DetStructures.CountingProbability (P z))
    (hQ : ∀ y, DetStructures.CountingProbability (Q y))
    (hπ : ∀ z y, DetStructures.countingPushforward π (P z) y = Q (π z) y)
    (v : W (n + 1)) (y : E) :
    DetStructures.countingPushforward π (fun z => ∑' q, arrayGibbsFibre a v q * P q z) y =
      ∑' u, edgeFibre a π v u * Q u y := by
  rw [DetStructures.countingPushforward_eq_delta]
  rw [DetStructures.counting_matrix_assoc (arrayGibbsFibre_countingProbability a) hP
    (fun z => DetStructures.delta_countingProbability (π z)) v y]
  simp_rw [← DetStructures.countingPushforward_eq_delta, hπ]
  unfold edgeFibre
  have hi (z : Array (n + 1)) : (∑' u, DetStructures.delta (π z) u * Q u y) = Q (π z) y := by
    rw [tsum_eq_single (π z)]
    · simp [DetStructures.delta]
    · intro u hu; simp [DetStructures.delta, Ne.symm hu]
  have h := DetStructures.counting_matrix_assoc (arrayGibbsFibre_countingProbability a)
    (fun z => DetStructures.delta_countingProbability (π z)) hQ v y
  simpa only [hi, ← DetStructures.countingPushforward_eq_delta] using h.symm

/-- The stochastic intertwining in Proposition 9.1, obtained by projecting
Proposition 6.1 on the autonomous edge. -/
theorem edgeFibre_intertwines {E : Type*} (a : Rates) {n : ℕ}
    (π : Array (n + 1) → E) (P : Array (n + 1) → Array (n + 1) → ℝ) (Q : E → E → ℝ)
    (U : W (n + 1) → W (n + 1) → ℝ)
    (hP : ∀ z, DetStructures.CountingProbability (P z))
    (hQ : ∀ y, DetStructures.CountingProbability (Q y))
    (hU : ∀ v, DetStructures.CountingProbability (U v))
    (hπ : ∀ z y, DetStructures.countingPushforward π (P z) y = Q (π z) y)
    (hG : ∀ v z, HasSum (fun q => arrayGibbsFibre a v q * P q z)
      (U v (topRow z) * arrayGibbsFibre a (topRow z) z))
    (v : W (n + 1)) (y : E) :
    (∑' w, U v w * edgeFibre a π w y) = ∑' u, edgeFibre a π v u * Q u y := by
  rw [← transport_probability_fibre a π P Q hP hQ hπ v y]
  unfold edgeFibre
  simp_rw [DetStructures.countingPushforward_eq_delta]
  rw [← DetStructures.counting_matrix_assoc hU (arrayGibbsFibre_countingProbability a)
    (fun z => DetStructures.delta_countingProbability (π z)) v y]
  simp_rw [DetStructures.MarkovFunctions.linked_density topRow (arrayGibbsFibre a)
    (arrayGibbsFibre_support a), (hG _ _).tsum_eq]

private theorem real_signedComposition_fibre {X : Type*} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {n : ℕ} (inv : X → W (n + 1) → ℂ) (x : X) (V : Finset (W (n + 1)))
    (hV : ∀ v ∉ V, inv x v = 0) (P : Array (n + 1) → Array (n + 1) → ℝ)
    (hU : Stochastic (rowTransition a C f (N := n + 1)))
    (hG : ∀ v z, HasSum (fun q => arrayGibbsFibre a v q * P q z)
      ((rowTransition a C f v (topRow z)).re * arrayGibbsFibre a (topRow z) z))
    (z : Array (n + 1)) :
    (signedComposition inv (rowMinor a C f) (hatTower a) x z).re =
      ∑ v ∈ V, ((inv x v).re * rowH a (n + 1) v) *
        (∑' q, arrayGibbsFibre a v q * P q z) := by
  have he (v : W (n + 1)) : (∑' w, rowMinor a C f v w * hatTower a w z) =
      ((rowH a (n + 1) v * (∑' q, arrayGibbsFibre a v q * P q z) : ℝ) : ℂ) := by
    rw [tsum_eq_single (topRow z)]
    · rw [hatTower_eq_real_fibre, (hG v z).tsum_eq]
      simp only [Complex.ofReal_mul]
      rw [← ((hU v).1 _).1, rowTransition_eq_rowHKernel, rowHKernel]
      field_simp [rowH_cast_ne_zero a v]
    · intro w hw; simp [hatTower, hw]
  unfold signedComposition
  simp_rw [he]
  rw [tsum_eq_sum (s := V) (fun v hv => by rw [hV v hv, zero_mul])]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, mul_assoc]

/-- The signed composition (114) or (115), under the stated left inverse
of the literal weighted edge link, has total one and projects to the
positive autonomous edge transition from the same arbitrary start. -/
theorem signedComposition_projects_to_edge {E : Type*} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {n : ℕ} (π : Array (n + 1) → E) (P : Array (n + 1) → Array (n + 1) → ℝ) (Q : E → E → ℝ)
    (hP : ∀ z, DetStructures.CountingProbability (P z))
    (hQ : ∀ y, DetStructures.CountingProbability (Q y))
    (hπ : ∀ z y, DetStructures.countingPushforward π (P z) y = Q (π z) y)
    (hU : Stochastic (rowTransition a C f (N := n + 1)))
    (hGibbs : ∀ v z, HasSum (fun q => arrayGibbsFibre a v q * P q z)
      ((rowTransition a C f v (topRow z)).re * arrayGibbsFibre a (topRow z) z))
    (inv : E → W (n + 1) → ℂ) (x : E) (V : Finset (W (n + 1)))
    (hV : ∀ v ∉ V, inv x v = 0)
    (hInv : ∀ y, HasSum (fun v => inv x v * hatEdgeProjection a π v y) (delta x y : ℂ)) :
    HasSum (fun z => (signedComposition inv (rowMinor a C f) (hatTower a) x z).re) 1 ∧
      ∀ y, DetStructures.countingPushforward π
        (fun z => (signedComposition inv (rowMinor a C f) (hatTower a) x z).re) y = Q x y := by
  let coeff (v : W (n + 1)) := (inv x v).re * rowH a (n + 1) v
  let L (v : W (n + 1)) (z : Array (n + 1)) := ∑' q, arrayGibbsFibre a v q * P q z
  have hL (v : W (n + 1)) : DetStructures.CountingProbability (L v) :=
    DetStructures.countingProbability_mixture (arrayGibbsFibre_countingProbability a v) hP
  have hmix (z : Array (n + 1)) : (signedComposition inv (rowMinor a C f) (hatTower a) x z).re =
      ∑ v ∈ V, coeff v * L v z :=
    real_signedComposition_fibre a C f inv x V hV P hU hGibbs z
  have hinit (y : E) : ∑ v ∈ V, coeff v * edgeFibre a π v y = DetStructures.delta x y := by
    have h := (hInv y).tsum_eq
    rw [tsum_eq_sum (s := V) (fun v hv => by rw [hV v hv, zero_mul])] at h
    simp only [hatEdgeProjection_eq_rowH_edgeFibre] at h
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, coeff, mul_assoc, delta, DetStructures.delta, apply_ite Complex.re,
      Complex.zero_re, Complex.one_re] using congrArg Complex.re h
  have htotal : ∑ v ∈ V, coeff v = 1 := by
    have h := (DetStructures.delta_countingProbability x).2.2
    simp_rw [← hinit] at h
    rw [Summable.tsum_finsetSum (fun v _ => ((edgeFibre_countingProbability a π v).2.1).mul_left (coeff v))] at h
    simpa only [tsum_mul_left, (edgeFibre_countingProbability a π _).2.2, mul_one] using h
  refine ⟨?_, fun y => ?_⟩
  · simp only [hmix, ← htotal]
    exact hasSum_sum (fun v _ => by
      simpa only [(hL v).2.2, mul_one] using ((hL v).2.1.hasSum).mul_left (coeff v))
  have he (v : W (n + 1)) : DetStructures.countingPushforward π (L v) y =
      ∑' u, edgeFibre a π v u * Q u y :=
    transport_probability_fibre a π P Q hP hQ hπ v y
  simp only [hmix, projected_mixture π L coeff hL, he, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun v _ => (((edgeFibre_countingProbability a π v).2.1).of_nonneg_of_le
    (fun u => mul_nonneg ((edgeFibre_countingProbability a π v).1 u) ((hQ u).1 y))
    (fun u => mul_le_of_le_one_right ((edgeFibre_countingProbability a π v).1 u)
      (DetStructures.countingProbability_le_one (hQ u) y))).mul_left (coeff v))]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hinit]
  rw [tsum_eq_single x]
  · simp [DetStructures.delta]
  · intro u hu; simp [DetStructures.delta, Ne.symm hu]

end InhomogeneousModels
