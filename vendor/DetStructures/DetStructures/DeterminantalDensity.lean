module
public import DetStructures.DeterminantalDensity.Top
public import DetStructures.Multilevel.Fibre
public import DetStructures.HarmonicSemigroup

/-! Actual packed Gibbs densities in the source determinant-product form
(Section 3.1, equations (31)–(32)). The normalization is explicit and positive;
its probability conclusion comes from the checked Gibbs construction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity

/-- The explicit source normalization at top dimension N. -/
def normalizer (E : Environment) (N : ℕ) : ℝ :=
  h E N (packedChamber N).val * topConstant E N

theorem normalizer_pos (E : Environment) (N : ℕ) : 0 < normalizer E N :=
  mul_pos (h_pos E _ (packedChamber N).property) (topConstant_pos E N)

def packedGibbs (E : Environment) (N : ℕ) (t : ℝ) : State (N + 1) → ℝ :=
  gibbs E N (fun y => doobKM E (N + 1) t (packedChamber (N + 1)).val y)

/-- The actual contour determinant product, zero away from admissible arrays.
The top determinant is real by its proved identification with the birth law. -/
def density (E : Environment) (N : ℕ) (t R : ℝ) (a : State (N + 1)) : ℝ :=
  if Admissible a then
    (psiMatrix E t R (top a)).det.re / normalizer E (N + 1) *
      ∏ k ∈ Finset.range N, (linkMatrix E (row a k) (row a (k + 1))).det
  else 0

theorem density_eq_real_determinants (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (a : State (N + 1)) :
    density E N t R a = if Admissible a then
      (psiRealMatrix E t R (top a)).det / normalizer E (N + 1) *
        ∏ k ∈ Finset.range N, (linkMatrix E (row a k) (row a (k + 1))).det
      else 0 := by
  rw [psiRealMatrix_det E t ht R hR]
  rfl

theorem row_strictMono {N : ℕ} (a : State (N + 1)) (ha : Admissible a)
    (k : ℕ) (hk : k ≤ N) : StrictMono (row a k) := by
  intro i j hij
  have hi : i.val < N + 1 := by omega
  have hj : j.val < N + 1 := by omega
  have hh := ha.2.1 ⟨k, by omega⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij (by change j.val ≤ k; omega)
  simpa [row, entry, hi, hj, show k < N + 1 by omega] using hh

theorem h_one (E : Environment) (x : Row 1) : h E 1 x = 1 := by
  simp [h, link, Interlaces, StrictMono]

/-- Actual Doob-link factors telescope through every positive row harmonic. -/
theorem doobLink_product (E : Environment) {N : ℕ} (a : State (N + 1))
    (ha : Admissible a) (k : ℕ) (hk : k ≤ N) :
    (∏ i ∈ Finset.range k, doobLink E (row a (i + 1)) (row a i)) =
      (h E (k + 1) (row a k))⁻¹ *
        ∏ i ∈ Finset.range k, link E (row a (i + 1)) (row a i) := by
  induction k with
  | zero => simp [h_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih (by omega)]
    unfold doobLink
    have h₁ := (h_pos E _ (row_strictMono a ha k (by omega))).ne'
    have h₂ := (h_pos E _ (row_strictMono a ha (k + 1) hk)).ne'
    field_simp

/-- The h factors cancel before any determinant-product replacement. -/
theorem packedGibbs_raw (E : Environment) (N : ℕ) (t : ℝ)
    (a : State (N + 1)) (ha : Admissible a) :
    packedGibbs E N t a =
      karlinMcGregor E (N + 1) t (packedChamber (N + 1)).val (top a) /
        h E (N + 1) (packedChamber (N + 1)).val *
          ∏ k ∈ Finset.range N, link E (row a (k + 1)) (row a k) := by
  simp only [packedGibbs, gibbs, ite_eq_left ha]
  rw [doobLink_product E a ha N (le_refl N)]
  unfold doobKM
  have htop := (h_pos E (top a) (admissible_top_strictMono a ha)).ne'
  have hpack := (h_pos E _ (packedChamber (N + 1)).property).ne'
  change (h E (N + 1) (top a) / _ * _) * ((h E (N + 1) (top a))⁻¹ * _) = _
  field_simp

theorem linkMatrix_product (E : Environment) {N : ℕ} (a : State (N + 1)) (ha : Admissible a) :
    (∏ k ∈ Finset.range N, (linkMatrix E (row a k) (row a (k + 1))).det) =
      ∏ k ∈ Finset.range N, link E (row a (k + 1)) (row a k) := by
  apply Finset.prod_congr rfl
  intro k hk
  exact linkMatrix_det E
    ⟨row a k, row_strictMono a ha k (by have := Finset.mem_range.mp hk; omega)⟩
    ⟨row a (k + 1), row_strictMono a ha (k + 1) (Finset.mem_range.mp hk)⟩

                                                                                
theorem density_eq_packedGibbs (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) : density E N t R = packedGibbs E N t := by
  funext a
  by_cases ha : Admissible a
  · rw [density, ite_eq_left ha, linkMatrix_product E a ha, packedGibbs_raw E N t a ha]
    rw [psiMatrix_det E t ht R hR]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    unfold normalizer
    have hC := (topConstant_pos E (N + 1)).ne'
    have hpack := (h_pos E _ (packedChamber (N + 1)).property).ne'
    change (topConstant E (N + 1) * karlinMcGregor E (N + 1) t (fun i => i.val) (top a)) /
      (h E (N + 1) (packedChamber (N + 1)).val * topConstant E (N + 1)) * _ = _
    field_simp
    dsimp only [packedChamber]
    ring
  · simp [density, packedGibbs, gibbs, ha]

/-- The source determinant product written literally with the complex outer
contours, including zero away from admissible arrays. -/
theorem packedGibbs_eq_determinants (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (a : State (N + 1)) :
    (packedGibbs E N t a : ℂ) =
      if Admissible a then (normalizer E (N + 1) : ℂ)⁻¹ *
        (psiMatrix E t R (top a)).det *
          ∏ k ∈ Finset.range N, ((linkMatrix E (row a k) (row a (k + 1))).det : ℂ)
      else 0 := by
  by_cases ha : Admissible a
  · rw [ite_eq_left ha, packedGibbs_raw E N t a ha, psiMatrix_det E t ht R hR]
    have hp : (∏ k ∈ Finset.range N,
        ((linkMatrix E (row a k) (row a (k + 1))).det : ℂ)) =
        ((∏ k ∈ Finset.range N, link E (row a (k + 1)) (row a k)) : ℝ) := by
      rw [← Complex.ofReal_prod, linkMatrix_product E a ha]
    rw [hp]
    simp only [normalizer, Complex.ofReal_mul, Complex.ofReal_div]
    have hC : (topConstant E (N + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (topConstant_pos E (N + 1)).ne'
    have hpack : (h E (N + 1) (packedChamber (N + 1)).val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (h_pos E _ (packedChamber (N + 1)).property).ne'
    field_simp
    dsimp only [packedChamber]
    ring
  · simp [packedGibbs, gibbs, ha]

/-- Probability of the actual packed Gibbs density is inherited from its
honest chamber semigroup and the honest conditional Gibbs link. -/
theorem packedGibbs_countingProbability (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    CountingProbability (packedGibbs E N t) := by
  have hw : CountingProbability (fun x : W (N + 1) =>
      doobKM E (N + 1) t (packedChamber (N + 1)).val x.val) := by
    have hs := chamberKM_stochasticSemigroup E (N + 1)
    exact ⟨hs.1 t ht (packedChamber (N + 1)), hs.2.1 t ht (packedChamber (N + 1))⟩
  have hm := countingProbability_mixture hw (fun x => Multilevel.arrayFibre_countingProbability E N x)
  have he : packedGibbs E N t = fun a => ∑' x : W (N + 1),
      doobKM E (N + 1) t (packedChamber (N + 1)).val x.val * Multilevel.arrayFibre E N x a := by
    funext a
    exact Multilevel.gibbs_eq_mixture E N _ a
  rw [he]
  exact hm

/-- The displayed determinant product is a normalized, nonnegative summable
counting density, with its explicit strictly positive normalizer. -/
theorem density_countingProbability (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) : CountingProbability (density E N t R) := by
  rw [density_eq_packedGibbs E N t ht R hR]
  exact packedGibbs_countingProbability E N t ht

end DetStructures.DeterminantalDensity
