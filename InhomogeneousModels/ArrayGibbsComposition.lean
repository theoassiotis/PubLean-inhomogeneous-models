module

public import InhomogeneousModels.DiscreteGibbs
public import DetStructures.Uniformization.Semigroup
public import DetStructures.MarkovFunctions.Evolution

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- Compose two Gibbs-preserving transitions. Each array kernel is an honest
counting probability, and the intermediate row and array probabilities can
therefore be summed in either order. -/
theorem arrayGibbsFibre_compose_hasSum (a : Rates) {n : ℕ}
    {P Q : Array (n + 1) → Array (n + 1) → ℝ} {U V : W (n + 1) → W (n + 1) → ℝ}
    (hP : ∀ x, DetStructures.CountingProbability (P x))
    (hQ : ∀ x, DetStructures.CountingProbability (Q x))
    (hU : ∀ x, DetStructures.CountingProbability (U x))
    (hfirst : ∀ y z, HasSum (fun q => arrayGibbsFibre a y q * P q z)
      (U y (topRow z) * arrayGibbsFibre a (topRow z) z))
    (hsecond : ∀ y z, HasSum (fun q => arrayGibbsFibre a y q * Q q z)
      (V y (topRow z) * arrayGibbsFibre a (topRow z) z))
    (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * compose P Q q z)
      (compose U V y (topRow z) * arrayGibbsFibre a (topRow z) z) := by
  let L := arrayGibbsFibre a (n := n)
  have hL := arrayGibbsFibre_countingProbability a (n := n)
  have hPQ (q : Array (n + 1)) : DetStructures.CountingProbability (compose P Q q) :=
    DetStructures.countingProbability_mixture (hP q) hQ
  have hs : Summable (fun q => L y q * compose P Q q z) :=
    (hL y).2.1.of_nonneg_of_le (fun q => mul_nonneg ((hL y).1 q) ((hPQ q).1 z))
      (fun q => mul_le_of_le_one_right ((hL y).1 q) (DetStructures.countingProbability_le_one (hPQ q) z))
  apply hs.hasSum_iff.mpr
  calc
    _ = ∑' r, (∑' q, L y q * P q r) * Q r z :=
      (DetStructures.counting_matrix_assoc hL hP hQ y z).symm
    _ = ∑' r, (U y (topRow r) * L (topRow r) r) * Q r z := by
      apply tsum_congr
      intro r
      rw [(hfirst y r).tsum_eq]
    _ = ∑' w, U y w * (∑' r, L w r * Q r z) := by
      rw [← DetStructures.counting_matrix_assoc hU hL hQ y z]
      apply tsum_congr
      intro r
      rw [DetStructures.MarkovFunctions.linked_density topRow L (arrayGibbsFibre_support a) (U y) r]
    _ = _ := by
      have he (w : W (n + 1)) : (∑' r, L w r * Q r z) =
          V w (topRow z) * L (topRow z) z := (hsecond w z).tsum_eq
      simp_rw [he, ← mul_assoc, tsum_mul_right]
      rfl

theorem arrayGibbsFibre_delta_hasSum (a : Rates) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * delta q z)
      (delta y (topRow z) * arrayGibbsFibre a (topRow z) z) := by
  have hh (q : Array (n+1)) : arrayGibbsFibre a y q * delta q z =
      if q = z then arrayGibbsFibre a y z else 0 := by
    by_cases hq : q = z
    · subst q; simp [delta]
    · simp [delta, hq]
  simp only [hh]
  have hv : delta y (topRow z) * arrayGibbsFibre a (topRow z) z = arrayGibbsFibre a y z := by
    by_cases he : topRow z = y
    · subst y; simp [delta]
    · simp [delta, Ne.symm he, arrayGibbsFibre_support a y z he]
  rw [hv]
  exact hasSum_ite_eq _ _

end InhomogeneousModels
