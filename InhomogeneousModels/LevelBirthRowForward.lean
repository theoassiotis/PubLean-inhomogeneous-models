module

public import InhomogeneousModels.LevelBirthRow
public import InhomogeneousModels.LevelRowKernelSemigroup
public import DetStructures.KarlinMcGregor

                                                                   
                                                                         
@[expose] public section

open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

theorem levelBirthRow_add (a : Rates) {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (s t : ℝ≥0) (x y : W n) :
    levelBirthRow a u (s + t : ℝ≥0) x y =
      compose (levelBirthRow a u s) (levelBirthRow a u t) x y := by
  obtain ⟨R,C,hR,hC,hgeom⟩ := exists_levelTiltContour .pureBirth a trivial
  have hRp := a.spread_nonneg.trans_lt hR
  apply Complex.ofReal_injective
  rw [compose, Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul, levelBirthRow_eq_levelRowKernel hRp hC]
  exact (levelRowKernel_compose hR hC .pureBirth hgeom s t hu x y).symm

theorem levelBirthRow_zero_of_not_le (a : Rates) {n : ℕ} (u : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (x y : W n) (hxy : ¬ x.val ≤ y.val) :
    levelBirthRow a u t x y = 0 := by
  have h := DetStructures.KM.killedKernel_eq_zero_of_not_le a.toDetEnvironment t x y hxy
  rw [DetStructures.KM.killed_eq_karlinMcGregor, detKarlinMcGregor_eq_birthKilledMinor a t ht] at h
  simp [levelBirthRow, h]

private theorem levelBirthRow_differentiableAt (a : Rates) {n : ℕ} (u : Fin n → ℝ)
    (t : ℝ) (x y : W n) : DifferentiableAt ℝ (fun s => levelBirthRow a u s x y) t := by
  unfold levelBirthRow
  exact (((hasDerivAt_id t).neg.mul_const (∑ i, u i)).exp.mul_const
    (levelWeight a u y / levelWeight a u x)).differentiableAt.mul
      (birthKilledMinor_hasDerivAt a t x y).differentiableAt

                                                                      
                                                                      
theorem levelBirthRow_hasDerivAt_forward_of_finset
    (a : Rates) {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (t : ℝ) (ht : 0 ≤ t)
    (x y : W n) (S : Finset (W n)) (hS : ∀ z, z ∉ S → ¬ z.val ≤ y.val) :
    HasDerivAt (fun s => levelBirthRow a u s x y)
      (∑ z ∈ S, levelBirthRow a u t x z * levelBirthGenerator a u z y) t := by
  let F (s : ℝ) := levelBirthRow a u s x y
  have hdiff : DifferentiableAt ℝ F t := levelBirthRow_differentiableAt a u t x y
  have h₀ : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
  have hleft : HasDerivAt (fun s : ℝ => F (t + s)) (deriv F t) 0 := by
    have hh : HasDerivAt F (deriv F t) ((fun s : ℝ => t + s) 0) := by
      simpa only [add_zero] using hdiff.hasDerivAt
    change HasDerivAt (F ∘ (fun s : ℝ => t+s)) (deriv F t) 0
    simpa only [mul_one] using hh.comp 0 h₀
  have hright : HasDerivAt (fun s => ∑ z ∈ S, levelBirthRow a u t x z * levelBirthRow a u s z y)
      (∑ z ∈ S, levelBirthRow a u t x z * levelBirthGenerator a u z y) 0 :=
    HasDerivAt.fun_sum (fun z _ => (levelBirthRow_hasDerivAt_zero a hu z y).const_mul _)
  have he (s : ℝ) (hs : s ∈ Set.Ici (0 : ℝ)) :
      (∑ z ∈ S, levelBirthRow a u t x z * levelBirthRow a u s z y) = F (t+s) := by
    have hc := levelBirthRow_add a hu (⟨t, ht⟩ : ℝ≥0) (⟨s, hs⟩ : ℝ≥0) x y
    change F (t+s) = (∑' z, levelBirthRow a u t x z * levelBirthRow a u s z y) at hc
    rw [hc]
    symm
    exact tsum_eq_sum fun z hz => by
      rw [levelBirthRow_zero_of_not_le a u s hs z y (hS z hz),mul_zero]
  have hright' := hright.hasDerivWithinAt.congr (fun s hs => (he s hs).symm)
    (he 0 (le_refl 0)).symm
  have hder := (hleft.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hright'.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact hdiff.hasDerivAt.congr_deriv hder

end InhomogeneousModels
