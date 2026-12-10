module
public import KM.Graphical.BanachSemigroupUniqueness

/-! Two-sided norm continuity on nonnegative time for a contractive
semigroup, supplied only its actual right continuity at the identity.
No left-time extension or two-sided generator at zero is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace KM.Graphical.ContractiveSemigroupContinuity

theorem norm_increment_le {A : Type*} [NormedRing A] (F : ℝ → A)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t)=F s*F t)
    (hbound : ∀ t, 0 ≤ t → ‖F t‖ ≤ 1)
    (s h : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ‖F (s+h)-F s‖ ≤ ‖F h-1‖ := by
  have he : F (s+h)-F s = F s*(F h-1) := by rw [hadd s h hs hh]; simp [mul_sub]
  rw [he]
  calc
    _ ≤ ‖F s‖ * ‖F h-1‖ := norm_mul_le _ _
    _ ≤ 1 * ‖F h-1‖ := mul_le_mul_of_nonneg_right (hbound s hs) (norm_nonneg _)
    _ = _ := one_mul _

theorem dist_le_increment {A : Type*} [NormedRing A] (F : ℝ → A)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t)=F s*F t)
    (hbound : ∀ t, 0 ≤ t → ‖F t‖ ≤ 1)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (F s) (F t) ≤ dist (F |s-t|) 1 := by
  rcases le_total s t with hst | hts
  · have h := norm_increment_le F hadd hbound s (t-s) hs (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at h
    simpa only [dist_eq_norm,norm_sub_rev,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr hst)] using h
  · have h := norm_increment_le F hadd hbound t (s-t) ht (sub_nonneg.mpr hts)
    rw [add_sub_cancel] at h
    simpa only [dist_eq_norm,abs_of_nonneg (sub_nonneg.mpr hts)] using h

/-- A contractive nonnegative-time semigroup is norm continuous everywhere
on its time domain as soon as it is right continuous at zero. -/
theorem continuousOn_of_right_zero {A : Type*} [NormedRing A]
    (F : ℝ → A) (hzero : F 0=1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t)=F s*F t)
    (hbound : ∀ t, 0 ≤ t → ‖F t‖ ≤ 1)
    (hcont : ContinuousWithinAt F (Ici 0) 0) : ContinuousOn F (Ici 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδF⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs hst
  have hh : dist |s-t| (0 : ℝ) < δ := by simpa only [Real.dist_eq,sub_zero,abs_abs] using hst
  have hF := hδF (show |s-t| ∈ Ici (0 : ℝ) from abs_nonneg _) hh
  rw [hzero] at hF
  exact (dist_le_increment F hadd hbound s t hs ht).trans_lt hF

end KM.Graphical.ContractiveSemigroupContinuity
