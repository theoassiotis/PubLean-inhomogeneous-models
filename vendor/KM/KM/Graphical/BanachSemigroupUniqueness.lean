module

public import DetStructures.TwoLevel.FiniteODE

                                                                   
                                                              
                                                                          
                                                                             
                                                                       
                                                                 
                                                      
                                                                     
                                                                                 
@[expose] public section
noncomputable section
open Filter Set
namespace KM.Graphical.BanachSemigroupUniqueness

                                                                         
                                                                        
theorem eq_exp_of_right_backward_nonneg
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (F : ℝ → A) (Q : A) (hzero : F 0 = 1)
    (hcont : ContinuousOn F (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt F (Q * F t) (Ici t) t) :
    ∀ t, 0 ≤ t → F t = NormedSpace.exp (t • Q) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let G : ℝ → A := fun t => NormedSpace.exp (t • (-Q)) * F t
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt G 0 (Ici t) t := by
    change HasDerivWithinAt (fun s => NormedSpace.exp (s • (-Q)) * F s) 0 (Ici t) t
    convert (hasDerivAt_exp_smul_const (-Q) t).hasDerivWithinAt.mul (hd t ht) using 1
    simp [mul_assoc]
  have hc (t : ℝ) (ht : 0 ≤ t) : G t = 1 := by
    have hcont' : ContinuousOn G (Icc 0 t) := by
      apply ContinuousOn.mul
      · exact (continuous_iff_continuousAt.mpr fun s =>
          (hasDerivAt_exp_smul_const (-Q) s).continuousAt).continuousOn
      · exact hcont.mono (fun x hx => hx.1)
    have hconst := constant_of_has_deriv_right_zero hcont'
      (fun x hx => hg x hx.1) t (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
    simpa [G,hzero] using hconst
  intro t ht
  have h := congrArg (fun a => NormedSpace.exp (t • Q) * a) (hc t ht)
  have he : NormedSpace.exp (t • Q) * NormedSpace.exp (t • (-Q)) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute ((Commute.refl (t • Q)).neg_right)]
    simp
  simpa only [G, ← mul_assoc, he, one_mul, mul_one] using h



/-- Exact remaining norm-semigroup adapter: a right generator at zero,
nonnegative-time CK and norm continuity imply the operator exponential. -/
theorem eq_exp_of_right_semigroup
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (F : ℝ → A) (Q : A) (hzero : F 0 = 1)
    (hcont : ContinuousOn F (Ici 0))
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t) = F s * F t)
    (hd0 : HasDerivWithinAt F Q (Ici 0) 0) :
    ∀ t, 0 ≤ t → F t = NormedSpace.exp (t • Q) := by
  apply eq_exp_of_right_backward_nonneg F Q hzero hcont
  intro t ht
  have h0 : HasDerivWithinAt (fun s => F s * F t) (Q * F t) (Ici 0) (t-t) := by
    simpa only [sub_self] using hd0.mul_const (F t)
  have hh : HasDerivWithinAt (fun s : ℝ => s-t) 1 (Ici t) t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => s-t) (Ici t) (Ici 0) := by
    intro s hs
    change t ≤ s at hs
    change 0 ≤ s-t
    exact sub_nonneg.mpr hs
  have h := HasDerivWithinAt.scomp (h := fun s : ℝ => s-t) t h0 hh hmaps
  simp only [Function.comp_def, one_smul] at h
  apply h.congr_mono (s := Ici t) (t := Ici t) ?_ ?_ (fun _ h => h)
  · intro s hs
    rw [← hadd (s-t) t (sub_nonneg.mpr hs) ht, sub_add_cancel]
  · rw [sub_self, hzero, one_mul]


#print axioms eq_exp_of_right_backward_nonneg
#print axioms eq_exp_of_right_semigroup
end KM.Graphical.BanachSemigroupUniqueness
