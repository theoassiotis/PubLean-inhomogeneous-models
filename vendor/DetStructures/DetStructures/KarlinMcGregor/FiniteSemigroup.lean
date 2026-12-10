module
public import DetStructures.Uniformization.BoundsIndependence
public import Mathlib.Analysis.Calculus.MeanValue
                                                                                        
                                                                           
                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator
namespace DetStructures.KM.FiniteSemigroup
theorem eq_exp {S : Type} [Fintype S] [DecidableEq S]
    (F : ℝ → Matrix S S ℝ) (Q : Matrix S S ℝ)
    (hzero : F 0 = 1) (hadd : ∀ t u, F (t + u) = F t * F u)
    (hderiv : HasDerivAt F Q 0) : ∀ t, F t = NormedSpace.exp (t • Q) := by
  have hd (t : ℝ) : HasDerivAt F (F t * Q) t := by
    have h0 : HasDerivAt (fun z => F t * F z) (F t * Q) (t - t) := by
      simpa only [sub_self] using hderiv.const_mul (F t)
    have hshift : HasDerivAt (fun z : ℝ => z - t) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).sub_const t
    have h := HasDerivAt.scomp (h := fun z : ℝ => z - t) t h0 hshift
    have he : (fun z => F t * F (z - t)) = F := by
      funext z
      rw [← hadd]
      congr 1
      ring
    change HasDerivAt (fun z => F t * F (z - t)) (1 • (F t * Q)) t at h
    rw [he, one_smul] at h
    exact h
  let G : ℝ → Matrix S S ℝ := fun t => F t * NormedSpace.exp (t • (-Q))
  have hg (t : ℝ) : HasDerivAt G 0 t := by
    have he := hasDerivAt_exp_smul_const' (-Q) t
    change HasDerivAt (fun z => F z * NormedSpace.exp (z • (-Q))) 0 t
    convert! (hd t).mul he using 1
    simp [Matrix.mul_assoc]
  have hc (t : ℝ) : G t = 1 := by
    calc
      G t = G 0 := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt)
        (fun z => (hg z).deriv) t 0
      _ = 1 := by simp [G, hzero]
  intro t
  have h := congrArg (fun A => A * NormedSpace.exp (t • Q)) (hc t)
  have he : NormedSpace.exp (t • (-Q)) * NormedSpace.exp (t • Q) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute ((Commute.refl (t • Q)).neg_left)]
    simp
  simpa only [G, Matrix.mul_assoc, he, Matrix.mul_one, Matrix.one_mul] using h


end DetStructures.KM.FiniteSemigroup
