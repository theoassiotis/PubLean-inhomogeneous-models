module

public import InhomogeneousModels.ScalarRational
public import InhomogeneousModels.ScalarToeplitz

@[expose] public section

open Set

noncomputable section

namespace InhomogeneousModels

namespace Contour

/-- The two contours enclose the same finite set of poles, with multiplicities
permitted. Removing one pole by a divided difference gives contour invariance. -/
theorem integral_mul_inverseProduct_eq (C D : Contour) {s : Set ℂ}
    (hs : Convex ℝ s) (ho : IsOpen s) (hC : C.trace ⊆ s) (hD : D.trace ⊆ s)
    (nodes : List ℂ) (hn : ∀ b ∈ nodes, b ∈ C.inside ∧ b ∈ D.inside ∧ b ∈ s)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f s) :
    C.integral (fun z => f z * inverseProduct nodes z) =
      D.integral (fun z => f z * inverseProduct nodes z) := by
  induction nodes generalizing f with
  | nil =>
    simpa only [inverseProduct_nil, mul_one] using
      (C.integral_eq_zero_of_differentiableOn hs ho hC hf).trans
        (D.integral_eq_zero_of_differentiableOn hs ho hD hf).symm
  | cons b bs ih =>
    obtain ⟨hbC, hbD, hbs⟩ := hn b (List.mem_cons_self)
    have hds := (Complex.differentiableOn_dslope (f := f) (ho.mem_nhds hbs)).2 hf
    have hsplit (E : Contour) (hE : E.trace ⊆ s)
        (hnE : ∀ u ∈ b :: bs, u ∈ E.inside) :
        E.integral (fun z => f z * inverseProduct (b :: bs) z) =
          E.integral (fun z => dslope f b z * inverseProduct bs z) +
            f b * (if (b :: bs).length = 1 then 1 else 0) := by
      have heq : EqOn (fun z => f z * inverseProduct (b :: bs) z)
          (fun z => dslope f b z * inverseProduct bs z + f b * inverseProduct (b :: bs) z)
          E.trace := by
        intro z hz
        have hne : z ≠ b := fun he => (hnE b List.mem_cons_self).1 (he ▸ hz)
        simp only [dslope_of_ne f hne, slope, smul_eq_mul, vsub_eq_sub, inverseProduct_cons]
        ring
      have hcont := inverseProduct_continuousOn E (b :: bs) (fun u hu => (hnE u hu).1)
      have hcont' := inverseProduct_continuousOn E bs
        (fun u hu => (hnE u (List.mem_cons_of_mem _ hu)).1)
      rw [E.integral_congr heq,
        E.integral_add (f := fun z => dslope f b z * inverseProduct bs z)
          (g := fun z => f b * inverseProduct (b :: bs) z)
          ((hds.continuousOn.mono hE).mul hcont') (continuousOn_const.mul hcont),
        E.integral_const_mul, E.integral_inverseProduct _ hnE]
    rw [hsplit C hC (fun u hu => (hn u hu).1), hsplit D hD (fun u hu => (hn u hu).2.1),
      ih (fun u hu => hn u (List.mem_cons_of_mem _ hu)) hds]

end Contour

/-- The rate poles up to the given index, in their original order. -/
def ratePoles (a : Rates) (n : ℕ) : List ℂ :=
  (List.range n).map (fun k => (a.atSite k : ℂ))

theorem p_inv_eq_inverseProduct (a : Rates) (n : ℕ) (z : ℂ) :
    (p a n z)⁻¹ = (∏ k ∈ Finset.range n, (-(a.atSite k : ℂ))) *
      inverseProduct (ratePoles a n) z := by
  induction n with
  | zero => simp [ratePoles]
  | succ n ih =>
    have hfactor : (1 - z / (a.atSite n : ℂ))⁻¹ =
        (-(a.atSite n : ℂ)) * (z - (a.atSite n : ℂ))⁻¹ := by
      have heq : 1 - z / (a.atSite n : ℂ) = (z - (a.atSite n : ℂ)) / (-(a.atSite n : ℂ)) := by
        field_simp [a.atSite_ne_zero n]
        ring
      rw [heq, inv_div, div_eq_mul_inv]
    simp only [p_succ, mul_inv_rev, ih, hfactor, Finset.prod_range_succ, ratePoles,
      List.range_succ, List.map_append, List.map_cons, List.map_nil, inverseProduct_append,
      inverseProduct_cons, inverseProduct_nil, mul_one]
    ring

/-- Contour deformation for (30). Every rate pole needed for the integral is inside
both contours and their traces lie in the common half-plane. -/
theorem toeplitz_contour_eq {a : Rates} {R : ℝ} {C D : Contour}
    (hC : RateContour a R C) (hD : RateContour a R D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (x y : ℕ) :
    toeplitz a C f x y = toeplitz a D f x y := by
  unfold toeplitz
  congr 1
  let c : ℂ := ∏ k ∈ Finset.range (y + 1), (-(a.atSite k : ℂ))
  have heq (z : ℂ) : p a x z / p a (y + 1) z * f z =
      c * ((p a x z * f z) * inverseProduct (ratePoles a (y + 1)) z) := by
    unfold c
    rw [div_eq_mul_inv, p_inv_eq_inverseProduct]
    ring
  simp_rw [heq, Contour.integral_const_mul]
  congr 1
  apply Contour.integral_mul_inverseProduct_eq C D (convex_halfPlane R) (isOpen_halfPlane R)
    (fun _ hz => hC.1 (Or.inl hz)) (fun _ hz => hD.1 (Or.inl hz))
  · intro z hz
    rcases List.mem_map.mp hz with ⟨k, _, rfl⟩
    exact ⟨hC.2 k, hD.2 k, hC.1 (Or.inr (hC.2 k))⟩
  · exact (differentiable_p a x).differentiableOn.mul hf

end InhomogeneousModels
