module
public import DetStructures.KernelAssembly.Contours

/-! Finite summation of the literal Psi/Phi contours. Only finite linearity is
needed: each inner integral separates into a constant times an outer factor. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
open scoped BigOperators
namespace DetStructures.KA

theorem finite_pairing_contour (E : Environment) (t R r : ℝ) (hR : E.upper < R)
    (hr : 0 < r) (a n x y : ℕ) :
    (∑ k ∈ Finset.range n, PsiZ E t R ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) x *
      BO.Phi E t r (n - 1 - k) y) =
      -(E.rate x : ℂ)⁻¹ * contour R (fun w => contour r (fun u =>
        ∑ k ∈ Finset.range n, outerFactor E t x ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) w *
          innerFactor E t y (n - 1 - k) u)) := by
  let A (k : ℕ) := outerFactor E t x ((a : ℤ) - ((k + 1 : ℕ) : ℤ))
  let B (k : ℕ) := innerFactor E t y (n - 1 - k)
  have hB (k : ℕ) : CircleIntegrable (B k) 0 r := innerFactor_integrable E t r hr y _
  have hA (k : ℕ) : CircleIntegrable (fun w => A k w * contour r (B k)) 0 R := by
    simpa only [smul_eq_mul, mul_comm] using (outerFactor_integrable E t R hR x _).const_fun_smul (a := contour r (B k))
  have hp (w : ℂ) : contour r (fun u => ∑ k ∈ Finset.range n, A k w * B k u) =
      ∑ k ∈ Finset.range n, A k w * contour r (B k) := by
    rw [CV.contour_sum r _ _ (fun k _ => by simpa only [smul_eq_mul] using (hB k).const_fun_smul (a := A k w))]
    simp only [CV.contour_const_mul]
  change (∑ k ∈ Finset.range n, (-(E.rate x : ℂ)⁻¹ * contour R (A k)) * contour r (B k)) =
    -(E.rate x : ℂ)⁻¹ * contour R (fun w => contour r (fun u => ∑ k ∈ Finset.range n, A k w * B k u))
  simp_rw [hp]
  rw [CV.contour_sum R _ _ (fun k _ => hA k), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [contour_mul_const]
  ring

theorem finite_pairing_geometric (E : Environment) (t R r : ℝ) (hC : GoodContours E R r)
    (a n x y : ℕ) :
    (∑ k ∈ Finset.range n, PsiZ E t R ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) x *
      BO.Phi E t r (n - 1 - k) y) =
      -(E.rate x : ℂ)⁻¹ * contour R (fun w => contour r (fun u =>
        psi E x w * p E y u * Complex.exp (-(t : ℂ) * (w - u)) *
          w ^ ((a : ℤ) - (n : ℤ)) / u ^ n * (w ^ n - u ^ n) / (w - u))) := by
  rw [finite_pairing_contour E t R r hC.1 hC.2.1]
  congr 1
  apply CV.contour_congr (E.upper_pos.trans hC.1).le
  intro w hw
  apply CV.contour_congr hC.2.1.le
  intro u hu
  have hwn := BO.sphere_ne_zero (E.upper_pos.trans hC.1) hw
  have hun := BO.sphere_ne_zero hC.2.1 hu
  have hwu : w ≠ u := by
    have hwR : ‖w‖ = R := by simpa only [mem_sphere_iff_norm, sub_zero] using hw
    have hur : ‖u‖ = r := by simpa only [mem_sphere_iff_norm, sub_zero] using hu
    intro he
    have hrl : r < R := hC.2.2.trans_le ((E.lower_le 0).trans (E.le_upper 0)) |>.trans hC.1
    rw [he, hur] at hwR
    linarith
  have ht (k : ℕ) (hk : k ∈ Finset.range n) :
      outerFactor E t x ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) w * innerFactor E t y (n - 1 - k) u =
        (psi E x w * p E y u * Complex.exp (-(t : ℂ) * (w - u))) *
          (w ^ ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) / u ^ (n - k)) := by
    have hnk : n - 1 - k + 1 = n - k := by have := Finset.mem_range.mp hk; omega
    have he : Complex.exp (-(t : ℂ) * (w - u)) =
        Complex.exp (-(t : ℂ) * w) * Complex.exp ((t : ℂ) * u) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    simp only [outerFactor, innerFactor, hnk, he]
    ring
  change (∑ k ∈ Finset.range n, outerFactor E t x ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) w *
    innerFactor E t y (n - 1 - k) u) = _
  rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, mixed_geometric_sum a n w u hwn hun hwu]
  ring

end DetStructures.KA
