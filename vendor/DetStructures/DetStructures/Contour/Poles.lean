module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Algebra.BigOperators.Group.List.Basic

                                                                                         
                                                                                                       
                                                                                                                   
@[expose] public section
set_option autoImplicit false

open Complex Metric

namespace DetStructures.Contour

noncomputable def poleProduct (l : List ℂ) (z : ℂ) : ℂ :=
  (l.map fun a => (z - a)⁻¹).prod

@[simp] theorem poleProduct_nil (z : ℂ) : poleProduct [] z = 1 := rfl
@[simp] theorem poleProduct_cons (a : ℂ) (l : List ℂ) (z : ℂ) :
    poleProduct (a :: l) z = (z - a)⁻¹ * poleProduct l z := rfl

theorem poleProduct_continuousOn (l : List ℂ) (c : ℂ) (R : ℝ)
    (hl : ∀ a ∈ l, a ∈ ball c R) :
    ContinuousOn (poleProduct l) (sphere c R) := by
  induction l with
  | nil => exact continuousOn_const
  | cons a l ih =>
    apply ContinuousOn.mul _ (ih fun b hb => hl b (by simp [hb]))
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz
      (Set.disjoint_left.mp sphere_disjoint_ball · (hl a (by simp))))

theorem poleProduct_circleIntegrable (l : List ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hl : ∀ a ∈ l, a ∈ ball c R) :
    CircleIntegrable (poleProduct l) c R :=
  (poleProduct_continuousOn l c R hl).circleIntegrable hR

/-- The sum of residues of a proper product of inverse linear factors. This includes
arbitrarily repeated poles, so no distinctness assumption is needed on spatial rates. -/
theorem integral_poleProduct (l : List ℂ) (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hl : ∀ a ∈ l, a ∈ ball c R) :
    (∮ z in C(c, R), poleProduct l z) =
      if l.length = 1 then 2 * Real.pi * I else 0 := by
  classical
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    rw [← hn]
    cases l with
    | nil =>
      simpa only [poleProduct_nil, List.length_nil, Nat.zero_ne_one, ite_false] using
        (differentiable_const (c := (1 : ℂ))).differentiableOn.diffContOnCl.circleIntegral_eq_zero
          (c := c) hR
    | cons a l =>
      have ha : a ∈ ball c R := hl a (by simp)
      by_cases hall : ∀ b ∈ a :: l, b = a
      · have heq := List.eq_replicate_length.mpr hall
        rw [heq]
        simp only [poleProduct, List.map_replicate, List.prod_replicate, List.length_replicate]
        by_cases hone : (a :: l).length = 1
        · simp only [hone, pow_one, ite_true]
          exact circleIntegral.integral_sub_inv_of_mem_ball ha
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hone h))]
          have hexp : -((a :: l).length : ℤ) ≠ -1 := by
            omega
          convert circleIntegral.integral_sub_zpow_of_ne hexp c a R using 2
          simp only [zpow_neg, zpow_natCast, inv_pow]
      · push Not at hall
        obtain ⟨b, hb, hba⟩ := hall
        have hbl : b ∈ l := by simpa only [List.mem_cons, hba, false_or] using hb
        let q := l.erase b
        have hperm : l.Perm (b :: q) := List.perm_cons_erase hbl
        have hq : ∀ d ∈ q, d ∈ ball c R := fun d hd =>
          hl d (List.mem_cons_of_mem a (List.mem_of_mem_erase hd))
        have hA : ∀ d ∈ a :: q, d ∈ ball c R := by simpa using And.intro ha hq
        have hB : ∀ d ∈ b :: q, d ∈ ball c R := by
          simpa using And.intro (hl b hb) hq
        have hlen : (a :: q).length = l.length := by
          dsimp [q]; simp only [List.length_erase_of_mem hbl]
          have := List.length_pos_of_mem hbl
          omega
        have hlenB : (b :: q).length = (a :: q).length := rfl
        have hlt : (a :: q).length < n := by simp only [List.length_cons] at hn; omega
        have hIA := ih _ hlt (a :: q) hA rfl
        have hIB := ih _ (hlenB.trans_lt hlt) (b :: q) hB rfl
        calc
          (∮ z in C(c, R), poleProduct (a :: l) z) =
              ∮ z in C(c, R), (a - b)⁻¹ *
                (poleProduct (a :: q) z - poleProduct (b :: q) z) := by
            apply circleIntegral.integral_congr hR
            intro z hz
            have hza : z - a ≠ 0 := sub_ne_zero.mpr
              (ne_of_mem_of_not_mem hz (Set.disjoint_left.mp sphere_disjoint_ball · ha))
            have hzb : z - b ≠ 0 := sub_ne_zero.mpr
              (ne_of_mem_of_not_mem hz (Set.disjoint_left.mp sphere_disjoint_ball · (hl b hb)))
            have hab : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
            simp only [poleProduct_cons]
            have hp : poleProduct l z = (z - b)⁻¹ * poleProduct q z :=
              (hperm.map (fun d => (z - d)⁻¹)).prod_eq
            rw [hp]
            field_simp
            ring
          _ = (a - b)⁻¹ * ((∮ z in C(c, R), poleProduct (a :: q) z) -
                ∮ z in C(c, R), poleProduct (b :: q) z) := by
            rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub
              (poleProduct_circleIntegrable _ c R hR hA)
              (poleProduct_circleIntegrable _ c R hR hB)]
          _ = if (a :: l).length = 1 then 2 * Real.pi * I else 0 := by
            rw [hIA, hIB, hlenB, sub_self, mul_zero]
            have : (a :: l).length ≠ 1 := by
              simp only [List.length_cons]; have := List.length_pos_of_mem hbl; omega
            rw [ite_eq_right this]

end DetStructures.Contour
