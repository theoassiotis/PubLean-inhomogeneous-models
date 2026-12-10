module

public import InhomogeneousModels.ScalarRational
public import InhomogeneousModels.ScalarToeplitz

@[expose] public section

open Set

noncomputable section
namespace InhomogeneousModels
namespace Contour

/-- Finite rational contour deformation with multiplicities. The poles can be
inside or outside, provided their winding numbers agree on both contours. -/
theorem integral_inverseProduct_eq_of_winding_eq (C D : Contour) (nodes : List ℂ)
    (havoid : ∀ b ∈ nodes, b ∉ C.trace ∧ b ∉ D.trace)
    (hwinding : ∀ b ∈ nodes, winding C.curve b = winding D.curve b) :
    C.integral (inverseProduct nodes) = D.integral (inverseProduct nodes) := by
  classical
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | h n ih =>
    cases nodes with
    | nil =>
      exact C.rationalCalculus.integral_one.trans D.rationalCalculus.integral_one.symm
    | cons a bs =>
      have ha := havoid a (by simp)
      cases bs with
      | nil =>
        have heq : inverseProduct [a] = fun z => (z - a)⁻¹ := by funext z; simp
        rw [heq, integral_inv_sub, integral_inv_sub]
        exact hwinding a (by simp)
      | cons c cs =>
        let bs := c :: cs
        have hbs : ∀ b ∈ bs, b ∉ C.trace ∧ b ∉ D.trace :=
          fun b hb => havoid b (List.mem_cons_of_mem _ hb)
        have hwbs : ∀ b ∈ bs, winding C.curve b = winding D.curve b :=
          fun b hb => hwinding b (List.mem_cons_of_mem _ hb)
        by_cases hall : ∀ b ∈ bs, b = a
        · have heq : inverseProduct (a :: bs) = fun z => (z - a)⁻¹ ^ (a :: bs).length := by
            funext z
            unfold inverseProduct
            convert List.prod_eq_pow_length ((a :: bs).map (fun b => (z-b)⁻¹)) ((z-a)⁻¹) (by
              intro x hx
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
              have hb' : b = a := by
                rcases List.mem_cons.mp hb with hb | hb
                · exact hb
                · exact hall b hb
              rw [hb']) using 1
            simp
          rw [show a :: c :: cs = a :: bs from rfl, heq,
            C.rationalCalculus.integral_inverse_pow a ha.1 _ (by simp [bs]),
            D.rationalCalculus.integral_inverse_pow a ha.2 _ (by simp [bs])]
        · push Not at hall
          obtain ⟨b, hb, hba⟩ := hall
          let rest := bs.erase b
          have hp : bs.Perm (b :: rest) := List.perm_cons_erase hb
          have hrest : ∀ d ∈ rest, d ∉ C.trace ∧ d ∉ D.trace := by
            intro d hd
            exact hbs d (hp.mem_iff.mpr (List.mem_cons_of_mem _ hd))
          have hwrest : ∀ d ∈ rest, winding C.curve d = winding D.curve d := by
            intro d hd
            exact hwbs d (hp.mem_iff.mpr (List.mem_cons_of_mem _ hd))
          have hlen : (a :: rest).length < n := by
            have := hp.length_eq
            dsimp [bs] at this
            simp only [List.length_cons] at this hn ⊢
            omega
          have hi₁ := ih _ hlen (a :: rest) (fun d hd => by
            rcases List.mem_cons.mp hd with he | hd
            · subst d; exact ha
            · exact hrest d hd) (fun d hd => by
            rcases List.mem_cons.mp hd with he | hd
            · subst d; exact hwinding a (by simp)
            · exact hwrest d hd) rfl
          have hi₂ := ih _ (show (b :: rest).length < n by simpa using hlen)
            (b :: rest) (fun d hd => by
              rcases List.mem_cons.mp hd with he | hd
              · subst d; exact hbs b hb
              · exact hrest d hd) (fun d hd => by
              rcases List.mem_cons.mp hd with he | hd
              · subst d; exact hwbs b hb
              · exact hwrest d hd) rfl
          have hsplit (E : Contour) (hE : ∀ d ∈ a :: bs, d ∉ E.trace) :
              E.integral (inverseProduct (a :: bs)) = (a - b)⁻¹ *
                (E.integral (inverseProduct (a :: rest)) - E.integral (inverseProduct (b :: rest))) := by
            have hrestE : ∀ d ∈ rest, d ∉ E.trace := by
              intro d hd
              exact hE d (List.mem_cons_of_mem _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hd)))
            have hcont₁ := inverseProduct_continuousOn E (a :: rest) (fun d hd => by
              rcases List.mem_cons.mp hd with he | hd
              · subst d; exact hE a (by simp)
              · exact hrestE d hd)
            have hcont₂ := inverseProduct_continuousOn E (b :: rest) (fun d hd => by
              rcases List.mem_cons.mp hd with he | hd
              · subst d; exact hE b (List.mem_cons_of_mem _ hb)
              · exact hrestE d hd)
            have heq : EqOn (inverseProduct (a :: bs))
                (fun z => (a - b)⁻¹ * (inverseProduct (a :: rest) z - inverseProduct (b :: rest) z)) E.trace := by
              intro z hz
              rw [inverseProduct_cons, inverseProduct_perm hp]
              simp only [inverseProduct_cons]
              have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun he => hE a (by simp) (he ▸ hz))
              have hzb : z - b ≠ 0 := sub_ne_zero.mpr
                (fun he => hE b (List.mem_cons_of_mem _ hb) (he ▸ hz))
              have hab : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
              field_simp
              ring
            rw [E.integral_congr heq, E.integral_const_mul, E.integral_sub hcont₁ hcont₂]
          rw [show a :: c :: cs = a :: bs from rfl,
            hsplit C (fun d hd => (havoid d hd).1), hsplit D (fun d hd => (havoid d hd).2), hi₁, hi₂]

/-- Deformation for a holomorphic numerator and finitely many poles. Pole
positions with winding zero are permitted, and repeated poles are retained. -/
theorem integral_mul_inverseProduct_eq_of_winding_eq (C D : Contour) {s : Set ℂ}
    (hs : Convex ℝ s) (ho : IsOpen s) (hC : C.trace ⊆ s) (hD : D.trace ⊆ s)
    (nodes : List ℂ) (hnodes : ∀ b ∈ nodes, b ∈ s)
    (havoid : ∀ b ∈ nodes, b ∉ C.trace ∧ b ∉ D.trace)
    (hwinding : ∀ b ∈ nodes, winding C.curve b = winding D.curve b)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f s) :
    C.integral (fun z => f z * inverseProduct nodes z) =
      D.integral (fun z => f z * inverseProduct nodes z) := by
  induction nodes generalizing f with
  | nil =>
    simpa only [inverseProduct_nil, mul_one] using
      (C.integral_eq_zero_of_differentiableOn hs ho hC hf).trans
        (D.integral_eq_zero_of_differentiableOn hs ho hD hf).symm
  | cons b bs ih =>
    have hds := (Complex.differentiableOn_dslope (f := f)
      (ho.mem_nhds (hnodes b List.mem_cons_self))).2 hf
    have hsplit (E : Contour) (hE : E.trace ⊆ s)
        (hnE : ∀ u ∈ b :: bs, u ∉ E.trace) :
        E.integral (fun z => f z * inverseProduct (b :: bs) z) =
          E.integral (fun z => dslope f b z * inverseProduct bs z) +
            f b * E.integral (inverseProduct (b :: bs)) := by
      have heq : EqOn (fun z => f z * inverseProduct (b :: bs) z)
          (fun z => dslope f b z * inverseProduct bs z + f b * inverseProduct (b :: bs) z)
          E.trace := by
        intro z hz
        have hne : z ≠ b := fun he => hnE b List.mem_cons_self (he ▸ hz)
        simp only [dslope_of_ne f hne, slope, smul_eq_mul, vsub_eq_sub, inverseProduct_cons]
        ring
      have hcont := inverseProduct_continuousOn E (b :: bs) hnE
      have hcont' := inverseProduct_continuousOn E bs (fun u hu => hnE u (List.mem_cons_of_mem _ hu))
      rw [E.integral_congr heq,
        E.integral_add (f := fun z => dslope f b z * inverseProduct bs z)
          (g := fun z => f b * inverseProduct (b :: bs) z)
          ((hds.continuousOn.mono hE).mul hcont') (continuousOn_const.mul hcont),
        E.integral_const_mul]
    rw [hsplit C hC (fun u hu => (havoid u hu).1),
      hsplit D hD (fun u hu => (havoid u hu).2),
      C.integral_inverseProduct_eq_of_winding_eq D (b :: bs) havoid hwinding,
      ih (fun u hu => hnodes u (List.mem_cons_of_mem _ hu))
        (fun u hu => havoid u (List.mem_cons_of_mem _ hu))
        (fun u hu => hwinding u (List.mem_cons_of_mem _ hu)) hds]

/-- The entire-numerator form needed to transfer meromorphic model symbols
between arbitrary contours meeting Figure 4's winding prescriptions. -/
theorem integral_mul_inverseProduct_eq_of_entire (C D : Contour) (nodes : List ℂ)
    (havoid : ∀ b ∈ nodes, b ∉ C.trace ∧ b ∉ D.trace)
    (hwinding : ∀ b ∈ nodes, winding C.curve b = winding D.curve b)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    C.integral (fun z => f z * inverseProduct nodes z) =
      D.integral (fun z => f z * inverseProduct nodes z) :=
  C.integral_mul_inverseProduct_eq_of_winding_eq D convex_univ isOpen_univ
    (subset_univ _) (subset_univ _) nodes (fun _ _ => mem_univ _) havoid hwinding hf.differentiableOn

end Contour
end InhomogeneousModels
