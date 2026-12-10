module

public import InhomogeneousModels.BridgeScalarParameters

/-! Elementary root/pole and annulus separation from Proposition13.17.
All inequalities are strict, and zero α/β factors are handled without
inventing poles at the totalized reciprocal of zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeScalar

variable {A B T : ℕ} {c : ℝ} {α : Fin A → ℝ} {β : Fin B → ℝ}
    {t : Fin T → ℝ} {H : Finset (Fin A)}

theorem high_positive (hc : 0 < c) (hc3 : c < 1/3) (h : Bounds c α β t H)
    (i : Fin A) (hi : i ∈ H) : 0 < α i := by
  have h2 : 0 < 2-2*c := by linarith
  exact (inv_pos.mpr h2).trans (h.2.2.2.1 i hi).1

theorem alpha_lt_one (hc : 0 < c) (hc3 : c < 1/3) (h : Bounds c α β t H)
    (i : Fin A) : α i < 1 := by
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have ha := h.1 i
  by_cases hi : i ∈ H
  · have hh := (hp.2.2.2.1 i hi).2
    nlinarith
  · have hh := hp.2.2.2.2.1 i hi
    have h2 : 0 < 2-2*c := by linarith
    nlinarith

theorem high_root_bounds (hc : 0 < c) (hc3 : c < 1/3) (h : Bounds c α β t H)
    (i : Fin A) (hi : i ∈ H) :
    c < (1-α i)/α i ∧ (1-α i)/α i < 1-2*c := by
  have ha := high_positive hc hc3 h i hi
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have hh := hp.2.2.2.1 i hi
  constructor
  · apply (lt_div_iff₀ ha).2
    nlinarith [hh.2]
  · apply (div_lt_iff₀ ha).2
    nlinarith [hh.1]

theorem low_root_bound (hc : 0 < c) (hc3 : c < 1/3) (h : Bounds c α β t H)
    (i : Fin A) (hi : i ∉ H) (ha : 0 < α i) :
    (1-2*c)⁻¹ < (1-α i)/α i := by
  have hd : 0 < 1-2*c := by linarith
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have hh := hp.2.2.2.2.1 i hi
  rw [inv_eq_one_div]
  apply (div_lt_div_iff₀ hd ha).2
  nlinarith

theorem geometric_pole_bound (hc : 0 < c) (hc3 : c < 1/3) (h : Bounds c α β t H)
    (i : Fin B) (hb : 0 < β i) :
    (1-2*c)⁻¹ < (1+β i)/β i := by
  have hd : 0 < 1-2*c := by linarith
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have hh := hp.2.2.2.2.2 i
  rw [inv_eq_one_div]
  apply (div_lt_div_iff₀ hd hb).2
  nlinarith

theorem low_inverse_radius_bound (hc : 0 < c) (hc3 : c < 1/3) (h : Bounds c α β t H)
    (i : Fin A) (hi : i ∉ H) : α i/(1-α i) < 1-2*c := by
  have hd := sub_pos.mpr (alpha_lt_one hc hc3 h i)
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  apply (div_lt_iff₀ hd).2
  nlinarith [hp.2.2.2.2.1 i hi]

theorem geometric_inverse_radius_bound (hc : 0 < c) (hc3 : c < 1/3)
    (h : Bounds c α β t H) (i : Fin B) : β i/(1+β i) < 1-2*c := by
  have hp := (bounds_iff_polynomial hc hc3 α β t H).mp h
  have hb := h.2.1 i
  apply (div_lt_iff₀ (by linarith : 0 < 1+β i)).2
  nlinarith [hp.2.2.2.2.2 i]

/-- A single strict radius separates every high Bernoulli zero from all
remaining Bernoulli zeros/geometric poles. Zero parameters contribute0
inverse radius and hence no fictitious pole. -/
theorem exists_annulus_radius (hc : 0 < c) (hc3 : c < 1/3)
    (h : Bounds c α β t H) :
    ∃ η : ℝ, c < η ∧ η < 1-2*c ∧
      (∀ i ∈ H, (1-α i)/α i < η) ∧
      (∀ i ∉ H, α i/(1-α i) < η) ∧
      (∀ i, β i/(1+β i) < η) := by
  classical
  let s : Finset ℝ := {c} ∪ H.image (fun i => (1-α i)/α i) ∪
    Hᶜ.image (fun i => α i/(1-α i)) ∪ Finset.univ.image (fun i => β i/(1+β i))
  have hs : s.Nonempty := by simp [s]
  have hlt : ∀ x ∈ s, x < 1-2*c := by
    intro x hx
    simp only [s,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_compl,Finset.mem_univ,true_and] at hx
    rcases hx with ((rfl|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)|⟨i,rfl⟩
    · linarith
    · exact (high_root_bounds hc hc3 h i hi).2
    · exact low_inverse_radius_bound hc hc3 h i hi
    · exact geometric_inverse_radius_bound hc hc3 h i
  obtain ⟨η,hη,hηd⟩ := exists_between (hlt (s.max' hs) (Finset.max'_mem s hs))
  have hx (x : ℝ) (hx : x ∈ s) : x < η := (Finset.le_max' s x hx).trans_lt hη
  refine ⟨η,hx c (by simp [s]),hηd,?_,?_,?_⟩
  · intro i hi
    apply hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩))))))
  · intro i hi
    apply hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i,by simpa using hi,rfl⟩))))
  · intro i; exact hx _ (by simp [s])

end InhomogeneousModels.BridgeScalar
