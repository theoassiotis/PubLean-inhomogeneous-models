module

public import DetStructures.EynardMehta.TestPoints

@[expose] public section

open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.FiniteInclusionCoefficients

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def principalMinor (K : Matrix ι ι R) (s : Finset ι) : R :=
  (K.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det

/-- Principal-minor expansion over the coefficient ring of the row kernels.
The argument extends the real DetStructures expansion to complex weights. -/
theorem det_generating_expansion (K : Matrix ι ι R) (f : ι → R) :
    (1 + Matrix.diagonal f * K).det =
      ∑ s : Finset ι, (∏ i ∈ s, f i) * principalMinor K s := by
  let D := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
  have h : (1 + Matrix.diagonal f * K) =
      (fun i => f i • K i) + (fun i => (1 : Matrix ι ι R) i) := by
    ext i j
    simp [add_comm]
  rw [h]
  change D ((fun i => f i • K i) + (fun i => (1 : Matrix ι ι R) i)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.piecewise (fun i => f i • K i) (fun i => (1 : Matrix ι ι R) i) =
      (fun i => (if i ∈ s then f i else 1) • s.piecewise K (1 : Matrix ι ι R) i) := by
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [hs, D.map_smul_univ]
  have hp : (∏ i : ι, if i ∈ s then f i else 1) = ∏ i ∈ s, f i := by
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hp]
  congr 1
  exact Matrix.det_piecewise_one_eq_submatrix_det K s

private theorem sum_indicator_products (c : Finset ι → R) (s : Finset ι) :
    (∑ t : Finset ι, c t * ∏ i ∈ t, (if i ∈ s then (1 : R) else 0)) =
      ∑ t ∈ s.powerset, c t := by
  have h (t : Finset ι) :
      (∏ i ∈ t, (if i ∈ s then (1 : R) else 0)) = if t ⊆ s then 1 else 0 := by
    by_cases hs : t ⊆ s
    · rw [ite_eq_left hs]
      exact Finset.prod_eq_one (fun i hi => ite_eq_left (hs hi))
    · rw [ite_eq_right hs]
      obtain ⟨i, hi, his⟩ := Finset.not_subset.mp hs
      exact Finset.prod_eq_zero hi (ite_eq_right his)
  simp_rw [h, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp

private theorem coefficients_unique (c d : Finset ι → R)
    (h : ∀ f : ι → R, (∑ s : Finset ι, c s * ∏ i ∈ s, f i) =
      ∑ s : Finset ι, d s * ∏ i ∈ s, f i) :
    c = d := by
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he := h (fun i => if i ∈ s then 1 else 0)
    rw [sum_indicator_products, sum_indicator_products] at he
    have hr : (∑ t ∈ s.powerset.erase s, c t) = ∑ t ∈ s.powerset.erase s, d t := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht'.2, ht'.1⟩)
    have hb := Finset.mem_powerset.mpr (Finset.Subset.refl s)
    have hc := Finset.sum_erase_add s.powerset c hb
    have hd := Finset.sum_erase_add s.powerset d hb
    rw [← hc, ← hd, hr] at he
    exact add_left_cancel he

/-- Finite inclusion coefficients from the checked multiplicative generating
determinant. This algebra does not require weights to be positive or real. -/
theorem inclusionMass_eq_principalMinor {Ω : Type*} [Fintype Ω]
    (w : Ω → R) (sites : Ω → Finset ι) (K : Matrix ι ι R)
    (hgen : ∀ f : ι → R, (∑ q, w q * ∏ i ∈ sites q, (1 + f i)) =
      (1 + Matrix.diagonal f * K).det) (s : Finset ι) :
    (∑ q, if s ⊆ sites q then w q else 0) = principalMinor K s := by
  let c : Finset ι → R := fun b => ∑ q, if b ⊆ sites q then w q else 0
  have hex (f : ι → R) :
      (∑ q, w q * ∏ i ∈ sites q, (1 + f i)) = ∑ b : Finset ι, c b * ∏ i ∈ b, f i := by
    have hp (q : Ω) : (∏ i ∈ sites q, (1 + f i)) =
        ∑ b : Finset ι, if b ⊆ sites q then ∏ i ∈ b, f i else 0 := by
      rw [Finset.prod_one_add, ← Finset.sum_filter]
      congr 1
      ext b
      simp
    simp_rw [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [c, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : b ⊆ sites q <;> simp [h]
  have h := coefficients_unique c (principalMinor K) (fun f => by
    rw [← hex, hgen, det_generating_expansion]
    apply Finset.sum_congr rfl
    intro b _
    exact mul_comm _ _)
  exact congrFun h s

omit [Fintype ι] in
theorem principalMinor_testPoints (K : Matrix ι ι R)
    {k : ℕ} (z : Fin k → ι) (hinj : Function.Injective z) :
    principalMinor K (Finset.univ.image z) = Matrix.det (fun i j => K (z i) (z j)) := by
  let s := Finset.univ.image z
  let e : Fin k ≃ s := Equiv.ofBijective
    (fun i => (⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : s)) (by
      constructor
      · intro i j h
        exact hinj (congrArg Subtype.val h)
      · intro x
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
        exact ⟨i, Subtype.ext hi⟩)
  have h := Matrix.det_submatrix_equiv_self e (K.submatrix (Subtype.val : s → ι) Subtype.val)
  exact h.symm

end InhomogeneousModels.FiniteInclusionCoefficients
