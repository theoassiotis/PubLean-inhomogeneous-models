module

public import InhomogeneousModels.VirtualArrayCorrelationsSigned
public import InhomogeneousModels.DiscreteGibbs
public import InhomogeneousModels.RowHarmonic

@[expose] public section
open scoped BigOperators Topology
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels.VirtualArrayCorrelations

def topDet {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (x : W (N+1)) : ℝ :=
  (Matrix.of (fun i j : Fin (N+1) => Ψ i (x.val j))).det

def absoluteTopWeight (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (x : W (N+1)) : ℝ :=
  |topDet Ψ x| * rowH a (N+1) x

theorem gibbsWeight_re_nonneg (a : Rates) {N : ℕ} (z : Array (N+1)) :
    0 ≤ (gibbsWeight a z).re := by
  have hf := mul_nonneg (arrayGibbsFibre_nonneg a (topRow z) z) (rowH_pos a (topRow z)).le
  rwa [arrayGibbsFibre_of_topRow,div_mul_cancel₀ _ (rowH_ne_zero a (topRow z))] at hf

/-- Disintegrating absolute signed weights over the actual positive Gibbs
fibres reduces summability to a top-row determinant bound. -/
theorem abs_weight_eq_top_fibre (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (z : Array (N+1)) :
    |weight a Ψ z| = absoluteTopWeight a Ψ (topRow z) * arrayGibbsFibre a (topRow z) z := by
  rw [weight,abs_mul,abs_of_nonneg (gibbsWeight_re_nonneg a z),absoluteTopWeight,
    arrayGibbsFibre_of_topRow,topDet]
  field_simp [rowH_ne_zero a (topRow z)]

/-- A summable absolute top determinant times h gives absolute summability
on all literal legal arrays. Fibre normalization is checked, not assumed. -/
theorem weight_abs_summable_of_top (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (absoluteTopWeight a Ψ)) : Summable (fun z => |weight a Ψ z|) := by
  let F : W (N+1) × Array (N+1) → ℝ := fun p =>
    absoluteTopWeight a Ψ p.1 * arrayGibbsFibre a p.1 p.2
  have hf (x : W (N+1)) : HasSum (fun z => F (x,z)) (absoluteTopWeight a Ψ x) := by
    simpa only [F,mul_one] using (arrayGibbsFibre_hasSum a x).mul_left (absoluteTopWeight a Ψ x)
  have hnonneg : 0 ≤ F := by
    intro p
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (rowH_pos a p.1).le) (arrayGibbsFibre_nonneg a _ _)
  have hprod : Summable F := (summable_prod_of_nonneg hnonneg).mpr
    ⟨fun x => (hf x).summable,by simpa only [(hf _).tsum_eq] using hs⟩
  have hswap : Summable (fun p : Array (N+1) × W (N+1) => F (p.2,p.1)) :=
    (Equiv.summable_iff (f := F) (Equiv.prodComm (Array (N+1)) (W (N+1)))).mpr hprod
  have houter := hswap.prod
  have hinner (z : Array (N+1)) : (∑' x : W (N+1), F (x,z)) = |weight a Ψ z| := by
    rw [tsum_eq_single (topRow z)]
    · exact (abs_weight_eq_top_fibre a Ψ z).symm
    · intro x hx
      simp only [F,arrayGibbsFibre_support a x z (Ne.symm hx),mul_zero]
  simpa only [hinner] using houter

/-- Scalar-input SignedArrayLaw with the analytic absolute-summability
obligation reduced to the single top-row determinant family. -/
theorem signedArrayLaw_of_top_scalar_inputs (a : Rates) {N : ℕ}
    (Ψ : Fin (N+1) → ℕ → ℝ) (hs : Summable (absoluteTopWeight a Ψ))
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hdet : G.det ≠ 0)
    (F : FiniteArraySite (N+1) → Fin (N+1) → ℝ)
    (hG : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (G i j))
    (hF : ∀ p i, HasSum (fun x => DetStructures.CV.spatialConvolution a.toDetEnvironment
      (N-p.1.val) p.2 x * Ψ i x) (F p i)) :
    SignedArrayLaw (normalizedWeight a Ψ) :=
  signedArrayLaw_of_scalar_inputs a Ψ (weight_abs_summable_of_top a Ψ hs) G hdet F hG hF

private theorem abs_det_le_leibniz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, |M (σ i) i| := by
  have h := ComplexCauchyBinet.norm_det_le_leibniz (M.map Complex.ofRealHom)
  have hd := (Complex.ofRealHom.map_det M).symm
  change (M.map Complex.ofRealHom).det = (M.det : ℂ) at hd
  rw [hd] at h
  simpa only [Complex.norm_real,Real.norm_eq_abs,Matrix.map_apply,Complex.ofRealHom_eq_coe] using h

/-- A concrete scalar moment condition suffices for absolute signed top-row
summability. The exponent is the source tower degree N(N+1)/2 as encoded by
rowDegree (N+1), with no extra decay or positivity premise. -/
theorem absoluteTopWeight_summable_of_moments (a : Rates) {N : ℕ}
    (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : ∀ i, Summable (fun x : ℕ => |Ψ i x| * (x+1 : ℝ) ^ rowDegree (N+1))) :
    Summable (absoluteTopWeight a Ψ) := by
  let d := rowDegree (N+1)
  let H (x : W (N+1)) := a.lower⁻¹ ^ d * ∑ σ : Equiv.Perm (Fin (N+1)),
    ∏ i : Fin (N+1), |Ψ (σ i) (x.val i)| * (x.val i+1 : ℝ)^d
  have hH : Summable H := by
    have hσ (σ : Equiv.Perm (Fin (N+1))) : Summable (fun x : W (N+1) =>
        ∏ i : Fin (N+1), |Ψ (σ i) (x.val i)| * (x.val i+1 : ℝ)^d) :=
      ComplexCauchyBinet.summable_ordered_products
        (fun i k => |Ψ (σ i) k| * (k+1 : ℝ)^d)
        (fun i k => mul_nonneg (abs_nonneg _) (by positivity)) (fun i => hs (σ i))
    exact (summable_sum (fun σ _ => hσ σ)).mul_left (a.lower⁻¹ ^ d)
  apply Summable.of_nonneg_of_le
    (fun x => mul_nonneg (abs_nonneg _) (rowH_pos a x).le) ?_ hH
  intro x
  have hdet := abs_det_le_leibniz (Matrix.of (fun i j : Fin (N+1) => Ψ i (x.val j)))
  calc
    absoluteTopWeight a Ψ x ≤
        (∑ σ : Equiv.Perm (Fin (N+1)), ∏ i, |Ψ (σ i) (x.val i)|) *
          (a.lower⁻¹ ^ d * ∏ i : Fin (N+1), (x.val i+1 : ℝ)^d) :=
      mul_le_mul hdet (rowH_le_prod a x) (rowH_pos a x).le
        (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
    _ = H x := by
      unfold H
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [mul_left_comm (∏ i : Fin (N+1), |Ψ (σ i) (x.val i)|) (a.lower⁻¹ ^ d),
        ← Finset.prod_mul_distrib]

/-- Scalar moments alone imply the absolute array-summability input to the
signed countable Eynard–Mehta theorem. -/
theorem weight_abs_summable_of_moments (a : Rates) {N : ℕ}
    (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : ∀ i, Summable (fun x : ℕ => |Ψ i x| * (x+1 : ℝ) ^ rowDegree (N+1))) :
    Summable (fun z => |weight a Ψ z|) :=
  weight_abs_summable_of_top a Ψ (absoluteTopWeight_summable_of_moments a Ψ hs)

end InhomogeneousModels.VirtualArrayCorrelations
