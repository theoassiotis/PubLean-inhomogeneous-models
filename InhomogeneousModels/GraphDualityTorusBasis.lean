module

public import InhomogeneousModels.GraphDualityBasisMass
public import KM.FactorizationExtremality

/-! The normalized Section 10 basis as the positive torus basis of the
checked exchangeable-product extremality theorem. The prefix indices are
identified with the exact chamber coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace InhomogeneousModels
namespace GraphDuality

open KM.PrefixProbability KM.TorusCharacteristic KM.FactorizationExtremality

/-- The `n+1` chamber slots in the ordered prefix of length `n+1`. -/
def prefixIndex (n : ℕ) : Fin (n + 1) ≃ Finset.Iic n where
  toFun i := ⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
  invFun i := ⟨i.val, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp i.property)⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem prefixIndex_val (n : ℕ) (i : Fin (n + 1)) : (prefixIndex n i).val = i.val := rfl

@[simp] theorem prefixIndex_symm_val (n : ℕ) (i : Finset.Iic n) :
    ((prefixIndex n).symm i).val = i.val := rfl

theorem prefixIndex_castSucc (n : ℕ) (i : Fin (n + 1)) :
    prefixIndex (n + 1) i.castSucc = nextIndex n (prefixIndex n i) := Subtype.ext rfl

/-- Torus arguments in chamber coordinate order. -/
def torusCoordinates {n : ℕ} (z : Prefix Circle n) : Fin (n + 1) → ℂ :=
  fun i => (z (prefixIndex n i) : ℂ)

/-- The unit in the newly added torus coordinate corresponds to appending
one to the `z` coordinates. -/
theorem torusCoordinates_pad {n : ℕ} (z : Prefix Circle n) :
    torusCoordinates (pad (nextIndex n) z) = Fin.snoc (torusCoordinates z) 1 := by
  funext i
  unfold torusCoordinates
  induction i using Fin.lastCases with
  | last =>
    have hn : prefixIndex (n + 1) (Fin.last (n + 1)) ∉ Set.range (nextIndex n) := by
      rintro ⟨j, hj⟩
      have he := congrArg Subtype.val hj
      have hl := Finset.mem_Iic.mp j.property
      change j.val = n + 1 at he
      omega
    rw [pad_apply_of_not_mem _ _ hn, Fin.snoc_last]
    rfl
  | cast i => rw [prefixIndex_castSucc, pad_apply, Fin.snoc_castSucc]

/-- The unit in the newly added torus coordinate is zero in the `w=1-z`
coordinates of the basis. -/
theorem one_sub_torusCoordinates_pad {n : ℕ} (z : Prefix Circle n) :
    (fun i => 1 - torusCoordinates (pad (nextIndex n) z) i) =
      Fin.snoc (fun i => 1 - torusCoordinates z i) 0 := by
  rw [torusCoordinates_pad]
  funext i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.snoc_last, sub_self]
  | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Integer exponents on the prefix, obtained by casting the actual
nonnegative exponents of the Section 10 polynomial. -/
def integerPrefix (n : ℕ) (q : Fin (n + 1) → ℕ) : Prefix ℤ n :=
  fun i => q ((prefixIndex n).symm i)

theorem monomial_integerPrefix {n : ℕ} (z : Prefix Circle n) (q : Fin (n + 1) → ℕ) :
    monomial z (integerPrefix n q) = ∏ i, torusCoordinates z i ^ q i := by
  unfold monomial
  rw [← Equiv.prod_comp (prefixIndex n) (fun i => (z i : ℂ) ^ integerPrefix n q i)]
  simp only [integerPrefix, Equiv.symm_apply_apply, zpow_natCast, torusCoordinates]

theorem basis_torus_expansion (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W (n + 1))
    (z : Prefix Circle n) : basis a x (fun i => 1 - torusCoordinates z i) =
      transform ((basisPMF a ha x).map (integerPrefix n)).toMeasure z := by
  have hm : Measurable (integerPrefix n) := measurable_of_countable _
  have hi : Integrable (monomial z ∘ integerPrefix n) (basisPMF a ha x).toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun q => (norm_monomial z (integerPrefix n q)).le)
  have hmap : Measure.map (integerPrefix n) (basisPMF a ha x).toMeasure =
      ((basisPMF a ha x).map (integerPrefix n)).toMeasure :=
    PMF.toMeasure_map (f := integerPrefix n) (basisPMF a ha x) hm
  rw [transform, ← hmap,
    integral_map hm.aemeasurable (measurable_of_countable (monomial z)).aestronglyMeasurable]
  change _ = ∫ q, (monomial z ∘ integerPrefix n) q ∂(basisPMF a ha x).toMeasure
  rw [PMF.integral_eq_tsum _ _ hi]
  rw [← (basis_one_sub_hasSum a x (torusCoordinates z)).tsum_eq]
  apply tsum_congr
  intro q
  simp only [Function.comp_apply, monomial_integerPrefix, basisPMF_apply,
    ENNReal.toReal_ofReal (basisMass_nonneg a ha x q), Complex.real_smul]

/-- The actual Section 10 basis satisfies the coefficient and symmetry
inputs of Proposition 11.2 of arXiv:1709.10444v2. -/
def torusBasis (a : Rates) (ha : 1 ≤ a.lower) : PositiveTorusBasis (fun n => W (n + 1)) where
  value n x z := basis a x (fun i => 1 - torusCoordinates z i)
  coefficients n x := (basisPMF a ha x).map (integerPrefix n)
  expansion := fun _ x => funext (basis_torus_expansion a ha x)
  symmetric n x σ z := by
    let ρ : Equiv.Perm (Fin (n + 1)) := ((prefixIndex n).trans σ).trans (prefixIndex n).symm
    have he : (fun i => 1 - torusCoordinates (fun j => z (σ j)) i) =
        (fun i => 1 - torusCoordinates z i) ∘ ρ := by
      funext i
      simp [torusCoordinates, ρ]
    rw [he, basis_permute]

@[simp] theorem torusBasis_value (a : Rates) (ha : 1 ≤ a.lower) (n : ℕ) (x : W (n + 1))
    (z : Prefix Circle n) : (torusBasis a ha).value n x z =
      basis a x (fun i => 1 - torusCoordinates z i) := rfl

theorem torusBasis_value_pad (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (y : W (n + 2))
    (z : Prefix Circle n) : (torusBasis a ha).value (n + 1) y (pad (nextIndex n) z) =
      ∑' x, (rowLink a y x : ℂ) * (torusBasis a ha).value n x z := by
  simp only [torusBasis_value, one_sub_torusCoordinates_pad, basis_append_zero_tsum]

end GraphDuality
end InhomogeneousModels
