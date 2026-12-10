module

public import InhomogeneousModels.GraphDualityCharacteristic

/-! The extremality argument in §10 only applies contour recovery to
summands of a convex decomposition of the reference family. -/
@[expose] public section

open Set
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDuality

open KM.FactorizationExtremality
open DetStructures.Multilevel.InitialPrefix (countingPMF)

/-- Definition 2.35's set of coherent probability families. -/
def coherentSet (a : Rates) : Set RowFamily := {μ | Coherent a μ}

/-- An extremal characteristic family lifts to an extremal coherent
row law once recovery is available for its dominated summands. -/
theorem extreme_of_torus_extreme (a : Rates) (ha : 1 ≤ a.lower)
    (M : RowFamily) (hM : Coherent a M)
    (htorus : torusFamily a M ∈ (coherentFamily (torusBasis a ha)).extremePoints ℝ)
    (hrecover : ∀ (μ : RowFamily) (c : ℝ), 0 ≤ c →
      (∀ n y, ‖μ n y‖ ≤ c * ‖M n y‖) → torusFamily a μ = torusFamily a M → μ = M) :
    M ∈ (coherentSet a).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hM, ?_⟩
  intro μ hμ ν hν hseg
  change Coherent a μ at hμ
  change Coherent a ν at hν
  obtain ⟨c,d,hc,hd,hcd,hcomb⟩ := hseg
  have htorusSeg : torusFamily a M ∈ openSegment ℝ (torusFamily a μ) (torusFamily a ν) :=
    ⟨c,d,hc,hd,hcd,torusFamily_affine a ha μ ν M hμ.1 hν.1 c d hcomb⟩
  have heq : torusFamily a μ = torusFamily a M :=
    (mem_extremePoints_iff_left.mp htorus).2 _ (torusFamily_mem a ha hμ) _
      (torusFamily_mem a ha hν) htorusSeg
  refine hrecover μ c⁻¹ (inv_nonneg.mpr hc.le) ?_ heq
  intro n y
  have hy : c * μ n y + d * ν n y = M n y := congrFun (congrFun hcomb n) y
  rw [Real.norm_of_nonneg ((hμ.1 n).1 y), Real.norm_of_nonneg ((hM.1 n).1 y),
    inv_mul_eq_div, le_div_iff₀ hc, mul_comm (μ n y)]
  exact (le_add_of_nonneg_right (mul_nonneg hd.le ((hν.1 n).1 y))).trans_eq hy

/-- The de Finetti step of §10 uses the already checked factorizing
characteristic-family theorem. -/
theorem torus_extreme_of_factorization (a : Rates) (ha : 1 ≤ a.lower)
    (M : RowFamily) (hM : Coherent a M)
    (hfactor : ∀ n z, torusFamily a M n z =
      ∏ i, torusFamily a M 0 (fun _ => z i)) :
    torusFamily a M ∈ (coherentFamily (torusBasis a ha)).extremePoints ℝ := by
  apply proposition112 (torusBasis a ha) (torusFamily_mem a ha hM) (countingPMF (M 0) (hM.1 0))
  intro n z
  rw [mixture_eq_torusFamily a ha M hM.1 0]
  exact hfactor n z

end InhomogeneousModels.GraphDuality
