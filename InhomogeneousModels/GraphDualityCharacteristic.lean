module

public import InhomogeneousModels.GraphDualityTransform
public import InhomogeneousModels.GraphDualityTorusBasis
public import InhomogeneousModels.GraphDualityCoherence

/-! The projective characteristic functions of (121). The unit pad in the
generating variable corresponds to the zero pad in (118). -/
@[expose] public section
open Set Filter
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDuality

open KM.FactorizationExtremality KM.PrefixProbability KM.TorusCharacteristic
open DetStructures.Multilevel.InitialPrefix (countingPMF countingPMF_toReal)

def torusFamily (a : Rates) (μ : RowFamily) : Family :=
  fun n z => generatingTransform a (μ n) (fun i => 1 - torusCoordinates z i)

theorem mixture_eq_torusFamily (a : Rates) (ha : 1 ≤ a.lower) (μ : RowFamily)
    (hμ : ∀ n, DetStructures.CountingProbability (μ n)) (n : ℕ) :
    mixture (torusBasis a ha) n (countingPMF (μ n) (hμ n)) = torusFamily a μ n := by
  funext z
  simp only [mixture, countingPMF_toReal, torusBasis_value, torusFamily,
    generatingTransform, Complex.real_smul]

theorem norm_torusBasis_value_le (a : Rates) (ha : 1 ≤ a.lower) (n : ℕ)
    (x : W (n + 1)) (z : Prefix Circle n) :
    ‖(torusBasis a ha).value n x z‖ ≤ 1 := by
  rw [(torusBasis a ha).expansion]
  exact norm_transform_le_one _ _

set_option maxHeartbeats 800000 in
/-- Equation (118) and literal coherence give the corrected unit
specialization of (121) for every coherent family. -/
theorem torusFamily_mem (a : Rates) (ha : 1 ≤ a.lower) {μ : RowFamily} (hμ : Coherent a μ) :
    torusFamily a μ ∈ coherentFamily (torusBasis a ha) := by
  refine ⟨fun n => ⟨countingPMF (μ n) (hμ.1 n), (mixture_eq_torusFamily a ha μ hμ.1 n).symm⟩,
    fun n z => ?_⟩
  let B := torusBasis a ha
  let F (y : W (n+2)) (x : W (n+1)) : ℂ :=
    ((μ (n+1) y * rowLink a y x : ℝ) : ℂ) * B.value n x z
  have hbound (y : W (n+2)) (x : W (n+1)) :
      ‖F y x‖ ≤ μ (n+1) y * rowLink a y x := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg ((hμ.1 (n+1)).1 y) (rowLink_nonneg a y x))]
    exact mul_le_of_le_one_right (mul_nonneg ((hμ.1 (n+1)).1 y) (rowLink_nonneg a y x))
      (norm_torusBasis_value_le a ha n x z)
  have hrow (y : W (n+2)) : Summable (fun x => ‖F y x‖) :=
    ((rowLink_hasSum_one a y).summable.mul_left (μ (n+1) y)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (hbound y)
  have habs : Summable (fun p : W (n+2) × W (n+1) => ‖F p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow,
      (hμ.1 (n+1)).2.1.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) (fun y => by
        have hh := (hrow y).tsum_le_tsum (hbound y)
          ((rowLink_hasSum_one a y).summable.mul_left (μ (n+1) y))
        simpa only [tsum_mul_left, (rowLink_hasSum_one a y).tsum_eq, mul_one] using hh)⟩
  have hF := habs.of_norm
  change (∑' y : W (n+2), (μ (n+1) y : ℂ) * B.value (n+1) y (pad (nextIndex n) z)) =
    ∑' x : W (n+1), (μ n x : ℂ) * B.value n x z
  calc
    _ = ∑' y : W (n+2), ∑' x : W (n+1), F y x := by
      apply tsum_congr
      intro y
      rw [show B.value (n+1) y (pad (nextIndex n) z) = _ from torusBasis_value_pad a ha y z,
        ← tsum_mul_left]
      apply tsum_congr
      intro x
      simp only [F,B,Complex.ofReal_mul,mul_assoc]
    _ = ∑' x : W (n+1), ∑' y : W (n+2), F y x :=
      (Summable.tsum_comm (f := F) hF).symm
    _ = _ := by
      apply tsum_congr
      intro x
      simp only [F, tsum_mul_right, ← Complex.ofReal_tsum, hμ.2 n x]

theorem torusFamily_affine (a : Rates) (ha : 1 ≤ a.lower) (μ ν ρ : RowFamily)
    (hμ : ∀ n, DetStructures.CountingProbability (μ n))
    (hν : ∀ n, DetStructures.CountingProbability (ν n)) (c d : ℝ)
    (h : c • μ + d • ν = ρ) :
    c • torusFamily a μ + d • torusFamily a ν = torusFamily a ρ := by
  funext n z
  let B := torusBasis a ha
  have hs (η : RowFamily) (hη : ∀ n, DetStructures.CountingProbability (η n)) :
      Summable (fun x : W (n+1) => (η n x : ℂ) * B.value n x z) := by
    apply Summable.of_norm
    apply (hη n).2.1.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hη n).1 x)]
    exact mul_le_of_le_one_right ((hη n).1 x) (norm_torusBasis_value_le a ha n x z)
  change (c : ℂ) * (∑' x : W (n+1), (μ n x : ℂ) * B.value n x z) +
    (d : ℂ) * (∑' x : W (n+1), (ν n x : ℂ) * B.value n x z) =
    ∑' x : W (n+1), (ρ n x : ℂ) * B.value n x z
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((hs μ hμ).mul_left (c : ℂ)).tsum_add
    ((hs ν hν).mul_left (d : ℂ))]
  apply tsum_congr
  intro x
  have hx : c * μ n x + d * ν n x = ρ n x := congrFun (congrFun h n) x
  rw [← hx]
  push_cast
  ring

end InhomogeneousModels.GraphDuality
