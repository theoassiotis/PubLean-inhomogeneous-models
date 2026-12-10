module

public import InhomogeneousModels.BesselTheoremDistribution
public import InhomogeneousModels.BesselPointProcessUnique
public import InhomogeneousModels.BesselKernelLimitContours

/-! Theorem 2.20 of arXiv:2310.18055v2. The largest particles of the packed
pure-birth array, observed at time ζ/N and centered by the row size N,
converge jointly to the largest points of the discrete Bessel process.
The distribution of the process depends on the rate field only through
σ = ζ ā. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Set MeasureTheory

namespace InhomogeneousModels
namespace BesselPointProcess

/-- The site with zero-based decreasing rank i. -/
def orderedPoint (η : Config) (i : ℕ) : ℤ := rankedConfig i η (Fin.last i)

private theorem topVector_prefix {η : Config} {m n : ℕ} {xs : TopVector n}
    (h : IsTopVector η xs) (hmn : m ≤ n) :
    IsTopVector η (fun i : Fin (m + 1) => xs ⟨i.val, by omega⟩) := by
  refine ⟨fun i j hij => h.1 hij, fun i => h.2.1 _, ?_⟩
  intro y hy hocc
  let k : Fin (n + 1) := ⟨m, by omega⟩
  change xs k ≤ y at hy
  obtain ⟨j, hj⟩ := h.2.2 y ((h.1.antitone (Fin.le_last k)).trans hy) hocc
  have hle : j.val ≤ m := by
    by_contra hn
    have hkj : k < j := Nat.lt_of_not_ge hn
    exact (not_lt_of_ge hy) (hj ▸ h.1 hkj)
  exact ⟨⟨j.val, by omega⟩, hj⟩

theorem orderedPoint_eq_of_spec {η : Config} {m : ℕ} {xs : TopVector m}
    (h : IsTopVector η xs) (i : Fin (m + 1)) : orderedPoint η i.val = xs i := by
  have hle : i.val ≤ m := by omega
  have he := rankedConfig_eq_of_spec (topVector_prefix h hle)
  exact congrFun he (Fin.last i.val)

/-- Almost surely the ordered points exhaust the limiting configuration in
strictly decreasing order. -/
theorem ae_orderedPoint_spec (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ)
    {μ : ProbabilityMeasure Config} (hweak : Tendsto (prelimitProbability a ζ hζ) atTop (𝓝 μ)) :
    ∀ᵐ η ∂(μ : Measure Config), StrictAnti (orderedPoint η) ∧
      Set.range (orderedPoint η) = {x : ℤ | η x = true} := by
  have hall : ∀ᵐ η ∂(μ : Measure Config), ∀ m, IsTopVector η (rankedConfig m η) :=
    ae_all_iff.mpr (fun m => ae_limit_topVector a ζ hζ m hweak)
  filter_upwards [hall] with η hη
  have hanti : StrictAnti (orderedPoint η) := by
    intro i j hij
    let i' : Fin (j + 1) := ⟨i, by omega⟩
    have hlt : i' < Fin.last j := hij
    have hi := orderedPoint_eq_of_spec (hη j) i'
    have hj := orderedPoint_eq_of_spec (hη j) (Fin.last j)
    change orderedPoint η i = rankedConfig j η i' at hi
    change orderedPoint η j = rankedConfig j η (Fin.last j) at hj
    rw [hi, hj]
    exact (hη j).1 hlt
  refine ⟨hanti, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (hη i).2.1 (Fin.last i)
  · intro hx
    have hb (i : ℕ) : orderedPoint η i ≤ orderedPoint η 0 - (i : ℤ) := by
      induction i with
      | zero => simp
      | succ i hi =>
        have hlt : orderedPoint η (i + 1) < orderedPoint η i := hanti (Nat.lt_succ_self i)
        omega
    let i := (orderedPoint η 0 - x).toNat
    have hxi : orderedPoint η i ≤ x := by
      have hi := Int.self_le_toNat (orderedPoint η 0 - x)
      have hbi := hb i
      change orderedPoint η 0 - x ≤ (i : ℤ) at hi
      omega
    obtain ⟨j, hj⟩ := (hη i).2.2 x hxi hx
    exact ⟨j.val, (orderedPoint_eq_of_spec (hη i) j).trans hj⟩

/-- All positive finite prefixes of the decreasing sequence are distributional
limits of the corresponding prefixes of the actual array top row. -/
theorem actualTop_tendsto_orderedPoint (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (m : ℕ)
    {μ : ProbabilityMeasure Config} (hweak : Tendsto (prelimitProbability a ζ hζ) atTop (𝓝 μ)) :
    TendstoInDistribution (fun n => actualTop ζ hζ m n) atTop
      (fun η (i : Fin (m + 1)) => orderedPoint η i.val)
      (fun _ : ℕ => packedContinuousPathMeasure a) (μ : Measure Config) := by
  refine (actualTop_tendstoInDistribution a ζ hζ m hweak).congr (fun _ => EventuallyEq.rfl) ?_
  filter_upwards [ae_limit_topVector a ζ hζ m hweak] with η hη
  funext i
  exact (orderedPoint_eq_of_spec hη i).symm

end BesselPointProcess

open BesselPointProcess BesselRateLimit BesselKernelLimit

/-- The kernel of the discrete Bessel process, using the circles of radii
1 and 2, as permitted by Remark 2.21. -/
def discreteBesselKernel (σ : ℝ) (x y : ℤ) : ℂ := limitingIntegral σ 1 x y

/-- The kernel has the source contour formula on any positively oriented
concentric circles with the z-circle inside the v-circle. -/
theorem discreteBesselKernel_nestedCircle (σ : ℝ) (x y : ℤ) {inner outer : ℝ}
    (hi : 0 < inner) (hio : inner < outer) :
    discreteBesselKernel σ x y = doubleContourIntegral
      (circleContour 0 inner hi) (circleContour 0 outer (hi.trans hio)) (fun zv =>
        zv.1 ^ x / zv.2 ^ (y + 1) *
          Complex.exp (zv.1⁻¹ - zv.2⁻¹ + (zv.2 - zv.1) * (σ : ℂ)) / (zv.2 - zv.1)) := by
  unfold discreteBesselKernel
  rw [limitingIntegral_nestedCircle σ 1 x y hi hio]
  congr 1
  funext zv
  rw [limitingDensity, mul_one]

/-- The source inclusion formula for a list of distinct sites. -/
theorem discreteBesselLaw_inclusion_indexed (σ : ℝ) (hσ : 0 < σ) {n : ℕ}
    (sites : Fin n → ℤ) (hinj : Function.Injective sites) :
    ((((besselLaw σ hσ.le : Measure Config) {η | ∀ i, η (sites i) = true}).toReal : ℂ)) =
      Matrix.det (fun i j : Fin n => discreteBesselKernel σ (sites i) (sites j)) := by
  let S := Finset.univ.image sites
  let f (i : Fin n) : S := ⟨sites i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, Subtype.ext hi⟩
  let e : Fin n ≃ S := Equiv.ofBijective f ⟨fun i j h => hinj (congrArg Subtype.val h), hsurj⟩
  have he : {η : Config | ∀ i, η (sites i) = true} = inclusion S := by
    ext η
    constructor
    · intro h x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact h i
    · intro h i
      exact h (sites i) (f i).property
  rw [he]
  calc
    _ = Matrix.det (fun i j : S => discreteBesselKernel σ i.val j.val) :=
      besselLaw_inclusion σ hσ S
    _ = _ := (Matrix.det_submatrix_equiv_self e _).symm

/-- The finite inclusion determinant determines the discrete Bessel law. -/
theorem discreteBesselLaw_unique (σ : ℝ) (hσ : 0 < σ) (ν : ProbabilityMeasure Config)
    (hν : ∀ S : Finset ℤ, (((ν : Measure Config) (inclusion S)).toReal : ℂ) =
      Matrix.det (fun i j : S => discreteBesselKernel σ i.val j.val)) :
    ν = besselLaw σ hσ.le := by
  apply Subtype.ext
  change (ν : Measure Config) = (besselLaw σ hσ.le : Measure Config)
  apply @measure_eq_of_inclusion _ _ ν.2 (besselLaw σ hσ.le).2
  intro S
  exact Complex.ofReal_injective ((hν S).trans (besselLaw_inclusion σ hσ S).symm)

/-- Theorem 2.20, including the determinant formula on finite subsets, the
weak limit of the centered point processes, and joint convergence of each
finite prefix of the ordered top row. The n index denotes a row of size n+1. -/
def Theorem220 : Prop :=
  ∀ (a : Rates) (ζ ā : ℝ) (hζ : 0 < ζ) (hmean : Tendsto (rateMean a) atTop (𝓝 ā)),
    let μ := besselLaw (ζ * ā) (mul_pos hζ (rateMean_limit_pos a hmean)).le
    (∀ S : Finset ℤ, (((μ : Measure Config) (inclusion S)).toReal : ℂ) =
      Matrix.det (fun i j : S => discreteBesselKernel (ζ * ā) i.val j.val)) ∧
    Tendsto (prelimitProbability a ζ hζ.le) atTop (𝓝 μ) ∧
    (∀ᵐ η ∂(μ : Measure Config), StrictAnti (orderedPoint η) ∧
      Set.range (orderedPoint η) = {x : ℤ | η x = true}) ∧
    ∀ m : ℕ, TendstoInDistribution (fun n => actualTop ζ hζ.le m n) atTop
      (fun η (i : Fin (m + 1)) => orderedPoint η i.val)
      (fun _ : ℕ => packedContinuousPathMeasure a) (μ : Measure Config)

theorem theorem220 : Theorem220 := by
  intro a ζ ā hζ hmean
  dsimp only
  have hC := largeCircle_correlationContours a (2 * (a.upper + 1) + 1) (by linarith)
  have hweak := prelimitProbability_tendsto hC ζ hζ ā hmean
  rw [limitProbability_eq_besselLaw a ζ hζ ā hmean] at hweak
  exact ⟨fun S => besselLaw_inclusion (ζ * ā) (mul_pos hζ (rateMean_limit_pos a hmean)) S,
    hweak, ae_orderedPoint_spec a ζ hζ.le hweak,
    fun m => actualTop_tendsto_orderedPoint a ζ hζ.le m hweak⟩

end InhomogeneousModels
