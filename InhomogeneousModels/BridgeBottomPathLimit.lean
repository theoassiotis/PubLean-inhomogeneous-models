module

public import InhomogeneousModels.BridgeRankObservation

/-! The probability step in the final paragraph of Theorem 13.7, in the
scalar case of Theorem 2.50. Inclusion convergence gives an actual point
process, and the fixed rank windows give its joint bottom path laws. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open FiniteConfiguration BlockToeplitzBridge

variable {m : ℕ}

/-- The distribution of the occupied sites of each finite history. -/
def occupationLaw (ν : (N : ℕ) → ProbabilityMeasure (History (1*N) m))
    (N : ℕ) : ProbabilityMeasure (Occupation m) := (ν N).map occupation

/-- The determinant of the restriction to a finite set of distinct sites. -/
def inclusionDet (K : Sites m → Sites m → ℂ) (S : Finset (Sites m)) : ℂ :=
  Matrix.det (fun i j : S => K i.val j.val)

theorem inclusionDet_tendsto {K : ℕ → Sites m → Sites m → ℂ}
    {Klim : Sites m → Sites m → ℂ} (hK : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (Klim x y)))
    (S : Finset (Sites m)) : Tendsto (fun n => inclusionDet (K n) S) atTop (𝓝 (inclusionDet Klim S)) := by
  have hmat : Tendsto (fun n => (fun i j : S => K n i.val j.val) : ℕ → Matrix S S ℂ) atTop
      (𝓝 (fun i j : S => Klim i.val j.val)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hK i.val j.val
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hmat

/-- Kernel-entry convergence supplies the limit inclusion probabilities, even
    when the finite determinant formula is available only eventually. -/
theorem occupationLaw_tendsto_of_kernel
    (μ : ℕ → ProbabilityMeasure (Occupation m)) (K : ℕ → Sites m → Sites m → ℂ)
    (Klim : Sites m → Sites m → ℂ)
    (hfinite : ∀ S : Finset (Sites m), ∀ᶠ n in (atTop : Filter ℕ),
      (((μ n : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet (K n) S)
    (hK : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (Klim x y))) :
    Tendsto μ atTop (𝓝 (limit μ)) ∧
      ∀ S : Finset (Sites m),
        (((limit μ : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet Klim S := by
  have hinc (S : Finset (Sites m)) :
      Tendsto (fun n => (((μ n : Measure (Occupation m)) (inclusion S)).toReal : ℂ)) atTop
        (𝓝 (inclusionDet Klim S)) :=
    (inclusionDet_tendsto hK S).congr' (by
      filter_upwards [hfinite S] with n hn
      exact hn.symm)
  have h := tendsto_of_inclusion μ (fun S => ⟨(inclusionDet Klim S).re,
    Complex.continuous_re.continuousAt.tendsto.comp (hinc S)⟩)
  refine ⟨h,fun S => ?_⟩
  exact tendsto_nhds_unique
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (clopen_real_tendsto h (inclusion_isClopen S))) (hinc S)

/-- The first `k` paths of a finite bridge. Terms with `N < k` use a
    packed default after the last actual particle. -/
def finiteBottomPaths {N : ℕ} (k : ℕ) (h : History N m) : Fin (m+1) → Fin k → ℕ :=
  fun r i => if hi : i.val < N then (h r).val ⟨i.val,hi⟩ else i.val

/-- Finite-dimensional bottom path convergence is convergence of whole joint
    tuples, by continuity of the fixed-window observations. -/
theorem finiteBottomPaths_tendsto {M : ℕ}
    (ν : (N : ℕ) → ProbabilityMeasure (History (1*N) m))
    {μ : ProbabilityMeasure (Occupation m)}
    (hν : Tendsto (occupationLaw ν) atTop (𝓝 μ))
    (hbound : ∀ N : ℕ, ∀ᵐ h ∂(ν N : Measure (History (1*N) m)),
      ∀ r : Fin (m+1), ∀ i : Fin (1*N), (h r).val i ≤ M+i.val)
    (k : ℕ) : Tendsto (fun N => (ν N).map (finiteBottomPaths k)) atTop
      (𝓝 (μ.map (bottomPaths M k))) := by
  have he : (fun N => (occupationLaw ν N).map (bottomPaths M k)) =ᶠ[atTop]
      (fun N => (ν N).map (finiteBottomPaths k)) := by
    filter_upwards [eventually_ge_atTop k] with N hNk
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (bottomPaths M k) ((ν N : Measure (History (1*N) m)).map occupation) = _
    rw [Measure.map_map (continuous_bottomPaths M k).measurable measurable_occupation]
    apply Measure.map_congr
    filter_upwards [hbound N] with h hh
    funext r i
    have hi : i.val < 1*N := by simp only [Nat.one_mul]; exact i.isLt.trans_le hNk
    simp only [Function.comp_apply, bottomPaths, finiteBottomPaths, dite_eq_left hi]
    exact readRank_occupation M h r ⟨i.val,hi⟩ (hh r ⟨i.val,hi⟩)
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
    (continuous_bottomPaths M k)).congr' he

/-- All fixed observation windows still contain their ranks in the limit. -/
theorem rankWindows_ae_of_tendsto {M : ℕ}
    (ν : (N : ℕ) → ProbabilityMeasure (History (1*N) m))
    {μ : ProbabilityMeasure (Occupation m)} (hν : Tendsto (occupationLaw ν) atTop (𝓝 μ))
    (hbound : ∀ N : ℕ, ∀ᵐ h ∂(ν N : Measure (History (1*N) m)),
      ∀ r : Fin (m+1), ∀ i : Fin (1*N), (h r).val i ≤ M+i.val) :
    ∀ᵐ η ∂(μ : Measure (Occupation m)),
      ∀ r : Fin (m+1), ∀ i : ℕ, i < (occupiedBelow η r (M+i+1)).card := by
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro i
  let E : Set (Occupation m) := {η | i < (occupiedBelow η r (M+i+1)).card}
  have hE : IsClopen E := rankWindow_isClopen M r i
  have hlarge : ∀ᶠ N in (atTop : Filter ℕ), ((occupationLaw ν N : Measure (Occupation m)) E) = 1 := by
    filter_upwards [eventually_ge_atTop (i+1)] with N hN
    rw [occupationLaw, ProbabilityMeasure.map_apply' _ measurable_occupation.aemeasurable
      hE.isClosed.measurableSet]
    apply (mem_ae_iff_prob_eq_one (measurable_occupation hE.isClosed.measurableSet)).mp
    filter_upwards [hbound N] with h hh
    have hi : i < 1*N := by simpa only [Nat.one_mul] using Nat.lt_of_succ_le hN
    exact rankWindow_occupation M h r ⟨i,hi⟩ (hh r ⟨i,hi⟩)
  have hlim := clopen_real_tendsto hν hE
  have hconst : Tendsto (fun N => ((occupationLaw ν N : Measure (Occupation m)) E).toReal)
      atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlarge] with N hn
    simp only [hn, ENNReal.toReal_one]
  have hmass : (μ : Measure (Occupation m)) E = 1 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
      (by simpa only [ENNReal.toReal_one] using tendsto_nhds_unique hlim hconst)
  exact (mem_ae_iff_prob_eq_one hE.isClosed.measurableSet).mpr hmass

/-- Kernel-entry convergence for finite bridge laws with the packed rank bound
    yields the actual limiting occupation law and the same joint bottom paths
    for every finite rank truncation. Time index `r` means source time `r+1`. -/
theorem bottom_path_limit_of_kernel {M : ℕ}
    (ν : (N : ℕ) → ProbabilityMeasure (History (1*N) m))
    (hbound : ∀ N : ℕ, ∀ᵐ h ∂(ν N : Measure (History (1*N) m)),
      ∀ r : Fin (m+1), ∀ i : Fin (1*N), (h r).val i ≤ M+i.val)
    (K : ℕ → Sites m → Sites m → ℂ) (Klim : Sites m → Sites m → ℂ)
    (hfinite : ∀ S : Finset (Sites m), ∀ᶠ n in (atTop : Filter ℕ),
      (((occupationLaw ν n : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet (K n) S)
    (hK : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (Klim x y))) :
    ∃ μ : ProbabilityMeasure (Occupation m),
      Tendsto (occupationLaw ν) atTop (𝓝 μ) ∧
      (∀ S : Finset (Sites m),
        (((μ : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet Klim S) ∧
      (∀ᵐ η ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1),
        StrictMono (fun i : ℕ => readRank M r i η) ∧
        (∀ i, readRank M r i η ∈ Set.Icc i (M+i)) ∧
        ∀ x, η (r,x) = true ↔ ∃ i, readRank M r i η = x) ∧
      ∀ k : ℕ, Tendsto (fun N => (ν N).map (finiteBottomPaths k)) atTop
        (𝓝 (μ.map (bottomPaths M k))) := by
  obtain ⟨hl,hinc⟩ := occupationLaw_tendsto_of_kernel (occupationLaw ν) K Klim hfinite hK
  refine ⟨limit (occupationLaw ν),hl,hinc,?_,finiteBottomPaths_tendsto ν hl hbound⟩
  filter_upwards [rankWindows_ae_of_tendsto ν hl hbound] with η hη
  intro r
  exact ⟨readRank_strictMono M r (hη r),
    fun i => readRank_mem_Icc M r i (hη r i), occupied_iff_exists_readRank M r (hη r)⟩

end InhomogeneousModels.BridgeScalar
