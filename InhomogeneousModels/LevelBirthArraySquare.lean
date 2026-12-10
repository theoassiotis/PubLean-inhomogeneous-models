module

public import InhomogeneousModels.EdgeAutonomyContinuous
public import DetStructures.Uniformization.BoundsIndependence
public import DetStructures.Uniformization.ProjectionConsistency

/-! Finite-depth level-dependent birth clocks for Definition2.23.
Every level supplies its own bounded spatial Rates object. Auxiliary clocks
are bounded by a finite depth sum, with no uniform bound over all levels. -/
@[expose] public section
open scoped BigOperators Matrix.Norms.Operator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels
namespace LevelBirthArray

/-- Finite bound on all square clock attempts (inactive cells included). -/
def bound (b : ℕ → Rates) (N : ℕ) : ℝ := ∑ q : Fin N × Fin N, (b q.1.val).upper

def clock (b : ℕ → Rates) (N : ℕ) : ℝ := max 1 (bound b N)

theorem clock_pos (b : ℕ → Rates) (N : ℕ) : 0 < clock b N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem bound_le_clock (b : ℕ → Rates) (N : ℕ) : bound b N ≤ clock b N := le_max_right _ _

/-- Only physical triangular coordinates have clocks. The level is zero-based. -/
def clockRate {N : ℕ} (b : ℕ → Rates) (x : DetStructures.State N) (q : Fin N × Fin N) : ℝ :=
  if q.2 ≤ q.1 then (b q.1.val).atSite (x q.1 q.2) else 0

theorem clockRate_nonneg {N : ℕ} (b : ℕ → Rates) (x : DetStructures.State N) (q : Fin N × Fin N) :
    0 ≤ clockRate b x q := by
  unfold clockRate
  split_ifs
  · exact ((b q.1.val).atSite_pos _).le
  · exact le_rfl

theorem clockRate_le_upper {N : ℕ} (b : ℕ → Rates) (x : DetStructures.State N) (q : Fin N × Fin N) :
    clockRate b x q ≤ (b q.1.val).upper := by
  unfold clockRate
  split_ifs
  · exact (b q.1.val).le_upper _
  · exact ((b q.1.val).atSite_pos 0).le.trans ((b q.1.val).le_upper 0)

def squareStep (b : ℕ → Rates) (N : ℕ) (c : ℝ) (x y : DetStructures.State N) : ℝ :=
  (1-(∑ q : Fin N × Fin N, clockRate b x q)/c) * DetStructures.delta x y +
    ∑ q : Fin N × Fin N, clockRate b x q/c * DetStructures.delta (DetStructures.jump x q.1 q.2) y

/-- An actual one-attempt probability row for every sufficiently large finite
auxiliary clock. Blocked attempts automatically become holding mass. -/
theorem squareStep_countingProbability (b : ℕ → Rates) (N : ℕ) (c : ℝ)
    (hc : 0<c) (hbound : bound b N ≤ c) (x : DetStructures.State N) :
    DetStructures.CountingProbability (squareStep b N c x) := by
  have hr (q : Fin N × Fin N) : 0 ≤ clockRate b x q/c := div_nonneg (clockRate_nonneg b x q) hc.le
  have hsum : (∑ q : Fin N × Fin N, clockRate b x q)/c ≤ 1 := by
    apply (div_le_one hc).mpr
    exact (Finset.sum_le_sum (fun q _ => clockRate_le_upper b x q)).trans hbound
  have hd (z : DetStructures.State N) : HasSum (DetStructures.delta z) 1 :=
    (DetStructures.delta_countingProbability z).2.1.hasSum_iff.mpr (DetStructures.delta_countingProbability z).2.2
  have hs := ((hd x).mul_left (1-(∑ q : Fin N × Fin N, clockRate b x q)/c)).add
    (hasSum_sum (s := Finset.univ) (fun q _ => (hd (DetStructures.jump x q.1 q.2)).mul_left (clockRate b x q/c)))
  have hs' : HasSum (squareStep b N c x) 1 := by
    convert hs using 1
    · rfl
    · simp only [mul_one]
      rw [← Finset.sum_div]
      ring
  refine ⟨?_,hs'.summable,hs'.tsum_eq⟩
  intro y
  unfold squareStep
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hsum) (DetStructures.delta_nonneg _ _))
    (Finset.sum_nonneg (fun q _ => mul_nonneg (hr q) (DetStructures.delta_nonneg _ _)))

theorem squareStep_zero_of_not_le (b : ℕ → Rates) (N : ℕ) (c : ℝ)
    (x y : DetStructures.State N) (hxy : ¬x≤y) : squareStep b N c x y = 0 := by
  have hne : x≠y := by rintro rfl; exact hxy le_rfl
  have hj (q : Fin N × Fin N) : DetStructures.jump x q.1 q.2 ≠ y := by
    intro he
    exact hxy (he ▸ DetStructures.le_jump x q.1 q.2)
  simp [squareStep,DetStructures.delta,hne,hj]

private def squareStepMatrix (b : ℕ → Rates) (N B : ℕ) (c : ℝ) :
    Matrix (DetStructures.FiniteBox N B) (DetStructures.FiniteBox N B) ℝ :=
  fun x y => squareStep b N c (DetStructures.unbox x) (DetStructures.unbox y)

private theorem squareStep_matrixPower_eq_finite (b : ℕ → Rates) (N B n : ℕ) (c : ℝ)
    (x y : DetStructures.FiniteBox N B) :
    DetStructures.matrixPower (squareStep b N c) n (DetStructures.unbox x) (DetStructures.unbox y) =
      (squareStepMatrix b N B c ^ n) x y := by
  induction n generalizing x with
  | zero => simp [DetStructures.matrixPower,DetStructures.delta,Matrix.one_apply,
      (DetStructures.unbox_injective N B).eq_iff]
  | succ n ih =>
    rw [DetStructures.matrixPower,pow_succ',Matrix.mul_apply]
    have hz (z : DetStructures.State N) (hz : z ∉ Set.range (@DetStructures.unbox N B)) :
        squareStep b N c (DetStructures.unbox x) z *
          DetStructures.matrixPower (squareStep b N c) n z (DetStructures.unbox y) = 0 := by
      rw [DetStructures.matrixPower_eq_zero_of_not_le (squareStep_zero_of_not_le b N c)
        n z (DetStructures.unbox y) (DetStructures.not_le_unbox_of_not_mem_range z y hz),mul_zero]
    have hs := ((DetStructures.unbox_injective N B).hasSum_iff hz).mp (hasSum_fintype
      (fun z : DetStructures.FiniteBox N B => squareStep b N c (DetStructures.unbox x)
        (DetStructures.unbox z) * DetStructures.matrixPower (squareStep b N c) n
          (DetStructures.unbox z) (DetStructures.unbox y)))
    change (∑' z : DetStructures.State N, squareStep b N c (DetStructures.unbox x) z *
      DetStructures.matrixPower (squareStep b N c) n z (DetStructures.unbox y)) =
      ∑ z : DetStructures.FiniteBox N B, squareStep b N c (DetStructures.unbox x)
        (DetStructures.unbox z) * (squareStepMatrix b N B c ^ n) z y
    rw [hs.tsum_eq]
    exact Finset.sum_congr rfl (fun z _ => by rw [ih])

/-- The generator only contains the actual level/site rates, not the clock. -/
theorem squareStep_generator (b : ℕ → Rates) (N : ℕ) (c : ℝ) (hc : c≠0)
    (x y : DetStructures.State N) :
    c * (squareStep b N c x y-DetStructures.delta x y) =
      ∑ q : Fin N × Fin N, clockRate b x q *
        (DetStructures.delta (DetStructures.jump x q.1 q.2) y-DetStructures.delta x y) := by
  unfold squareStep
  have hcancel : c * (∑ q : Fin N × Fin N, clockRate b x q/c *
      DetStructures.delta (DetStructures.jump x q.1 q.2) y) =
      ∑ q : Fin N × Fin N, clockRate b x q * DetStructures.delta (DetStructures.jump x q.1 q.2) y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by field_simp)
  have hhold : c * ((1-(∑ q : Fin N × Fin N, clockRate b x q)/c)*DetStructures.delta x y-
      DetStructures.delta x y) = -(∑ q : Fin N × Fin N, clockRate b x q)*DetStructures.delta x y := by
    field_simp
    ring
  rw [add_sub_right_comm,mul_add,hhold,hcancel]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

/-- Finite-box generator equality proves clock independence without a global
bound on the family of level rates. It is valid at every real time. -/
theorem squareStep_clock_independent (b : ℕ → Rates) (N : ℕ) (c d : ℝ)
    (hc : c≠0) (hd : d≠0) (t : ℝ) (x y : DetStructures.State N) :
    DetStructures.poissonEvolution c (squareStep b N c) t x y =
      DetStructures.poissonEvolution d (squareStep b N d) t x y := by
  obtain ⟨B,x',y',rfl,rfl⟩ := DetStructures.exists_common_finiteBox x y
  rw [DetStructures.poissonEvolution_eq_finitePoissonFlow c (squareStep b N c)
      (squareStepMatrix b N B c) DetStructures.unbox (fun n => squareStep_matrixPower_eq_finite b N B n c),
    DetStructures.poissonEvolution_eq_finitePoissonFlow d (squareStep b N d)
      (squareStepMatrix b N B d) DetStructures.unbox (fun n => squareStep_matrixPower_eq_finite b N B n d),
    DetStructures.finitePoissonFlow_eq_exp_generator,DetStructures.finitePoissonFlow_eq_exp_generator]
  have hgen : c • (squareStepMatrix b N B c-1) = d • (squareStepMatrix b N B d-1) := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,squareStepMatrix]
    have hdelta : DetStructures.delta (DetStructures.unbox i) (DetStructures.unbox j) =
        if i=j then 1 else 0 := by
      simp only [DetStructures.delta,(DetStructures.unbox_injective N B).eq_iff]
    rw [← hdelta,squareStep_generator b N c hc,squareStep_generator b N d hd]
  rw [hgen]

end LevelBirthArray
end InhomogeneousModels
