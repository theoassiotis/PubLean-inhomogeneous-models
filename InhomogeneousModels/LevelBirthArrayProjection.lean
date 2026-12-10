module

public import InhomogeneousModels.LevelBirthArraySquare

/-! Level-dependent clock projection. Upper-level attempts vanish in the
lower generator. A common finite auxiliary clock and checked finite-box
clock independence give projectivity of the actual continuous semigroups. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels
namespace LevelBirthArray

theorem squareStep_pushforward {T : Type*} (b : ℕ → Rates) (N : ℕ) (c : ℝ)
    (π : DetStructures.State N → T) (x : DetStructures.State N) (y : T) :
    DetStructures.countingPushforward π (squareStep b N c x) y =
      (1-(∑ q : Fin N × Fin N, clockRate b x q)/c) * DetStructures.delta (π x) y +
      ∑ q : Fin N × Fin N, clockRate b x q/c * DetStructures.delta (π (DetStructures.jump x q.1 q.2)) y := by
  have hd (s : DetStructures.State N) (v : ℝ) :
      HasSum (fun z => (v*DetStructures.delta s z)*DetStructures.delta (π z) y)
        (v*DetStructures.delta (π s) y) := by
    convert hasSum_single s (fun z hz => ?_) using 1
    · simp [DetStructures.delta]
    · simp [DetStructures.delta,Ne.symm hz]
  have hs := (hd x (1-(∑ q : Fin N × Fin N, clockRate b x q)/c)).add
    (hasSum_sum (s := Finset.univ) (fun q _ => hd (DetStructures.jump x q.1 q.2) (clockRate b x q/c)))
  rw [DetStructures.countingPushforward_eq_delta]
  convert hs.tsum_eq using 1
  congr 1
  funext z
  simp only [squareStep,add_mul,Finset.sum_mul]

theorem squareStep_pushforward_generator {T : Type*} (b : ℕ → Rates) (N : ℕ) (c : ℝ)
    (π : DetStructures.State N → T) (x : DetStructures.State N) (y : T) :
    DetStructures.countingPushforward π (squareStep b N c x) y =
      DetStructures.delta (π x) y +
      (∑ q : Fin N × Fin N, clockRate b x q *
        (DetStructures.delta (π (DetStructures.jump x q.1 q.2)) y-DetStructures.delta (π x) y))/c := by
  rw [squareStep_pushforward]
  have hsum : (∑ q : Fin N × Fin N, clockRate b x q/c *
      DetStructures.delta (π (DetStructures.jump x q.1 q.2)) y) =
      (∑ q : Fin N × Fin N, clockRate b x q * DetStructures.delta (π (DetStructures.jump x q.1 q.2)) y)/c := by
    simp_rw [div_mul_eq_mul_div]
    exact (Finset.sum_div _ _ _).symm
  rw [hsum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

/-- A projected clock below depth M has exactly the same site and level rate;
all remaining attempts act trivially on that prefix. -/
theorem projection_generator {M N : ℕ} (hMN : M≤N) (b : ℕ → Rates)
    (x : DetStructures.State N) (y : DetStructures.State M) :
    (∑ q : Fin N × Fin N, clockRate b x q *
      (DetStructures.delta (DetStructures.project M (DetStructures.jump x q.1 q.2)) y-
        DetStructures.delta (DetStructures.project M x) y)) =
      ∑ q : Fin M × Fin M, clockRate b (DetStructures.project M x) q *
        (DetStructures.delta (DetStructures.jump (DetStructures.project M x) q.1 q.2) y-
          DetStructures.delta (DetStructures.project M x) y) := by
  let e : Fin M × Fin M → Fin N × Fin N := fun q => (Fin.castLE hMN q.1,Fin.castLE hMN q.2)
  have he : Function.Injective e := by
    intro q r h
    exact Prod.ext (Fin.ext (congrArg (fun z : Fin N × Fin N => z.1.val) h))
      (Fin.ext (congrArg (fun z : Fin N × Fin N => z.2.val) h))
  symm
  apply Fintype.sum_of_injective e he
  · intro q hq
    by_cases hn : M≤q.1.val
    · rw [DetStructures.project_jump_of_le hMN x q.1 q.2 hn,sub_self,mul_zero]
    · have hi : M≤q.2.val := by
        by_contra hi
        exact hq ⟨(⟨q.1.val,by omega⟩,⟨q.2.val,by omega⟩),rfl⟩
      have hni : ¬q.2≤q.1 := by simp only [Fin.le_def]; omega
      simp [clockRate,hni]
  · intro q
    have hnN : q.1.val<N := lt_of_lt_of_le q.1.isLt hMN
    have hiN : q.2.val<N := lt_of_lt_of_le q.2.isLt hMN
    rw [DetStructures.project_jump_of_lt hMN x (e q).1 (e q).2 q.1.isLt q.2.isLt]
    congr 1
    simp only [clockRate,e,Fin.le_def,DetStructures.project,DetStructures.entry,hnN,hiN,↓reduceDIte]
    rfl

theorem squareStep_projection {M N : ℕ} (hMN : M≤N) (b : ℕ → Rates) (c : ℝ) (hc : c≠0)
    (x : DetStructures.State N) (y : DetStructures.State M) :
    DetStructures.countingPushforward (DetStructures.project M) (squareStep b N c x) y =
      squareStep b M c (DetStructures.project M x) y := by
  rw [squareStep_pushforward_generator,projection_generator hMN]
  have hg := squareStep_generator b M c hc (DetStructures.project M x) y
  have he : squareStep b M c (DetStructures.project M x) y-
      DetStructures.delta (DetStructures.project M x) y =
      (∑ q : Fin M × Fin M, clockRate b (DetStructures.project M x) q *
        (DetStructures.delta (DetStructures.jump (DetStructures.project M x) q.1 q.2) y-
          DetStructures.delta (DetStructures.project M x) y))/c := (eq_div_iff hc).mpr (by nlinarith [hg])
  linarith

def squareBirth (b : ℕ → Rates) (N : ℕ) (t : ℝ) : DetStructures.State N → DetStructures.State N → ℝ :=
  DetStructures.poissonEvolution (clock b N) (squareStep b N (clock b N)) t

theorem squareBirth_countingProbability (b : ℕ → Rates) (N : ℕ) (t : ℝ) (ht : 0≤t)
    (x : DetStructures.State N) : DetStructures.CountingProbability (squareBirth b N t x) :=
  DetStructures.poissonEvolution_countingProbability
    (squareStep_countingProbability b N _ (clock_pos b N) (bound_le_clock b N)) _ _
    (mul_nonneg (clock_pos b N).le ht) x

/-- Any finite lower square is an autonomous Markov projection. Only clocks
for the two finite depths are compared; no bound over all levels is needed. -/
theorem squareBirth_projection {M N : ℕ} (hMN : M≤N) (b : ℕ → Rates)
    (t : ℝ) (ht : 0≤t) (x : DetStructures.State N) (y : DetStructures.State M) :
    DetStructures.countingPushforward (DetStructures.project M) (squareBirth b N t x) y =
      squareBirth b M t (DetStructures.project M x) y := by
  let C := max (clock b N) (clock b M)
  have hNC : clock b N ≤ C := le_max_left _ _
  have hMC : clock b M ≤ C := le_max_right _ _
  have hC : 0<C := (clock_pos b N).trans_le hNC
  have hlarge := squareStep_countingProbability b N C hC ((bound_le_clock b N).trans hNC)
  have hsmall := squareStep_countingProbability b M C hC ((bound_le_clock b M).trans hMC)
  have h := DetStructures.poissonEvolution_lumping hlarge hsmall (DetStructures.project M)
    (squareStep_projection hMN b C hC.ne') C t (mul_nonneg hC.le ht) x y
  calc
    _ = DetStructures.countingPushforward (DetStructures.project M)
        (DetStructures.poissonEvolution C (squareStep b N C) t x) y := by
      apply congrArg (fun w => DetStructures.countingPushforward (DetStructures.project M) w y)
      funext z
      exact squareStep_clock_independent b N _ C (clock_pos b N).ne' hC.ne' t x z
    _ = DetStructures.poissonEvolution C (squareStep b M C) t (DetStructures.project M x) y := h
    _ = _ := squareStep_clock_independent b M C _ hC.ne' (clock_pos b M).ne' t _ _

end LevelBirthArray
end InhomogeneousModels
