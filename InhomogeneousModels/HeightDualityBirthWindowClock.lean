module

public import InhomogeneousModels.HeightDualityBirthWindowGenerator
public import DetStructures.Uniformization.BoundsIndependence

/-! Actual clock-kernel contraction and clock-independent finite evolution. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix.Norms.Operator
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

theorem holding_pushforward_generator {T : Type*} {N : ℕ} (b : ℕ → Rates)
    (π : Array N → T) (z : Array N) (v : T) :
    DetStructures.countingPushforward π (LevelBirthArray.holding b z) v =
      DetStructures.delta (π z) v +
      (∑ q : Slot N, (b q.1.val).atSite (z.val q.1 q.2) *
        (DetStructures.delta (π (birthArray z q)) v-DetStructures.delta (π z) v))/
          LevelBirthArray.clock b N := by
  have hdelta (a y : Array N) : (delta a y : ℝ) = DetStructures.delta a y := by
    by_cases h : a=y <;> simp [delta,DetStructures.delta,h]
  have hd (a : Array N) (c : ℝ) :
      HasSum (fun y => (c*DetStructures.delta a y)*DetStructures.delta (π y) v)
        (c*DetStructures.delta (π a) v) := by
    convert hasSum_single a (fun y hy => ?_) using 1
    · simp [DetStructures.delta]
    · simp [DetStructures.delta,Ne.symm hy]
  have hs := (hd z (1-∑ q : Slot N, (b q.1.val).atSite (z.val q.1 q.2)/LevelBirthArray.clock b N)).add
    (hasSum_sum (s:=Finset.univ) (fun q _ =>
      hd (birthArray z q) ((b q.1.val).atSite (z.val q.1 q.2)/LevelBirthArray.clock b N)))
  have he : DetStructures.countingPushforward π (LevelBirthArray.holding b z) v =
      (1-∑ q : Slot N, (b q.1.val).atSite (z.val q.1 q.2)/LevelBirthArray.clock b N)*
        DetStructures.delta (π z) v +
      ∑ q : Slot N, (b q.1.val).atSite (z.val q.1 q.2)/LevelBirthArray.clock b N*
        DetStructures.delta (π (birthArray z q)) v := by
    rw [DetStructures.countingPushforward_eq_delta]
    convert hs.tsum_eq using 1
    congr 1
    funext y
    simp only [LevelBirthArray.holding,add_mul,Finset.sum_mul,hdelta]
  rw [he]
  have hsum : (∑ q : Slot N, (b q.1.val).atSite (z.val q.1 q.2)/LevelBirthArray.clock b N *
      DetStructures.delta (π (birthArray z q)) v) =
      (∑ q : Slot N, (b q.1.val).atSite (z.val q.1 q.2)*
        DetStructures.delta (π (birthArray z q)) v)/LevelBirthArray.clock b N := by
    simp_rw [div_mul_eq_mul_div]
    exact (Finset.sum_div _ _ _).symm
  rw [hsum,← Finset.sum_div]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

/-- Exact normalized one-attempt forward lumping to the finite window. -/
theorem holding_projection {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates)
    (z : Array N) (v : State K L D) :
    DetStructures.countingPushforward (observe hN) (LevelBirthArray.holding b z) v =
      step b (LevelBirthArray.clock b N) (observe hN z) v := by
  rw [holding_pushforward_generator,generator_projection hN]
  rfl

theorem step_probability {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates) (u : State K L D) :
    DetStructures.CountingProbability (step b (LevelBirthArray.clock b N) u) := by
  cases u with
  | none =>
    convert DetStructures.delta_countingProbability (none : State K L D) using 1
    funext v
    exact step_none b _ v
  | some w =>
    have h := DetStructures.countingPushforward_countingProbability (observe (D:=D) hN)
      (LevelBirthArray.holding_countingProbability b (w.extend.val.truncate N))
    convert h using 1
    funext v
    rw [holding_projection,observe_extend]

theorem matrixPower_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    DetStructures.matrixPower p n i j = (p^n) i j := by
  induction n generalizing i j with
  | zero => simp [DetStructures.matrixPower,DetStructures.delta,Matrix.one_apply]
  | succ n ih =>
    rw [DetStructures.matrixPower,pow_succ']
    simp only [Matrix.mul_apply,ih,tsum_fintype]

def generatorMatrix {K L D : ℕ} (b : ℕ → Rates) : Matrix (State K L D) (State K L D) ℝ :=
  generator b

def stepMatrix {K L D : ℕ} (b : ℕ → Rates) (c : ℝ) : Matrix (State K L D) (State K L D) ℝ :=
  step b c

/-- One fixed mathematical transition, independent of every auxiliary clock. -/
def birthMatrix {K L D : ℕ} (b : ℕ → Rates) (t : ℝ) : Matrix (State K L D) (State K L D) ℝ :=
  NormedSpace.exp (t • (generatorMatrix b : Matrix (State K L D) (State K L D) ℝ))

def birth {K L D : ℕ} (b : ℕ → Rates) (t : ℝ) (u v : State K L D) : ℝ :=
  birthMatrix b t u v

theorem clockIndependent {K L D : ℕ} (b : ℕ → Rates) (c : ℝ) (hc : c≠0) (t : ℝ)
    (u v : State K L D) :
    DetStructures.poissonEvolution c (step b c) t u v = birth b t u v := by
  trans DetStructures.finitePoissonFlow c (stepMatrix b c) t u v
  · exact DetStructures.poissonEvolution_eq_finitePoissonFlow c (step b c) (stepMatrix b c) id
      (fun n i j => matrixPower_eq_pow _ n i j) t u v
  rw [DetStructures.finitePoissonFlow_eq_exp_generator]
  have hg : c • ((stepMatrix b c : Matrix (State K L D) (State K L D) ℝ)-1) = generatorMatrix b := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,stepMatrix,step,DetStructures.delta,generatorMatrix]
    field_simp
    ring_nf
  rw [hg]
  rfl

/-- Exact arbitrary-depth projection of the actual continuous source law. -/
theorem birth_projection {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates)
    (t : ℝ) (ht : 0 ≤ t) (z : Array N) (v : State K L D) :
    DetStructures.countingPushforward (observe hN) (LevelBirthArray.birth b t z) v =
      birth b t (observe hN z) v := by
  unfold LevelBirthArray.birth
  rw [uniformized_eq_countingPoisson]
  rw [DetStructures.poissonEvolution_lumping (LevelBirthArray.holding_countingProbability b)
    (step_probability hN b) (observe hN) (holding_projection hN b)
    (LevelBirthArray.clock b N) t (mul_nonneg (LevelBirthArray.clock_pos b N).le ht)]
  exact clockIndependent b _ (LevelBirthArray.clock_pos b N).ne' t _ _

theorem birth_probability {K L D : ℕ} (b : ℕ → Rates) (t : ℝ) (ht : 0 ≤ t)
    (u : State K L D) : DetStructures.CountingProbability (birth b t u) := by
  have h := DetStructures.poissonEvolution_countingProbability (step_probability (N:=K+L) le_rfl b)
    (LevelBirthArray.clock b (K+L)) t
    (mul_nonneg (LevelBirthArray.clock_pos b (K+L)).le ht) u
  convert h using 1
  funext v
  exact (clockIndependent b _ (LevelBirthArray.clock_pos b (K+L)).ne' t u v).symm

end InhomogeneousModels.HeightDualityBirthWindow
