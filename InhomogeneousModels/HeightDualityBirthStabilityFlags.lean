module

public import InhomogeneousModels.HeightDualityBirthStabilityMarked
public import DetStructures.Path.ProductSemigroup

/-! Exact Poisson coupon probabilities for dominating diagonal proposals. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix.Norms.Operator
namespace InhomogeneousModels.HeightDualityBirthStability

def bitKernel (rate t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
  if a = 0 then if b = 0 then Real.exp (-rate*t) else 1-Real.exp (-rate*t)
  else if b = 1 then 1 else 0

def bitGenerator (rate : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
  if a = 0 then if b = 0 then -rate else rate else 0

theorem bitKernel_eq_exp (rate t : ℝ) : bitKernel rate t = NormedSpace.exp (t • (bitGenerator rate : Matrix (Fin 2) (Fin 2) ℝ)) := by
  apply DetStructures.KM.FiniteSemigroup.eq_exp (bitKernel rate) (bitGenerator rate) ?_ ?_ ?_ t
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [bitKernel, Matrix.one_apply]
  · intro s t
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [bitKernel, Matrix.mul_apply, Fin.sum_univ_two, mul_add, Real.exp_add] <;> ring
  · apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    have he : HasDerivAt (fun t : ℝ => Real.exp (-rate*t)) (-rate) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul (-rate)).exp)
    fin_cases a <;> fin_cases b
    · simpa [bitKernel,bitGenerator] using he
    · simpa [bitKernel,bitGenerator] using he.const_sub 1
    · simpa [bitKernel,bitGenerator] using hasDerivAt_const (0:ℝ) (0:ℝ)
    · simpa [bitKernel,bitGenerator] using hasDerivAt_const (0:ℝ) (1:ℝ)

theorem prod_delta_flags {m : ℕ} (f g : Flags m) :
    (∏ i, DetStructures.delta (f i) (g i)) = DetStructures.delta f g := by
  by_cases h : f = g
  · subst g; simp [DetStructures.delta]
  · obtain ⟨i,hi⟩ : ∃ i, f i ≠ g i := by simpa only [funext_iff,not_forall] using h
    rw [show DetStructures.delta f g = 0 by simp [DetStructures.delta,h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [DetStructures.delta,hi])

theorem prod_delta_flags_update {m : ℕ} (f g : Flags m) (i : Fin m) (v : Fin 2) :
    (∏ k ∈ Finset.univ.erase i, DetStructures.delta (f k) (g k)) * DetStructures.delta v (g i) =
      DetStructures.delta (Function.update f i v) g := by
  rw [←prod_delta_flags,←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · simp

theorem product_bitGenerator {m : ℕ} (rate : ℝ) (f g : Flags m) :
    DetStructures.Path.ProductSemigroup.generator m (bitGenerator rate) f g =
      rate * ∑ i : Fin m, (DetStructures.delta (Function.update f i 1) g-DetStructures.delta f g) := by
  have hbit (a b : Fin 2) : bitGenerator rate a b =
      rate*(DetStructures.delta (1:Fin 2) b-DetStructures.delta a b) := by
    fin_cases a <;> fin_cases b <;> simp [bitGenerator,DetStructures.delta]
  unfold DetStructures.Path.ProductSemigroup.generator
  simp_rw [hbit]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : (fun j : Fin m => if f j = g j then (1:ℝ) else 0) =
      (fun j => DetStructures.delta (f j) (g j)) := by
    funext j; by_cases hj : f j = g j <;> simp [DetStructures.delta,hj]
  rw [hd]
  change (∏ j ∈ Finset.univ.erase i, DetStructures.delta (f j) (g j)) *
    (rate*(DetStructures.delta (1:Fin 2) (g i)-DetStructures.delta (f i) (g i))) = _
  rw [mul_left_comm, mul_sub, prod_delta_flags_update,prod_delta_flags_update,Function.update_eq_self]

theorem flagsStep_generator {N m : ℕ} (R : ℝ) (label : Square N → Option (Fin m)) (f g : Flags m) :
    proposalClock N R * (flagsStep R label f g-DetStructures.delta f g) =
      R * ∑ q : Square N, (DetStructures.delta (mark label f q) g-DetStructures.delta f g) := by
  have hc := (proposalClock_pos N R).ne'
  unfold flagsStep
  rw [←Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  field_simp
  ring

/-- Every selected diagonal has exactly d first-column proposal clocks. -/
theorem flagsStep_group_generator {N m : ℕ} (R : ℝ) (label : Square N → Option (Fin m)) (d : ℕ)
    (hcard : ∀ j, (Finset.univ.filter (fun q : Square N => label q = some j)).card = d)
    (f g : Flags m) :
    proposalClock N R*(flagsStep R label f g-DetStructures.delta f g) =
      DetStructures.Path.ProductSemigroup.generator m (bitGenerator (R*d)) f g := by
  rw [flagsStep_generator,product_bitGenerator]
  have he (q : Square N) : DetStructures.delta (mark label f q) g-DetStructures.delta f g =
      ∑ j : Fin m, if label q = some j then
        DetStructures.delta (Function.update f j 1) g-DetStructures.delta f g else 0 := by
    cases hq : label q with
    | none => simp [mark,hq]
    | some j => simp [mark,hq,eq_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hs (j : Fin m) :
      (∑ q : Square N, if label q = some j then
        DetStructures.delta (Function.update f j 1) g-DetStructures.delta f g else 0) =
      d*(DetStructures.delta (Function.update f j 1) g-DetStructures.delta f g) := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,hcard,nsmul_eq_mul]
  simp_rw [hs,←Finset.mul_sum]
  ring

/-- The flag coordinates are independent absorbing exponential clocks, proved
from their literal finite matrix exponential, not assumed independent. -/
theorem flagsPoisson_eq_product {N m : ℕ} (R : ℝ) (label : Square N → Option (Fin m)) (d : ℕ)
    (hcard : ∀ j, (Finset.univ.filter (fun q : Square N => label q = some j)).card = d)
    (t : ℝ) (f g : Flags m) :
    DetStructures.poissonEvolution (proposalClock N R) (flagsStep R label) t f g =
      ∏ j : Fin m, bitKernel (R*d) t (f j) (g j) := by
  have hp (n : ℕ) (a b : Flags m) : DetStructures.matrixPower (flagsStep R label) n a b =
      (((flagsStep R label : Matrix (Flags m) (Flags m) ℝ))^n) a b := by
    induction n generalizing a with
    | zero => simp [DetStructures.matrixPower,DetStructures.delta,Matrix.one_apply]
    | succ n ih => simp only [DetStructures.matrixPower,pow_succ',Matrix.mul_apply,ih,tsum_fintype]
  have hflow := DetStructures.poissonEvolution_eq_finitePoissonFlow (proposalClock N R) (flagsStep R label)
    (flagsStep R label) id hp t f g
  simp only [id_eq] at hflow
  rw [hflow,DetStructures.finitePoissonFlow_eq_exp_generator]
  have hg : proposalClock N R • ((flagsStep R label : Matrix (Flags m) (Flags m) ℝ)-1) =
      DetStructures.Path.ProductSemigroup.generator m (bitGenerator (R*d)) := by
    ext a b
    have h := flagsStep_group_generator R label d hcard a b
    by_cases hab : a = b <;>
      simpa [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,DetStructures.delta,hab] using h
  rw [hg,←DetStructures.Path.ProductSemigroup.product_exp,←bitKernel_eq_exp]
  rfl

theorem flagsPoisson_all_hit {N m : ℕ} (R : ℝ) (label : Square N → Option (Fin m)) (d : ℕ)
    (hcard : ∀ j, (Finset.univ.filter (fun q : Square N => label q = some j)).card = d) (t : ℝ) :
    DetStructures.poissonEvolution (proposalClock N R) (flagsStep R label) t (fun _ => 0) (fun _ => 1) =
      (1-Real.exp (-(R*d)*t))^m := by
  rw [flagsPoisson_eq_product R label d hcard]
  simp [bitKernel]

end InhomogeneousModels.HeightDualityBirthStability
