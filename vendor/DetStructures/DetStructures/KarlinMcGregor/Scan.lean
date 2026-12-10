module
public import DetStructures.Uniformization.BoundsIndependence
public import DetStructures.SpectralAlgebra
                                                                     
                                                                                                   
                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.KM
def rowJump {N : ℕ} (x : Row N) (i : Fin N) : Row N :=
  Function.update x i (x i + 1)

/-- One idle channel and one Bernoulli channel per particle. The idle channel
allows the same definition to cover zero particles. -/
noncomputable def scanStep (E : Environment) {N : ℕ} (x y : Row N) : ℝ :=
  (delta x y + ∑ i, ((1 - E.rate (x i) * (E.upper + 1)⁻¹) * delta x y +
    (E.rate (x i) * (E.upper + 1)⁻¹) * delta (rowJump x i) y)) / (N + 1 : ℕ)

noncomputable def jointClock (E : Environment) (N : ℕ) : ℝ :=
  (N + 1 : ℕ) * (E.upper + 1)

theorem scanStep_nonneg (E : Environment) {N : ℕ} (x y : Row N) :
    0 ≤ scanStep E x y := by
  have hc : 0 < E.upper + 1 := by linarith [E.upper_pos]
  have hd {S : Type} (x y : S) : 0 ≤ delta x y := by unfold delta; split_ifs <;> norm_num
  unfold scanStep
  apply div_nonneg
  · apply add_nonneg (hd x y)
    apply Finset.sum_nonneg
    intro i _
    have hp : E.rate (x i) * (E.upper + 1)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ hc).mpr (by linarith [E.le_upper (x i)])
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (hd x y))
      (mul_nonneg (mul_nonneg (E.rate_pos (x i)).le (inv_nonneg.mpr hc.le))
        (hd (rowJump x i) y))
  · positivity

theorem scanStep_hasSum (E : Environment) {N : ℕ} (x : Row N) :
    HasSum (scanStep E x) 1 := by
  have hd (x : Row N) : HasSum (delta x) 1 := by
    have he : delta x = fun y => if y = x then (1 : ℝ) else 0 := by
      funext y
      simp [delta, eq_comm]
    rw [he]
    exact hasSum_ite_eq x (1 : ℝ)
  have hi (i : Fin N) := ((hd x).mul_left (1 - E.rate (x i) * (E.upper + 1)⁻¹)).add
    ((hd (rowJump x i)).mul_left (E.rate (x i) * (E.upper + 1)⁻¹))
  have h := ((hd x).add (hasSum_sum (s := Finset.univ) (fun i _ => hi i))).div_const (N + 1 : ℕ)
  change HasSum (fun y => scanStep E x y) 1
  convert h using 1
  · rfl
  · have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    simp [add_comm, hn]


theorem scanStep_countingProbability (E : Environment) {n : ℕ} (x : Row n) :
    CountingProbability (scanStep E x) :=
  ⟨scanStep_nonneg E x, (scanStep_hasSum E x).summable, (scanStep_hasSum E x).tsum_eq⟩

/-- Restricting the sequential independent chain kills every transition outside
its strict chamber; lost mass is not redistributed. -/
def killedStep (E : Environment) {n : ℕ} (x y : W n) : ℝ := scanStep E x.val y.val

/-- The killed law is an actual Poisson series of the restricted chain. -/
def killedKernel (E : Environment) (n : ℕ) (t : ℝ) (x y : W n) : ℝ :=
  poissonEvolution (jointClock E n) (killedStep E) t x y

theorem jointClock_pos (E : Environment) (n : ℕ) : 0 < jointClock E n := by
  unfold jointClock
  exact mul_pos (by positivity) (by linarith [E.upper_pos])

private theorem subtype_tsum_le {α : Type*} (p : α → Prop) (f : α → ℝ)
    (hf : Summable f) (hn : ∀ x, 0 ≤ f x) :
    (∑' x : {x // p x}, f x.val) ≤ ∑' x, f x := by
  have he : (∑' x : {x // p x}, f x.val) = ∑' x, if p x then f x else 0 := by
    simpa only [Set.coe_ofPred, Set.indicator_apply, Set.mem_ofPred_eq] using
      tsum_subtype {x | p x} f
  rw [he]
  apply Summable.tsum_le_tsum
  · intro x
    split_ifs <;> simp_all
  · apply Summable.of_nonneg_of_le _ _ hf
    · intro x
      split_ifs <;> simp_all
    · intro x
      split_ifs <;> simp_all
  · exact hf

theorem killed_matrixPower_nonneg (E : Environment) {n : ℕ} (m : ℕ) (x y : W n) :
    0 ≤ matrixPower (killedStep E) m x y := by
  induction m generalizing x with
  | zero => exact delta_nonneg x y
  | succ m ih =>
    exact tsum_nonneg (fun z => mul_nonneg (scanStep_nonneg E x.val z.val) (ih z))

theorem killed_matrixPower_le_scan (E : Environment) {n : ℕ} (m : ℕ) (x y : W n) :
    matrixPower (killedStep E) m x y ≤ matrixPower (scanStep E) m x.val y.val := by
  induction m generalizing x with
  | zero =>
    by_cases hxy : x = y <;> simp [matrixPower, delta, Subtype.val_injective.eq_iff, hxy]
  | succ m ih =>
    let f (z : Row n) := scanStep E x.val z * matrixPower (scanStep E) m z y.val
    have hf : Summable f := by
      apply Summable.of_nonneg_of_le _ _ (scanStep_countingProbability E x.val).2.1
      · intro z
        exact mul_nonneg (scanStep_nonneg E x.val z)
          ((matrixPower_countingProbability (scanStep_countingProbability E) m z).1 y.val)
      · intro z
        exact mul_le_of_le_one_right (scanStep_nonneg E x.val z)
          (countingProbability_le_one (matrixPower_countingProbability
            (scanStep_countingProbability E) m z) y.val)
    have hkill : Summable (fun z : W n =>
        killedStep E x z * matrixPower (killedStep E) m z y) := by
      apply Summable.of_nonneg_of_le _ _ (hf.subtype StrictMono)
      · intro z
        exact mul_nonneg (scanStep_nonneg E x.val z.val) (killed_matrixPower_nonneg E m z y)
      · intro z
        exact mul_le_mul_of_nonneg_left (ih z) (scanStep_nonneg E x.val z.val)
    calc
      _ ≤ ∑' z : W n, f z.val := Summable.tsum_le_tsum
        (fun z => mul_le_mul_of_nonneg_left (ih z) (scanStep_nonneg E x.val z.val))
        hkill (hf.subtype StrictMono)
      _ ≤ ∑' z : Row n, f z := subtype_tsum_le StrictMono f hf (fun z =>
        mul_nonneg (scanStep_nonneg E x.val z)
          ((matrixPower_countingProbability (scanStep_countingProbability E) m z).1 y.val))
      _ = _ := rfl

theorem killedKernel_nonneg (E : Environment) {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    0 ≤ killedKernel E n t x y := by
  have hc : 0 ≤ jointClock E n * t := mul_nonneg (jointClock_pos E n).le ht
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun m =>
    mul_nonneg (div_nonneg (pow_nonneg hc m) (Nat.cast_nonneg _))
      (killed_matrixPower_nonneg E m x y)))

theorem killedKernel_le_scan (E : Environment) {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (x y : W n) :
    killedKernel E n t x y ≤
      poissonEvolution (jointClock E n) (scanStep E) t x.val y.val := by
  have hc : 0 ≤ jointClock E n * t := mul_nonneg (jointClock_pos E n).le ht
  have hs := poissonEvolution_entry_summable (scanStep_countingProbability E)
    (jointClock E n) t hc x.val y.val
  have hnon (m : ℕ) : 0 ≤ (jointClock E n * t) ^ m / (m.factorial : ℝ) := by positivity
  have hk : Summable (fun m => (jointClock E n * t) ^ m / (m.factorial : ℝ) *
      matrixPower (killedStep E) m x y) := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro m
      exact mul_nonneg (hnon m) (killed_matrixPower_nonneg E m x y)
    · intro m
      exact mul_le_mul_of_nonneg_left (killed_matrixPower_le_scan E m x y) (hnon m)
  exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
    (fun m => mul_le_mul_of_nonneg_left (killed_matrixPower_le_scan E m x y) (hnon m)) hk hs)
    (Real.exp_pos _).le

/-- The independently killed chain has a summable subprobability row. -/
theorem killedKernel_submarkov (E : Environment) {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (x : W n) :
    Summable (killedKernel E n t x) ∧ (∑' y : W n, killedKernel E n t x y) ≤ 1 := by
  have hc : 0 ≤ jointClock E n * t := mul_nonneg (jointClock_pos E n).le ht
  have hp := poissonEvolution_countingProbability (scanStep_countingProbability E)
    (jointClock E n) t hc x.val
  have hs : Summable (killedKernel E n t x) :=
    Summable.of_nonneg_of_le (fun y => killedKernel_nonneg E t ht x y)
      (fun y => killedKernel_le_scan E t ht x y) (hp.2.1.subtype StrictMono)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' y : W n, poissonEvolution (jointClock E n) (scanStep E) t x.val y.val :=
      Summable.tsum_le_tsum (fun y => killedKernel_le_scan E t ht x y)
        hs (hp.2.1.subtype StrictMono)
    _ ≤ ∑' y : Row n, poissonEvolution (jointClock E n) (scanStep E) t x.val y :=
      subtype_tsum_le StrictMono _ hp.2.1 hp.1
    _ = 1 := hp.2.2

end DetStructures.KM
