module

public import DetStructures.Statements
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Algebra.Exponential

                                                                             
                                                                              
                                                          
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem rate_pos (E : Environment) (x : ℕ) : 0 < E.rate x :=
  E.lower_pos.trans_le (E.lower_le x)

theorem upper_pos (E : Environment) : 0 < E.upper :=
  (rate_pos E 0).trans_le (E.le_upper 0)

theorem delta_nonneg {α : Type*} (a b : α) : 0 ≤ delta a b := by
  unfold delta
  split_ifs <;> norm_num

theorem delta_countingProbability {α : Type*} (a : α) : CountingProbability (delta a) := by
  classical
  have h : HasSum (delta a) 1 := by
    change HasSum (fun b => if a = b then (1 : ℝ) else 0) 1
    simpa only [eq_comm] using (hasSum_ite_eq a (1 : ℝ))
  exact ⟨delta_nonneg a, h.summable, h.tsum_eq⟩

/-- A mixture of honest counting densities is an honest counting density.
The product summability argument justifies the interchange of the two sums. -/
theorem countingProbability_mixture {ι α : Type*} {w : ι → ℝ} {K : ι → α → ℝ}
    (hw : CountingProbability w) (hK : ∀ i, CountingProbability (K i)) :
    CountingProbability (fun a => ∑' i, w i * K i a) := by
  have hnonneg (p : ι × α) : 0 ≤ w p.1 * K p.1 p.2 :=
    mul_nonneg (hw.1 _) ((hK _).1 _)
  have hrow (i : ι) : Summable (fun a => w i * K i a) :=
    (hK i).2.1.mul_left _
  have hsum (i : ι) : (∑' a, w i * K i a) = w i := by
    rw [tsum_mul_left, (hK i).2.2, mul_one]
  have hp : Summable (fun p : ι × α => w p.1 * K p.1 p.2) :=
    (summable_prod_of_nonneg hnonneg).2 ⟨hrow, by simpa only [hsum] using hw.2.1⟩
  refine ⟨fun a => tsum_nonneg (fun i => hnonneg (i, a)), hp.prod_symm.prod, ?_⟩
  exact (Summable.tsum_comm (f := fun (i : ι) (a : α) => w i * K i a) hp).trans
    (by simpa only [hsum] using hw.2.2)

/-- Every power of a stochastic matrix has summable, normalised rows. -/
theorem matrixPower_countingProbability {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (n : ℕ) (a : α) :
    CountingProbability (matrixPower p n a) := by
  induction n generalizing a with
  | zero => exact delta_countingProbability a
  | succ n ih => exact countingProbability_mixture (hp a) ih

theorem birthStep_countingProbability (E : Environment) (x : ℕ) :
    CountingProbability (birthStep E x) := by
  have hc : 0 < E.upper + 1 := by linarith [upper_pos E]
  have hr : 0 ≤ E.rate x / (E.upper + 1) := div_nonneg (rate_pos E x).le hc.le
  have hle : E.rate x / (E.upper + 1) ≤ 1 :=
    (div_le_one hc).2 (by linarith [E.le_upper x])
  have hs₀ := (delta_countingProbability x).2.1.mul_left (1 - E.rate x / (E.upper + 1))
  have hs₁ := (delta_countingProbability (x + 1)).2.1.mul_left (E.rate x / (E.upper + 1))
  refine ⟨fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr hle) (delta_nonneg _ _))
    (mul_nonneg hr (delta_nonneg _ _)), hs₀.add hs₁, ?_⟩
  rw [show birthStep E x = fun y =>
    (1 - E.rate x / (E.upper + 1)) * delta x y +
      E.rate x / (E.upper + 1) * delta (x + 1) y from rfl,
    hs₀.tsum_add hs₁, tsum_mul_left, tsum_mul_left,
    (delta_countingProbability x).2.2, (delta_countingProbability (x + 1)).2.2]
  ring

                                                                                   
theorem poissonWeights_countingProbability (v : ℝ) (hv : 0 ≤ v) :
    CountingProbability (fun n : ℕ => Real.exp (-v) * (v ^ n / (n.factorial : ℝ))) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp v).mul_left (Real.exp (-v))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hs
  exact ⟨fun n => by positivity, hs.summable, hs.tsum_eq⟩

/-- The literal uniformisation series has a summable probability row. -/
theorem poissonEvolution_countingProbability {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (c t : ℝ) (hct : 0 ≤ c * t) (a : α) :
    CountingProbability (poissonEvolution c p t a) := by
  have h := countingProbability_mixture (poissonWeights_countingProbability (c * t) hct)
    (fun n => matrixPower_countingProbability hp n a)
  have heq : (fun b => ∑' n : ℕ,
      (Real.exp (-(c * t)) * ((c * t) ^ n / (n.factorial : ℝ))) * matrixPower p n a b) =
      poissonEvolution c p t a := by
    funext b
    rw [poissonEvolution, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [neg_mul]
    ring
  exact heq ▸ h

theorem birth_countingProbability (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x : ℕ) :
    CountingProbability (birth E t x) :=
  poissonEvolution_countingProbability (birthStep_countingProbability E) _ _
    (mul_nonneg (by linarith [upper_pos E]) ht) x

/-- Summability of the unscaled series at each entry, useful for termwise identities. -/
theorem poissonEvolution_entry_summable {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (c t : ℝ) (hct : 0 ≤ c * t) (a b : α) :
    Summable (fun n : ℕ => (c * t) ^ n / (n.factorial : ℝ) * matrixPower p n a b) := by
  have hbound (n : ℕ) : matrixPower p n a b ≤ 1 := by
    have h := matrixPower_countingProbability hp n a
    simpa only [h.2.2] using h.2.1.le_tsum b (fun z _ => h.1 z)
  apply Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (by positivity) ((matrixPower_countingProbability hp n a).1 b))
    (fun n => ?_) (NormedSpace.expSeries_div_summable (c * t))
  exact mul_le_of_le_one_right (by positivity) (hbound n)

theorem birth_entry_summable (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    Summable (fun n : ℕ => ((E.upper + 1) * t) ^ n / (n.factorial : ℝ) *
      matrixPower (birthStep E) n x y) :=
  poissonEvolution_entry_summable (birthStep_countingProbability E) _ _
    (mul_nonneg (by linarith [upper_pos E]) ht) x y

/-- The embedded birth chain has only its holding and right-jump branches. -/
theorem birthStep_matrixPower_succ (E : Environment) (n x y : ℕ) :
    matrixPower (birthStep E) (n + 1) x y =
      (1 - E.rate x / (E.upper + 1)) * matrixPower (birthStep E) n x y +
      E.rate x / (E.upper + 1) * matrixPower (birthStep E) n (x + 1) y := by
  simp only [matrixPower, birthStep, add_mul]
  have hs (z : ℕ) (a : ℝ) :
      Summable (fun c => a * delta z c * matrixPower (birthStep E) n c y) := by
    apply (hasSum_single z (fun b hb => ?_)).summable
    simp [delta, Ne.symm hb]
  rw [(hs x _).tsum_add (hs (x + 1) _)]
  simp [delta, eq_comm]

theorem clockBound_pos (E : Environment) (N : ℕ) : 0 < clockBound E N := by
  unfold clockBound
  have : 0 ≤ (N * N : ℕ) * E.upper :=
    mul_nonneg (Nat.cast_nonneg _) (upper_pos E).le
  linarith

theorem clockRate_nonneg (E : Environment) {N : ℕ} (a : State N)
    (c : Fin N × Fin N) : 0 ≤ clockRate E a c := by
  unfold clockRate
  split_ifs
  · exact (rate_pos E _).le
  · rfl

theorem clockRate_le_upper (E : Environment) {N : ℕ} (a : State N)
    (c : Fin N × Fin N) : clockRate E a c ≤ E.upper := by
  unfold clockRate
  split_ifs
  · exact E.le_upper _
  · exact (upper_pos E).le

theorem sum_clockRate_lt_clockBound (E : Environment) {N : ℕ} (a : State N) :
    (∑ c : Fin N × Fin N, clockRate E a c) < clockBound E N := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => clockRate_le_upper E a c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at h
  dsimp only [clockBound]
  linarith

theorem discreteStep_countingProbability (E : Environment) (N : ℕ) (a : State N) :
    CountingProbability (discreteStep E N a) := by
  have hc := clockBound_pos E N
  have hhold : 0 ≤ 1 - (∑ c, clockRate E a c) / clockBound E N :=
    sub_nonneg.mpr ((div_le_one hc).2 (sum_clockRate_lt_clockBound E a).le)
  have hs₀ := (delta_countingProbability a).2.1.mul_left
    (1 - (∑ c, clockRate E a c) / clockBound E N)
  have hs₁ (c : Fin N × Fin N) :=
    (delta_countingProbability (jump a c.1 c.2)).2.1.mul_left
      (clockRate E a c / clockBound E N)
  have hs := summable_sum (s := (Finset.univ : Finset (Fin N × Fin N)))
    (fun c _ => hs₁ c)
  refine ⟨fun b => add_nonneg (mul_nonneg hhold (delta_nonneg _ _))
    (Finset.sum_nonneg (fun c _ => mul_nonneg
      (div_nonneg (clockRate_nonneg E a c) hc.le) (delta_nonneg _ _))), hs₀.add hs, ?_⟩
  change (∑' b : State N,
    ((1 - (∑ c, clockRate E a c) / clockBound E N) * delta a b +
      ∑ c : Fin N × Fin N, clockRate E a c / clockBound E N * delta (jump a c.1 c.2) b)) = 1
  rw [hs₀.tsum_add hs, tsum_mul_left, (delta_countingProbability a).2.2,
    Summable.tsum_finsetSum (fun c _ => hs₁ c)]
  simp only [tsum_mul_left, (delta_countingProbability _).2.2, mul_one]
  rw [← Finset.sum_div]
  ring

theorem pushBlock_countingProbability (E : Environment) (N : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (a : State N) : CountingProbability (pushBlock E N t a) :=
  poissonEvolution_countingProbability (discreteStep_countingProbability E N) _ _
    (mul_nonneg (clockBound_pos E N).le ht) a

@[simp] theorem poissonEvolution_zero {α : Type*} (c : ℝ) (p : α → α → ℝ)
    (a b : α) : poissonEvolution c p 0 a b = delta a b := by
  simp only [poissonEvolution, mul_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp [matrixPower]
  · intro n hn
    simp [zero_pow hn]

@[simp] theorem birth_zero (E : Environment) (x y : ℕ) : birth E 0 x y = delta x y :=
  poissonEvolution_zero _ _ _ _

@[simp] theorem pushBlock_zero (E : Environment) (N : ℕ) (a b : State N) :
    pushBlock E N 0 a b = delta a b :=
  poissonEvolution_zero _ _ _ _

theorem countingProbability_le_one {α : Type*} {w : α → ℝ}
    (hw : CountingProbability w) (a : α) : w a ≤ 1 := by
  simpa only [hw.2.2] using hw.2.1.le_tsum a (fun z _ => hw.1 z)

/-- Associativity, with absolute summability justified by probability bounds. -/
theorem stochastic_matrix_assoc {α : Type*} {p q r : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (hq : ∀ a, CountingProbability (q a))
    (hr : ∀ a, CountingProbability (r a)) (a b : α) :
    (∑' c, (∑' d, p a d * q d c) * r c b) =
      ∑' d, p a d * (∑' c, q d c * r c b) := by
  have hrow (d : α) : Summable (fun c => p a d * q d c) :=
    (hq d).2.1.mul_left (p a d)
  have hsum (d : α) : (∑' c, p a d * q d c) = p a d := by
    rw [tsum_mul_left, (hq d).2.2, mul_one]
  have hpq : Summable (fun dc : α × α => p a dc.1 * q dc.1 dc.2) :=
    (summable_prod_of_nonneg (fun dc : α × α =>
      mul_nonneg ((hp a).1 dc.1) ((hq dc.1).1 dc.2))).2
      ⟨hrow, by simpa only [hsum] using (hp a).2.1⟩
  have hpqr : Summable (fun dc : α × α => p a dc.1 * q dc.1 dc.2 * r dc.2 b) :=
    Summable.of_nonneg_of_le
      (fun dc => mul_nonneg (mul_nonneg ((hp a).1 _) ((hq _).1 _)) ((hr _).1 _))
      (fun dc => mul_le_of_le_one_right
        (mul_nonneg ((hp a).1 _) ((hq _).1 _)) (countingProbability_le_one (hr _) b)) hpq
  calc
    _ = ∑' c, ∑' d, p a d * q d c * r c b := by simp_rw [← tsum_mul_right]
    _ = ∑' d, ∑' c, p a d * q d c * r c b :=
      Summable.tsum_comm (f := fun d c => p a d * q d c * r c b) hpqr
    _ = _ := by simp_rw [mul_assoc, tsum_mul_left]

/-- Powers of the literal countable matrix satisfy the discrete semigroup law. -/
theorem matrixPower_add {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (n m : ℕ) (a b : α) :
    matrixPower p (n + m) a b = ∑' c, matrixPower p n a c * matrixPower p m c b := by
  induction n generalizing a with
  | zero => simp [matrixPower, delta]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [matrixPower, ih]
    exact (stochastic_matrix_assoc hp (matrixPower_countingProbability hp n)
      (matrixPower_countingProbability hp m) a b).symm

end DetStructures
