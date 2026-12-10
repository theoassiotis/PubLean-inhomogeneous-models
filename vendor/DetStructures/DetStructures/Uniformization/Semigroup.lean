module

public import DetStructures.Uniformization

                                                                          
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

/-- Associativity also holds when the three counting state spaces differ. -/
theorem counting_matrix_assoc {α β γ δ : Type*}
    {p : α → β → ℝ} {q : β → γ → ℝ} {r : γ → δ → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (hq : ∀ a, CountingProbability (q a))
    (hr : ∀ a, CountingProbability (r a)) (a : α) (b : δ) :
    (∑' c, (∑' d, p a d * q d c) * r c b) =
      ∑' d, p a d * (∑' c, q d c * r c b) := by
  have hrow (d : β) : Summable (fun c => p a d * q d c) :=
    (hq d).2.1.mul_left (p a d)
  have hsum (d : β) : (∑' c, p a d * q d c) = p a d := by
    rw [tsum_mul_left, (hq d).2.2, mul_one]
  have hpq : Summable (fun dc : β × γ => p a dc.1 * q dc.1 dc.2) :=
    (summable_prod_of_nonneg (fun dc : β × γ =>
      mul_nonneg ((hp a).1 dc.1) ((hq dc.1).1 dc.2))).2
      ⟨hrow, by simpa only [hsum] using (hp a).2.1⟩
  have hpqr : Summable (fun dc : β × γ => p a dc.1 * q dc.1 dc.2 * r dc.2 b) :=
    Summable.of_nonneg_of_le
      (fun dc => mul_nonneg (mul_nonneg ((hp a).1 _) ((hq _).1 _)) ((hr _).1 _))
      (fun dc => mul_le_of_le_one_right
        (mul_nonneg ((hp a).1 _) ((hq _).1 _)) (countingProbability_le_one (hr _) b)) hpq
  calc
    _ = ∑' c, ∑' d, p a d * q d c * r c b := by simp_rw [← tsum_mul_right]
    _ = ∑' d, ∑' c, p a d * q d c * r c b :=
      Summable.tsum_comm (f := fun d c => p a d * q d c * r c b) hpqr
    _ = _ := by simp_rw [mul_assoc, tsum_mul_left]

/-- A bounded nonnegative factor preserves product summability of densities. -/
theorem probability_product_summable {ι κ : Type*} {w : ι → ℝ} {v : κ → ℝ}
    (hw : CountingProbability w) (hv : CountingProbability v) {f : ι → κ → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (hf₁ : ∀ i j, f i j ≤ 1) :
    Summable (fun ij : ι × κ => w ij.1 * v ij.2 * f ij.1 ij.2) := by
  have hrow (i : ι) : Summable (fun j => w i * v j) := hv.2.1.mul_left (w i)
  have hsum (i : ι) : (∑' j, w i * v j) = w i := by
    rw [tsum_mul_left, hv.2.2, mul_one]
  have hp : Summable (fun ij : ι × κ => w ij.1 * v ij.2) :=
    (summable_prod_of_nonneg (fun ij : ι × κ => mul_nonneg (hw.1 ij.1) (hv.1 ij.2))).2
      ⟨hrow, by simpa only [hsum] using hw.2.1⟩
  exact Summable.of_nonneg_of_le
    (fun ij => mul_nonneg (mul_nonneg (hw.1 _) (hv.1 _)) (hf _ _))
    (fun ij => mul_le_of_le_one_right (mul_nonneg (hw.1 _) (hv.1 _)) (hf₁ _ _)) hp

theorem poisson_coeff_add (v w : ℝ) (n : ℕ) :
    (v + w) ^ n / (n.factorial : ℝ) =
      ∑ ij ∈ Finset.antidiagonal n,
        (v ^ ij.1 / (ij.1.factorial : ℝ)) * (w ^ ij.2 / (ij.2.factorial : ℝ)) := by
  rw [(Commute.all v w).add_pow', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have hc : (n.choose ij.1 : ℝ) * (ij.1.factorial : ℝ) * (ij.2.factorial : ℝ) =
      (n.factorial : ℝ) := by
    have hcNat := Nat.choose_mul_factorial_mul_factorial (show ij.1 ≤ n by omega)
    rw [show n - ij.1 = ij.2 by omega] at hcNat
    exact_mod_cast hcNat
  simp only [nsmul_eq_mul]
  have h₁ : (ij.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : (ij.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply (div_eq_iff hn).2
  rw [← hc]
  field_simp

theorem counting_mixture_comp_right {α ι : Type*} {q : α → α → ℝ}
    {w : ι → ℝ} {r : ι → α → α → ℝ}
    (hq : ∀ a, CountingProbability (q a)) (hw : CountingProbability w)
    (hr : ∀ i a, CountingProbability (r i a)) (a b : α) :
    (∑' c, q a c * (∑' i, w i * r i c b)) =
      ∑' i, w i * (∑' c, q a c * r i c b) := by
  have hs := probability_product_summable (hq a) hw
    (fun c i => (hr i c).1 b) (fun c i => countingProbability_le_one (hr i c) b)
  calc
    _ = ∑' c, ∑' i, q a c * w i * r i c b := by
      simp_rw [← tsum_mul_left, mul_assoc]
    _ = ∑' i, ∑' c, q a c * w i * r i c b :=
      (Summable.tsum_comm (f := fun (c : α) (i : ι) => q a c * w i * r i c b) hs).symm
    _ = _ := by simp_rw [mul_right_comm (q a _) (w _) _, tsum_mul_right, mul_comm]

theorem poissonEvolution_eq_tsum_weights {α : Type*} (c t : ℝ) (p : α → α → ℝ)
    (a b : α) :
    poissonEvolution c p t a b =
      ∑' n : ℕ, (Real.exp (-(c * t)) * ((c * t) ^ n / (n.factorial : ℝ))) *
        matrixPower p n a b := by
  rw [poissonEvolution, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [neg_mul]
  ring

/-- Composition of two Poisson mixtures is the joint mixture in both step counts. -/
theorem poissonEvolution_comp_counts {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (c s t : ℝ)
    (hs : 0 ≤ c * s) (ht : 0 ≤ c * t) (a b : α) :
    (∑' d, poissonEvolution c p s a d * poissonEvolution c p t d b) =
      ∑' n : ℕ, ∑' m : ℕ,
        (Real.exp (-(c * s)) * ((c * s) ^ n / (n.factorial : ℝ))) *
        (Real.exp (-(c * t)) * ((c * t) ^ m / (m.factorial : ℝ))) *
        matrixPower p (n + m) a b := by
  have hfirst := counting_matrix_assoc
    (p := fun _ : Unit => fun n : ℕ => Real.exp (-(c * s)) *
      ((c * s) ^ n / (n.factorial : ℝ)))
    (q := fun n => matrixPower p n a)
    (r := poissonEvolution c p t)
    (fun _ => poissonWeights_countingProbability (c * s) hs)
    (fun n => matrixPower_countingProbability hp n a)
    (poissonEvolution_countingProbability hp c t ht) () b
  simp only [← poissonEvolution_eq_tsum_weights] at hfirst
  rw [hfirst]
  apply tsum_congr
  intro n
  simp_rw [poissonEvolution_eq_tsum_weights]
  rw [counting_mixture_comp_right (matrixPower_countingProbability hp n)
    (poissonWeights_countingProbability (c * t) ht)
    (fun m => matrixPower_countingProbability hp m), ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [← matrixPower_add hp]
  ring

theorem tsum_prod_eq_tsum_antidiagonal {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, ∑' m : ℕ, f (n, m)) =
      ∑' k : ℕ, ∑ ij ∈ Finset.antidiagonal k, f ij := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  calc
    _ = ∑' ij : ℕ × ℕ, f ij := hf.tsum_prod.symm
    _ = ∑' p : Σ k : ℕ, ↥(Finset.antidiagonal k), f p.2 := (e.tsum_eq f).symm
    _ = ∑' k : ℕ, ∑' ij : ↥(Finset.antidiagonal k), f ij :=
      (e.summable_iff.mpr hf).tsum_sigma
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_attach (Finset.antidiagonal k) f

/-- Chapman--Kolmogorov for the actual convergent countable Poisson series. -/
theorem poissonEvolution_add {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (c s t : ℝ)
    (hs : 0 ≤ c * s) (ht : 0 ≤ c * t) (a b : α) :
    poissonEvolution c p (s + t) a b =
      ∑' d, poissonEvolution c p s a d * poissonEvolution c p t d b := by
  have hf := probability_product_summable
    (poissonWeights_countingProbability (c * s) hs)
    (poissonWeights_countingProbability (c * t) ht)
    (fun n m => (matrixPower_countingProbability hp (n + m) a).1 b)
    (fun n m => countingProbability_le_one (matrixPower_countingProbability hp (n + m) a) b)
  rw [poissonEvolution_comp_counts hp c s t hs ht, tsum_prod_eq_tsum_antidiagonal hf,
    poissonEvolution_eq_tsum_weights]
  apply tsum_congr
  intro k
  simp only [show c * (s + t) = c * s + c * t by ring, poisson_coeff_add]
  rw [neg_add, Real.exp_add, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [Finset.mem_antidiagonal.mp hij]
  ring

theorem poissonEvolution_stochasticSemigroup {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (c : ℝ) (hc : 0 ≤ c) :
    StochasticSemigroup (poissonEvolution c p) := by
  refine ⟨fun t ht a b => (poissonEvolution_countingProbability hp c t
    (mul_nonneg hc ht) a).1 b,
    fun t ht a => (poissonEvolution_countingProbability hp c t (mul_nonneg hc ht) a).2,
    poissonEvolution_zero c p, ?_⟩
  intro s t hs ht a b
  refine ⟨?_, poissonEvolution_add hp c s t (mul_nonneg hc hs) (mul_nonneg hc ht) a b⟩
  apply Summable.of_nonneg_of_le
    (fun d => mul_nonneg
      ((poissonEvolution_countingProbability hp c s (mul_nonneg hc hs) a).1 d)
      ((poissonEvolution_countingProbability hp c t (mul_nonneg hc ht) d).1 b))
    (fun d => mul_le_of_le_one_right
      ((poissonEvolution_countingProbability hp c s (mul_nonneg hc hs) a).1 d)
      (countingProbability_le_one
        (poissonEvolution_countingProbability hp c t (mul_nonneg hc ht) d) b))
    (poissonEvolution_countingProbability hp c s (mul_nonneg hc hs) a).2.1

theorem birth_stochasticSemigroup (E : Environment) : StochasticSemigroup (birth E) :=
  poissonEvolution_stochasticSemigroup (birthStep_countingProbability E) _
    (by linarith [upper_pos E])

theorem pushBlock_stochasticSemigroup (E : Environment) (N : ℕ) :
    StochasticSemigroup (pushBlock E N) :=
  poissonEvolution_stochasticSemigroup (discreteStep_countingProbability E N) _
    (clockBound_pos E N).le

end DetStructures
