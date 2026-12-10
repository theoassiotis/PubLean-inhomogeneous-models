module

public import InhomogeneousModels.LevelBirthArray
public import InhomogeneousModels.ScalarBirth

                                                                             
                                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels.LevelBirthArray

private theorem bounded_expSeries_summable (q : ℕ → ℝ) (hq : ∀ n, ‖q n‖ ≤ 1)
    (t : ℝ) : Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ) * q n) := by
  apply Summable.of_norm_bounded (NormedSpace.expSeries_div_summable ‖t‖)
  intro n
  rw [norm_mul, norm_div, norm_pow, norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (hq n)

                                                                            
                                                              
theorem poisson_hasDerivAt_forward {A : Type*} (P : A → A → ℝ)
    (hP : ∀ q, DetStructures.CountingProbability (P q)) (c : ℝ)
    (S : Finset A) (z : A) (hS : ∀ q, q ∉ S → P q z = 0)
    (t : ℝ) (x : A) :
    HasDerivAt (fun s => DetStructures.poissonEvolution c P s x z)
      (c * ((∑ q ∈ S, DetStructures.poissonEvolution c P t x q * P q z) -
        DetStructures.poissonEvolution c P t x z)) t := by
  let series (v : ℝ) (q : A) := ∑' n : ℕ, v ^ n / (n.factorial : ℝ) * DetStructures.matrixPower P n x q
  have hbound (q : A) (n : ℕ) : ‖DetStructures.matrixPower P n x q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((DetStructures.matrixPower_countingProbability hP n x).1 q)]
    exact DetStructures.countingProbability_le_one (DetStructures.matrixPower_countingProbability hP n x) q
  have hs (q : A) (v : ℝ) := bounded_expSeries_summable _ (hbound q) v
  have hshift (n : ℕ) : DetStructures.matrixPower P (n+1) x z =
      ∑ q ∈ S, DetStructures.matrixPower P n x q * P q z := by
    rw [DetStructures.matrixPower_add hP n 1]
    simp_rw [DetStructures.matrixPower_one]
    exact tsum_eq_sum (fun q hq => by rw [hS q hq, mul_zero])
  have hd := bounded_expSeries_hasDerivAt (fun n => DetStructures.matrixPower P n x z) (hbound z) (c*t)
  have hcoeff : (∑' n : ℕ, (c*t)^n / (n.factorial : ℝ) * DetStructures.matrixPower P (n+1) x z) =
      ∑ q ∈ S, series (c*t) q * P q z := by
    simp_rw [hshift, Finset.mul_sum, ← mul_assoc]
    rw [Summable.tsum_finsetSum (fun q _ => (hs q (c*t)).mul_right (P q z))]
    simp_rw [tsum_mul_right]
    rfl
  rw [hcoeff] at hd
  have h := ((((hasDerivAt_id t).const_mul (-c)).exp).mul
    (hd.comp t ((hasDerivAt_id t).const_mul c)))
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, id_eq, mul_one]
    change c * ((∑ q ∈ S, Real.exp (-c*t) * series (c*t) q * P q z) -
      Real.exp (-c*t) * series (c*t) z) = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    dsimp only [series]
    ring

/-- Every physical clock attempt only increases array coordinates. -/
theorem le_birthArray {N : ℕ} (x : Array N) (q : Slot N) : x.val ≤ (birthArray x q).val := by
  intro n i
  simp only [birthArray, birthUpdate]
  split_ifs <;> omega

/-- Incoming holding mass is supported on the finite coordinate order ideal. -/
theorem holding_zero_of_not_le (b : ℕ → Rates) {N : ℕ} (x z : Array N)
    (hxz : ¬ x.val ≤ z.val) : holding b x z = 0 := by
  have hne : x ≠ z := by rintro rfl; exact hxz le_rfl
  have hj (q : Slot N) : birthArray x q ≠ z := by
    intro he
    exact hxz (he ▸ le_birthArray x q)
  simp [holding, delta, hne, hj]

theorem predecessors_finite {N : ℕ} (z : Array N) :
    Set.Finite {q : Array N | q.val ≤ z.val} := by
  have hraw : Set.Finite {q : RawArray N | q ≤ z.val} := by
    convert (Set.Finite.pi fun n : Fin N =>
      Set.Finite.pi fun i : Fin (n.val+1) => Set.finite_Iic (z.val n i)) using 1
    ext q
    simp [Set.mem_pi, Pi.le_def]
  exact Set.Finite.preimage (fun _ _ _ _ h => Subtype.val_injective h) hraw

                                                                                        
def predecessors {N : ℕ} (z : Array N) : Finset (Array N) := (predecessors_finite z).toFinset

@[simp] theorem mem_predecessors {N : ℕ} (q z : Array N) :
    q ∈ predecessors z ↔ q.val ≤ z.val := Set.Finite.mem_toFinset _

                                                                             
                                                             
theorem birth_hasDerivAt_forward (b : ℕ → Rates) {N : ℕ} (t : ℝ) (x z : Array N) :
    HasDerivAt (fun s => birth b s x z)
      (∑ q ∈ predecessors z, birth b t x q * generator b q z) t := by
  have h := poisson_hasDerivAt_forward (holding b) (holding_countingProbability b)
    (clock b N) (predecessors z) z
    (fun q hq => holding_zero_of_not_le b q z (by simpa using hq)) t x
  have hdelta : (∑ q ∈ predecessors z, birth b t x q * delta q z) = birth b t x z := by
    rw [Finset.sum_eq_single z]
    · simp [delta]
    · intro q _ hq; simp [delta, hq]
    · simp
  have he : (∑ q ∈ predecessors z, birth b t x q * generator b q z) =
      clock b N * ((∑ q ∈ predecessors z, birth b t x q * holding b q z) - birth b t x z) := by
    simp_rw [← holding_generator, mul_sub, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (birth b t x _) (clock b N), ← Finset.mul_sum]
    rw [hdelta]
  rw [he]
  simpa only [birth, uniformized_eq_countingPoisson] using h

                                                                         
theorem generator_zero_of_not_le (b : ℕ → Rates) {N : ℕ} (q z : Array N)
    (hq : ¬ q.val ≤ z.val) : generator b q z = 0 := by
  rw [← holding_generator, holding_zero_of_not_le b q z hq]
  have hne : q ≠ z := by rintro rfl; exact hq le_rfl
  simp [delta, hne]

end InhomogeneousModels.LevelBirthArray
