module

public import InhomogeneousModels.LevelGibbsEvolution
public import InhomogeneousModels.LevelBirthArray
public import InhomogeneousModels.ScalarBirth
public import InhomogeneousModels.LevelBirthForwardUniqueness
public import DetStructures.Multilevel.ArrayTruncation

/-! A generator intertwining determines a stochastic embedded row chain and
lifts to the actual level-dependent push-block birth semigroup. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels.LevelBirthGibbsEvolution

/-- The row one-attempt kernel at the same clock as the array process. -/
def rowHolding {B : Type*} (c : ℝ) (G : B → B → ℝ) (y w : B) : ℝ :=
  DetStructures.delta y w + G y w / c

/-- Rearranging the actual generator link gives the embedded-step link. -/
theorem holding_link {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P : A → A → ℝ) (G : A → A → ℝ) (U : B → B → ℝ)
    (c : ℝ) (hc : c ≠ 0)
    (hgen : ∀ q z, c * (P q z - DetStructures.delta q z) = G q z)
    (hlink : ∀ y z, HasSum (fun q => L y q * G q z) (U y (π z) * L (π z) z))
    (y : B) (z : A) :
    HasSum (fun q => L y q * P q z) (rowHolding c U y (π z) * L (π z) z) := by
  have h := (LevelGibbsEvolution.delta_link π L hsupport y z).add ((hlink y z).div_const c)
  convert h using 1
  · funext q
    rw [← hgen]
    field_simp
    ring
  · unfold rowHolding
    ring

/-- Positivity and normalization of the row embedded chain follow from the
normalized supported fibre and the actual array holding probability. -/
theorem rowHolding_countingProbability {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P : A → A → ℝ) (hP : ∀ z, DetStructures.CountingProbability (P z))
    (G : A → A → ℝ) (U : B → B → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hgen : ∀ q z, c * (P q z - DetStructures.delta q z) = G q z)
    (hlink : ∀ y z, HasSum (fun q => L y q * G q z) (U y (π z) * L (π z) z))
    (y : B) : DetStructures.CountingProbability (rowHolding c U y) :=
  LevelGibbsEvolution.row_countingProbability π L hL hsupport P hP (rowHolding c U)
    (holding_link π L hsupport P G U c hc hgen hlink) y

/-- A genuine stochastic link passes through the common Poisson mixture. -/
theorem poisson_link {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P : A → A → ℝ) (hP : ∀ z, DetStructures.CountingProbability (P z))
    (U : B → B → ℝ)
    (hlink : ∀ y z, HasSum (fun q => L y q * P q z) (U y (π z) * L (π z) z))
    (c t : ℝ) (hct : 0 ≤ c * t) (y : B) (z : A) :
    HasSum (fun q => L y q * DetStructures.poissonEvolution c P t q z)
      (DetStructures.poissonEvolution c U t y (π z) * L (π z) z) := by
  have hB := DetStructures.poissonEvolution_countingProbability hP c t hct
  have hs : Summable (fun q => L y q * DetStructures.poissonEvolution c P t q z) :=
    (hL y).2.1.of_nonneg_of_le
      (fun q => mul_nonneg ((hL y).1 q) ((hB q).1 z))
      (fun q => mul_le_of_le_one_right ((hL y).1 q) (DetStructures.countingProbability_le_one (hB q) z))
  apply hs.hasSum_iff.mpr
  let w (n : ℕ) := Real.exp (-(c * t)) * ((c * t) ^ n / (n.factorial : ℝ))
  have hw : DetStructures.CountingProbability w := DetStructures.poissonWeights_countingProbability _ hct
  have hprod := DetStructures.probability_product_summable (hL y) hw
    (fun q n => (DetStructures.matrixPower_countingProbability hP n q).1 z)
    (fun q n => DetStructures.countingProbability_le_one
      (DetStructures.matrixPower_countingProbability hP n q) z)
  calc
    _ = ∑' q, ∑' n : ℕ, L y q * w n * DetStructures.matrixPower P n q z := by
      simp_rw [DetStructures.poissonEvolution_eq_tsum_weights, ← tsum_mul_left, mul_assoc]
      apply tsum_congr
      intro q
      apply tsum_congr
      intro n
      dsimp [w]
      ring
    _ = ∑' n : ℕ, ∑' q, L y q * w n * DetStructures.matrixPower P n q z :=
      (Summable.tsum_comm (f := fun q n => L y q * w n * DetStructures.matrixPower P n q z) hprod).symm
    _ = ∑' n : ℕ, w n * (DetStructures.matrixPower U n y (π z) * L (π z) z) := by
      apply tsum_congr
      intro n
      simp_rw [mul_right_comm (L y _) (w n) _, tsum_mul_right,
        (LevelGibbsEvolution.power_link π L hL hsupport P hP U hlink n y z).tsum_eq]
      ring
    _ = _ := by
      simp_rw [← mul_assoc, tsum_mul_right]
      rw [DetStructures.poissonEvolution_eq_tsum_weights]

/-- Specialization to the actual legal level-dependent birth array semigroup.
The only dynamics premise is its generator intertwining. -/
theorem birth_link (a : Rates) (b : ℕ → Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (U : W (n + 1) → W (n + 1) → ℝ)
    (hlink : ∀ y z, HasSum (fun q => levelGibbsFibre a u y q * LevelBirthArray.generator b q z)
      (U y (topRow z) * levelGibbsFibre a u (topRow z) z))
    (t : ℝ) (ht : 0 ≤ t) (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => levelGibbsFibre a u y q * LevelBirthArray.birth b t q z)
      (DetStructures.poissonEvolution (LevelBirthArray.clock b (n + 1))
        (rowHolding (LevelBirthArray.clock b (n + 1)) U) t y (topRow z) *
          levelGibbsFibre a u (topRow z) z) := by
  have hgen (q z : Array (n + 1)) :
      LevelBirthArray.clock b (n + 1) * (LevelBirthArray.holding b q z - DetStructures.delta q z) =
        LevelBirthArray.generator b q z := by
    have h := LevelBirthArray.holding_generator b q z
    have hd : DetStructures.delta q z = (delta q z : ℝ) := by
      by_cases he : q = z <;> simp [DetStructures.delta, delta, he]
    rw [hd]
    exact h
  have hstep := holding_link topRow (levelGibbsFibre a u) (levelGibbsFibre_support a u)
    (LevelBirthArray.holding b) (LevelBirthArray.generator b) U _
    (LevelBirthArray.clock_pos b (n + 1)).ne' hgen hlink
  simpa only [LevelBirthArray.birth, uniformized_eq_countingPoisson] using
    poisson_link topRow (levelGibbsFibre a u) (levelGibbsFibre_countingProbability a hu)
      (levelGibbsFibre_support a u) (LevelBirthArray.holding b) (LevelBirthArray.holding_countingProbability b)
      _ hstep _ t (mul_nonneg (LevelBirthArray.clock_pos b _).le ht) y z

/-- Fixed-top fibres are finitely supported for geometric reasons, independently
of the deformation parameters. -/
theorem levelGibbsFibre_finiteSupport (a : Rates) {n : ℕ} (u : Fin (n+1) → ℝ)
    (y : W (n+1)) : (Function.support (levelGibbsFibre a u y)).Finite := by
  let M := y.val (Fin.last n) + 1
  have hraw : Set.Finite {q : RawArray (n+1) | ∀ r i, q r i < M} := by
    convert (Set.Finite.pi fun r : Fin (n+1) =>
      Set.Finite.pi fun _i : Fin (r.val+1) => Set.finite_Iio M) using 1
    ext q
    simp
  have harray : Set.Finite {q : Array (n+1) | ∀ r i, q.val r i < M} :=
    Set.Finite.preimage (fun _ _ _ _ h => Subtype.val_injective h) hraw
  apply harray.subset
  intro z hz
  have he : topRow z = y := by
    by_contra hn
    exact hz (levelGibbsFibre_support a u y z hn)
  have hb := DetStructures.Multilevel.admissible_bounded_of_top (toDetState z.val)
    (toDetState_admissible z.property) (B := M) (fun j => by
      rw [toDetState_top, he]
      exact lt_of_le_of_lt (y.property.monotone (Fin.le_last j)) (Nat.lt_succ_self _))
  intro r i
  have h := hb r (detClockIndex ⟨r,i⟩)
  simpa [toDetState, detClockIndex, i.isLt] using h

                                                                          
                    
theorem finite_mixture_hasDerivAt_forward (b : ℕ → Rates) {N : ℕ}
    (S : Finset (Array N)) (w : Array N → ℝ) (t : ℝ) (z : Array N) :
    HasDerivAt (fun s => ∑ q ∈ S, w q * LevelBirthArray.birth b s q z)
      (∑ r ∈ LevelBirthArray.predecessors z,
        (∑ q ∈ S, w q * LevelBirthArray.birth b t q r) * LevelBirthArray.generator b r z) t := by
  have h := HasDerivAt.sum (u := S) (fun q _ =>
    (LevelBirthArray.birth_hasDerivAt_forward b t q z).const_mul (w q))
  convert h using 1
  · simp only [Finset.sum_fn]
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro r hr
    ring

/-- The actual evolved fixed-top fibre satisfies the finite forward system. -/
theorem fibre_mixture_hasDerivAt_forward (a : Rates) (b : ℕ → Rates) {n : ℕ}
    (u : Fin (n+1) → ℝ) (y : W (n+1)) (t : ℝ) (z : Array (n+1)) :
    HasDerivAt (fun s => ∑' q, levelGibbsFibre a u y q * LevelBirthArray.birth b s q z)
      (∑ r ∈ LevelBirthArray.predecessors z,
        (∑' q, levelGibbsFibre a u y q * LevelBirthArray.birth b t q r) *
          LevelBirthArray.generator b r z) t := by
  let S := (levelGibbsFibre_finiteSupport a u y).toFinset
  have he (s : ℝ) (r : Array (n+1)) :
      (∑' q, levelGibbsFibre a u y q * LevelBirthArray.birth b s q r) =
        ∑ q ∈ S, levelGibbsFibre a u y q * LevelBirthArray.birth b s q r := by
    apply tsum_eq_sum
    intro q hq
    have hz : levelGibbsFibre a u y q = 0 := by
      simpa [S, Function.mem_support] using hq
    rw [hz, zero_mul]
  simpa only [he] using finite_mixture_hasDerivAt_forward b S (levelGibbsFibre a u y) t z

/-- Uniqueness identifies any proposed row formula whose linked density
satisfies the actual finite forward equation and delta initial condition.
Neither stochasticity nor positivity of that formula is assumed. -/
theorem birth_link_of_density_forward (a : Rates) (b : ℕ → Rates) {n : ℕ}
    (u : Fin (n+1) → ℝ) (B : ℝ → W (n+1) → W (n+1) → ℝ)
    (hzero : ∀ y w, B 0 y w = DetStructures.delta y w)
    (hforward : ∀ t, 0 ≤ t → ∀ y z, HasDerivAt
      (fun s => B s y (topRow z) * levelGibbsFibre a u (topRow z) z)
      (∑ q ∈ LevelBirthArray.predecessors z,
        B t y (topRow q) * levelGibbsFibre a u (topRow q) q * LevelBirthArray.generator b q z) t)
    (t : ℝ) (ht : 0 ≤ t) (y : W (n+1)) (z : Array (n+1)) :
    HasSum (fun q => levelGibbsFibre a u y q * LevelBirthArray.birth b t q z)
      (B t y (topRow z) * levelGibbsFibre a u (topRow z) z) := by
  have hs : Summable (fun q => levelGibbsFibre a u y q * LevelBirthArray.birth b t q z) := by
    apply summable_of_ne_finset_zero (s := (levelGibbsFibre_finiteSupport a u y).toFinset)
    intro q hq
    have hz : levelGibbsFibre a u y q = 0 := by
      simpa [Function.mem_support] using hq
    rw [hz, zero_mul]
  apply hs.hasSum_iff.mpr
  apply LevelBirthArray.forward_unique b
    (fun s z => ∑' q, levelGibbsFibre a u y q * LevelBirthArray.birth b s q z)
    (fun s z => B s y (topRow z) * levelGibbsFibre a u (topRow z) z)
    (fun s _ z => fibre_mixture_hasDerivAt_forward a b u y s z)
    (fun s hs z => hforward s hs y z) ?_ t ht z
  intro z
  simp_rw [LevelBirthArray.birth_zero]
  have hd := LevelGibbsEvolution.delta_link topRow (levelGibbsFibre a u)
    (levelGibbsFibre_support a u) y z
  have he (q : Array (n+1)) : (delta q z : ℝ) = DetStructures.delta q z := by
    by_cases hq : q = z <;> simp [delta, DetStructures.delta, hq]
  simpa only [he, hzero] using hd.tsum_eq

theorem rowPredecessors_finite {n : ℕ} (w : W n) :
    Set.Finite {v : W n | v.val ≤ w.val} := by
  have hraw : Set.Finite {q : Fin n → ℕ | q ≤ w.val} := by
    convert (Set.Finite.pi fun i : Fin n => Set.finite_Iic (w.val i)) using 1
    ext q
    simp [Pi.le_def]
  exact Set.Finite.preimage (fun _ _ _ _ h => Subtype.val_injective h) hraw

                                                            
def rowPredecessors {n : ℕ} (w : W n) : Finset (W n) := (rowPredecessors_finite w).toFinset

@[simp] theorem mem_rowPredecessors {n : ℕ} (v w : W n) :
    v ∈ rowPredecessors w ↔ v.val ≤ w.val := Set.Finite.mem_toFinset _

                                                                          
                                                             
theorem density_hasDerivAt_forward_of_row (a : Rates) (b : ℕ → Rates) {n : ℕ}
    (u : Fin (n+1) → ℝ) (U : W (n+1) → W (n+1) → ℝ)
    (hgen : ∀ y z, HasSum (fun q => levelGibbsFibre a u y q * LevelBirthArray.generator b q z)
      (U y (topRow z) * levelGibbsFibre a u (topRow z) z))
    (B : ℝ → W (n+1) → W (n+1) → ℝ)
    (hforward : ∀ t, 0 ≤ t → ∀ y w, HasDerivAt (fun s => B s y w)
      (∑ v ∈ rowPredecessors w, B t y v * U v w) t)
    (t : ℝ) (ht : 0 ≤ t) (y : W (n+1)) (z : Array (n+1)) :
    HasDerivAt (fun s => B s y (topRow z) * levelGibbsFibre a u (topRow z) z)
      (∑ q ∈ LevelBirthArray.predecessors z,
        B t y (topRow q) * levelGibbsFibre a u (topRow q) q * LevelBirthArray.generator b q z) t := by
  have hcol (v : W (n+1)) :
      (∑ q ∈ LevelBirthArray.predecessors z, levelGibbsFibre a u v q * LevelBirthArray.generator b q z) =
        U v (topRow z) * levelGibbsFibre a u (topRow z) z := by
    rw [← (hgen v z).tsum_eq]
    symm
    apply tsum_eq_sum
    intro q hq
    rw [LevelBirthArray.generator_zero_of_not_le b q z (by simpa using hq), mul_zero]
  have hcollapse (q : Array (n+1)) (hq : q ∈ LevelBirthArray.predecessors z) :
      (∑ v ∈ rowPredecessors (topRow z), B t y v * levelGibbsFibre a u v q) =
        B t y (topRow q) * levelGibbsFibre a u (topRow q) q := by
    apply Finset.sum_eq_single (topRow q)
    · intro v hv hne
      rw [levelGibbsFibre_support a u v q (Ne.symm hne), mul_zero]
    · intro hn
      exact False.elim (hn ((mem_rowPredecessors _ _).2
        ((LevelBirthArray.mem_predecessors q z).1 hq (Fin.last n))))
  convert (hforward t ht y (topRow z)).mul_const (levelGibbsFibre a u (topRow z) z) using 1
  symm
  calc
    _ = ∑ v ∈ rowPredecessors (topRow z), B t y v *
        (U v (topRow z) * levelGibbsFibre a u (topRow z) z) := by
      simp_rw [Finset.sum_mul, mul_assoc]
    _ = ∑ v ∈ rowPredecessors (topRow z), B t y v *
        (∑ q ∈ LevelBirthArray.predecessors z,
          levelGibbsFibre a u v q * LevelBirthArray.generator b q z) := by
      simp_rw [hcol]
    _ = ∑ q ∈ LevelBirthArray.predecessors z,
        (∑ v ∈ rowPredecessors (topRow z), B t y v * levelGibbsFibre a u v q) *
          LevelBirthArray.generator b q z := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := Finset.sum_congr rfl (fun q hq => by rw [hcollapse q hq])

/-- A candidate row semigroup is identified with the actual birth-array
projection from its generator forward equation and initial delta alone. -/
theorem birth_link_of_row_forward (a : Rates) (b : ℕ → Rates) {n : ℕ}
    (u : Fin (n+1) → ℝ) (U : W (n+1) → W (n+1) → ℝ)
    (hgen : ∀ y z, HasSum (fun q => levelGibbsFibre a u y q * LevelBirthArray.generator b q z)
      (U y (topRow z) * levelGibbsFibre a u (topRow z) z))
    (B : ℝ → W (n+1) → W (n+1) → ℝ)
    (hzero : ∀ y w, B 0 y w = DetStructures.delta y w)
    (hforward : ∀ t, 0 ≤ t → ∀ y w, HasDerivAt (fun s => B s y w)
      (∑ v ∈ rowPredecessors w, B t y v * U v w) t)
    (t : ℝ) (ht : 0 ≤ t) (y : W (n+1)) (z : Array (n+1)) :
    HasSum (fun q => levelGibbsFibre a u y q * LevelBirthArray.birth b t q z)
      (B t y (topRow z) * levelGibbsFibre a u (topRow z) z) :=
  birth_link_of_density_forward a b u B hzero
    (density_hasDerivAt_forward_of_row a b u U hgen B hforward) t ht y z

end InhomogeneousModels.LevelBirthGibbsEvolution
