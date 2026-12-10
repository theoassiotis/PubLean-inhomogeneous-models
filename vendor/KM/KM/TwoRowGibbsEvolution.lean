module

public import KM.TwoRowGibbsGenerator
public import KM.GibbsPacked

/-! Actual packed depth-two Gibbs evolution from the proved alternating
generator transfer, countable Tonelli powers and common-clock Poisson flow. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
namespace KM.TwoRowGibbsEvolution
open DiscreteDuality.Extended
open TwoRowGibbsGenerator GibbsEvolution

theorem power_intertwining {α β : Type*} (p : α → α → ℝ≥0∞)
    (q : β → β → ℝ≥0∞) (K : α → β → ℝ≥0∞)
    (h : comp p K = comp K q) (n : ℕ) :
    comp (power p n) K = comp K (power q n) := by
  induction n with
  | zero =>
    funext x y
    simp [comp, power, ite_mul, mul_ite]
  | succ n ih =>
    calc
      comp (power p (n + 1)) K = comp p (comp (power p n) K) := by
        rw [power, comp_assoc]
      _ = comp p (comp K (power q n)) := by rw [ih]
      _ = comp (comp p K) (power q n) := (comp_assoc _ _ _).symm
      _ = comp (comp K q) (power q n) := by rw [h]
      _ = comp K (power q (n + 1)) := by rw [comp_assoc]; rfl

theorem mixture_intertwining {ι α β : Type*} (v : ι → ℝ≥0∞)
    (p : ι → α → α → ℝ≥0∞) (q : ι → β → β → ℝ≥0∞)
    (K : α → β → ℝ≥0∞) (h : ∀ i, comp (p i) K = comp K (q i)) :
    comp (fun x y => ∑' i, v i * p i x y) K =
      comp K (fun x y => ∑' i, v i * q i x y) := by
  funext x y
  simp only [comp, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  change (∑' i, v i * comp (p i) K x y) = _
  simp_rw [h]
  simp only [comp, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro z
  apply tsum_congr
  intro i
  ac_rfl

theorem ofReal_poissonEvolution_mixture {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (c t : ℝ) (hct : 0 ≤ c * t)
    (x y : α) :
    ENNReal.ofReal (DetStructures.poissonEvolution c p t x y) =
      ∑' n, ENNReal.ofReal ((Real.exp (-(c * t)) * ((c * t) ^ n / (n.factorial : ℝ)))) *
        power (fun x y => ENNReal.ofReal (p x y)) n x y := by
  rw [DetStructures.poissonEvolution_eq_tsum_weights,
    DiscreteDuality.ofReal_weighted_tsum
      (DetStructures.poissonWeights_countingProbability (c * t) hct)
      (fun n => (DetStructures.matrixPower_countingProbability hp n x).1 y)
      (fun n => DetStructures.countingProbability_le_one
        (DetStructures.matrixPower_countingProbability hp n x) y)]
  simp_rw [DiscreteDuality.ofReal_matrixPower hp]

theorem poisson_intertwining {α β : Type*} {p : α → α → ℝ} {q : β → β → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (hq : ∀ x, DetStructures.CountingProbability (q x))
    (K : α → β → ℝ≥0∞)
    (h : comp (fun x y => ENNReal.ofReal (p x y)) K =
      comp K (fun x y => ENNReal.ofReal (q x y)))
    (c t : ℝ) (hct : 0 ≤ c * t) :
    comp (fun x y => ENNReal.ofReal (DetStructures.poissonEvolution c p t x y)) K =
      comp K (fun x y => ENNReal.ofReal (DetStructures.poissonEvolution c q t x y)) := by
  simp_rw [ofReal_poissonEvolution_mixture hp c t hct,
    ofReal_poissonEvolution_mixture hq c t hct]
  exact mixture_intertwining _ _ _ _ (fun n => power_intertwining _ _ _ h n)


theorem weighted_holding_fibre (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) :
    (∑ u ∈ Finset.range (y + 1), weight E.rates u *
      BoundedAlternating.holding E (twoRowState u y) b) =
      E.rates.death ((y : ℤ) + 1) / BoundedAlternating.clock E 2 *
          fibre E.rates (y + 1) (fun a => DetStructures.delta a b) +
        E.rates.birth y / BoundedAlternating.clock E 2 *
          (∑ u ∈ Finset.range y, weight E.rates u *
            DetStructures.delta (twoRowState u (y - 1)) b) +
        (1 - (E.rates.death ((y : ℤ) + 1) + E.rates.birth y) /
          BoundedAlternating.clock E 2) * fibre E.rates y (fun a => DetStructures.delta a b) := by
  have h := weighted_generator_fibre E y b
  simp_rw [BoundedAlternating.generator_eq_holding] at h
  have hs : (∑ u ∈ Finset.range (y + 1), weight E.rates u *
      (BoundedAlternating.clock E 2 * (BoundedAlternating.holding E (twoRowState u y) b -
        DetStructures.delta (twoRowState u y) b))) =
      BoundedAlternating.clock E 2 *
        ((∑ u ∈ Finset.range (y + 1), weight E.rates u *
          BoundedAlternating.holding E (twoRowState u y) b) -
            fibre E.rates y (fun a => DetStructures.delta a b)) := by
    unfold fibre
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    ring
  rw [hs] at h
  have hc := (BoundedAlternating.clock_pos E 2).ne'
  field_simp [hc]
  nlinarith only [h]


theorem clock_le_arrayClock (E : BoundedPaths.Environment) :
    E.clock ≤ BoundedAlternating.clock E 2 := by
  unfold BoundedAlternating.clock
  nlinarith [show (0 : ℝ) ≤ Fintype.card (Clock 2) from Nat.cast_nonneg _ , E.clock_pos]

/-- Same actual rates, with the joint array's numerical uniformizing clock. -/
def commonEnvironment (E : BoundedPaths.Environment) : BoundedPaths.Environment where
  rates := E.rates
  halfLine := E.halfLine
  positive := E.positive
  clock := BoundedAlternating.clock E 2
  clock_pos := BoundedAlternating.clock_pos E 2
  original_bound n := (E.original_bound n).trans (clock_le_arrayClock E)
  dual_bound n := (E.dual_bound n).trans (clock_le_arrayClock E)

/-- Rectangular unnormalized Gibbs link, with zero cemetery fibre. -/
def fibreMass (E : BoundedPaths.Environment) : BoundedPaths.State → State 2 → ℝ≥0∞
  | none, _ => 0
  | some y, b => ENNReal.ofReal (fibre E.rates y (fun a => DetStructures.delta a b))

def lowerFibre (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) : ℝ :=
  ∑ u ∈ Finset.range y, weight E.rates u * DetStructures.delta (twoRowState u (y - 1)) b

theorem fibre_nonneg (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) :
    0 ≤ fibre E.rates y (fun a => DetStructures.delta a b) := by
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (E.positive.weight_pos (Or.inr (Int.natCast_nonneg u))).le
    (DetStructures.delta_nonneg _ _)

theorem lowerFibre_nonneg (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) :
    0 ≤ lowerFibre E y b := by
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (E.positive.weight_pos (Or.inr (Int.natCast_nonneg u))).le
    (DetStructures.delta_nonneg _ _)

@[simp] theorem fibreMass_down (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) :
    fibreMass E (BoundedPaths.down y) b = ENNReal.ofReal (lowerFibre E y b) := by
  cases y with
  | zero => simp [fibreMass, BoundedPaths.down, lowerFibre]
  | succ y => simp [fibreMass, BoundedPaths.down, lowerFibre, fibre]

private theorem ofReal_delta {α : Type*} (a b : α) :
    ENNReal.ofReal (DetStructures.delta a b) = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [DetStructures.delta, h]

theorem fibreMass_sum (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) :
    fibreMass E (some y) b =
      ∑ u ∈ Finset.range (y + 1), ENNReal.ofReal (weight E.rates u) *
        (if twoRowState u y = b then 1 else 0) := by
  change ENNReal.ofReal (∑ u ∈ Finset.range (y + 1), weight E.rates u *
    DetStructures.delta (twoRowState u y) b) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun u hu => mul_nonneg
    (E.positive.weight_pos (Or.inr (Int.natCast_nonneg u))).le
      (DetStructures.delta_nonneg _ _))]
  apply Finset.sum_congr rfl
  intro u hu
  rw [ENNReal.ofReal_mul (E.positive.weight_pos (Or.inr (Int.natCast_nonneg u))).le,
    ofReal_delta]
  split_ifs <;> rfl

/-- Finite atoms make the joint side of the rectangular product literal. -/
theorem fibreMass_comp (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) :
    comp (fibreMass E) (fun a b => ENNReal.ofReal (BoundedAlternating.holding E a b))
      (some y) b =
      ENNReal.ofReal (∑ u ∈ Finset.range (y + 1), weight E.rates u *
        BoundedAlternating.holding E (twoRowState u y) b) := by
  simp only [comp, fibreMass_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun u hu => mul_nonneg
    (E.positive.weight_pos (Or.inr (Int.natCast_nonneg u))).le
      (BoundedAlternating.holding_nonneg E _ _))]
  apply Finset.sum_congr rfl
  intro u hu
  rw [ENNReal.ofReal_mul (E.positive.weight_pos (Or.inr (Int.natCast_nonneg u))).le]
  simp [mul_ite, ite_mul]

private theorem ofReal_atom (x z : BoundedPaths.State) (r : ℝ) :
    ENNReal.ofReal (BoundedPaths.atom x r z) =
      ENNReal.ofReal r * (if x = z then 1 else 0) := by
  by_cases h : x = z <;> simp [BoundedPaths.atom, h, eq_comm]

/-- Exact action of the actual one-particle holding row on any nonnegative
rectangular kernel, with the cemetery edge retained. -/
theorem holding_comp (F : BoundedPaths.Environment) (dual : Bool)
    (K : BoundedPaths.State → State 2 → ℝ≥0∞) (y : ℕ) (b : State 2) :
    comp (fun x z => ENNReal.ofReal (BoundedPaths.holding F dual x z)) K (some y) b =
      ENNReal.ofReal (BoundedPaths.birthRate F dual y / F.clock) * K (some (y + 1)) b +
        ENNReal.ofReal (BoundedPaths.deathRate F dual y / F.clock) * K (BoundedPaths.down y) b +
        ENNReal.ofReal (1 - (BoundedPaths.birthRate F dual y +
          BoundedPaths.deathRate F dual y) / F.clock) * K (some y) b := by
  have hb : 0 ≤ BoundedPaths.birthRate F dual y / F.clock :=
    div_nonneg (BoundedPaths.birthRate_nonneg F dual y) F.clock_pos.le
  have hd : 0 ≤ BoundedPaths.deathRate F dual y / F.clock :=
    div_nonneg (BoundedPaths.deathRate_nonneg F dual y) F.clock_pos.le
  have hh : 0 ≤ 1 - (BoundedPaths.birthRate F dual y + BoundedPaths.deathRate F dual y) /
      F.clock := sub_nonneg.mpr ((div_le_one F.clock_pos).mpr (BoundedPaths.totalRate_le F dual y))
  simp only [comp, BoundedPaths.holding]
  simp_rw [ENNReal.ofReal_add
    (add_nonneg (BoundedPaths.atom_nonneg _ hb _) (BoundedPaths.atom_nonneg _ hd _))
      (BoundedPaths.atom_nonneg _ hh _),
    ENNReal.ofReal_add (BoundedPaths.atom_nonneg _ hb _) (BoundedPaths.atom_nonneg _ hd _),
    ofReal_atom, add_mul, ENNReal.tsum_add]
  simp [mul_ite, ite_mul]

/-- The supplied actual generator identity gives the actual common-clock
holding identity; all rectangular sums are the finite Gibbs atoms. -/
theorem source_comp_fibre (E : BoundedPaths.Environment) (y : ℕ) (b : State 2) :
    comp (fun x z => ENNReal.ofReal (BoundedPaths.holding (commonEnvironment E) true x z))
      (fibreMass E) (some y) b =
      ENNReal.ofReal (∑ u ∈ Finset.range (y + 1), weight E.rates u *
        BoundedAlternating.holding E (twoRowState u y) b) := by
  rw [holding_comp, fibreMass_down]
  change ENNReal.ofReal (E.rates.death ((y : ℤ) + 1) / BoundedAlternating.clock E 2) *
      ENNReal.ofReal (fibre E.rates (y + 1) (fun a => DetStructures.delta a b)) +
    ENNReal.ofReal (E.rates.birth y / BoundedAlternating.clock E 2) *
      ENNReal.ofReal (lowerFibre E y b) +
    ENNReal.ofReal (1 - (E.rates.death ((y : ℤ) + 1) + E.rates.birth y) /
      BoundedAlternating.clock E 2) *
      ENNReal.ofReal (fibre E.rates y (fun a => DetStructures.delta a b)) = _
  have hb : 0 ≤ E.rates.death ((y : ℤ) + 1) / BoundedAlternating.clock E 2 :=
    div_nonneg (BoundedPaths.original_death_succ_pos E y).le (BoundedAlternating.clock_pos E 2).le
  have hd : 0 ≤ E.rates.birth y / BoundedAlternating.clock E 2 :=
    div_nonneg (BoundedPaths.original_birth_pos E y).le (BoundedAlternating.clock_pos E 2).le
  have hh : 0 ≤ 1 - (E.rates.death ((y : ℤ) + 1) + E.rates.birth y) /
      BoundedAlternating.clock E 2 := sub_nonneg.mpr
    ((div_le_one (BoundedAlternating.clock_pos E 2)).mpr
      ((E.dual_bound y).trans (clock_le_arrayClock E)))
  rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul hh,
    ← ENNReal.ofReal_add (mul_nonneg hb (fibre_nonneg E (y + 1) b))
      (mul_nonneg hd (lowerFibre_nonneg E y b)),
    ← ENNReal.ofReal_add
      (add_nonneg (mul_nonneg hb (fibre_nonneg E (y + 1) b))
        (mul_nonneg hd (lowerFibre_nonneg E y b)))
      (mul_nonneg hh (fibre_nonneg E y b))]
  exact congrArg ENNReal.ofReal (weighted_holding_fibre E y b).symm

/-- The actual rectangular one-step intertwining, fully discharged for
both live sites and the absorbing killed cemetery. -/
theorem holding_intertwining (E : BoundedPaths.Environment) :
    comp (fun x z => ENNReal.ofReal (BoundedPaths.holding (commonEnvironment E) true x z))
      (fibreMass E) =
    comp (fibreMass E) (fun a b => ENNReal.ofReal (BoundedAlternating.holding E a b)) := by
  funext x b
  cases x with
  | none =>
    change (∑' z, ENNReal.ofReal (BoundedPaths.holding (commonEnvironment E) true none z) *
      fibreMass E z b) = ∑' a, (0 : ℝ≥0∞) * _
    rw [tsum_eq_single none (fun z hz => by simp [BoundedPaths.holding_none, hz])]
    simp [fibreMass]
  | some y => rw [source_comp_fibre, fibreMass_comp]

/-- The actual array and one-particle Poisson kernels intertwine the finite
unnormalized Gibbs fibres at every nonnegative real time. -/
theorem kernel_intertwining (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) :
    comp (fun x z => ENNReal.ofReal (BoundedPaths.kernel (commonEnvironment E) true t x z))
      (fibreMass E) =
    comp (fibreMass E) (fun a b => ENNReal.ofReal (BoundedAlternating.kernel E 2 t a b)) :=
  poisson_intertwining (BoundedPaths.holding_countingProbability (commonEnvironment E) true)
    (BoundedAlternating.holding_countingProbability E) (fibreMass E) (holding_intertwining E)
    (BoundedAlternating.clock E 2) t (mul_nonneg (BoundedAlternating.clock_pos E 2).le ht)

@[simp] theorem fibreMass_zero (E : BoundedPaths.Environment) (b : State 2) :
    fibreMass E (some 0) b = if packed 2 = b then 1 else 0 := by
  simp only [fibreMass, fibre, Finset.sum_range_succ, zero_add, weight,
    Finset.range_zero, twoRowState_packed]
  split_ifs <;> simp [DetStructures.delta, *]

@[simp] theorem fibreMass_twoRow (E : BoundedPaths.Environment) (y z w : ℕ) :
    fibreMass E (some y) (twoRowState z w) =
      if y = w ∧ z ≤ y then ENNReal.ofReal (weight E.rates z) else 0 := by
  change ENNReal.ofReal (fibre E.rates y (fun a => DetStructures.delta a (twoRowState z w))) = _
  rw [fibre_delta_twoRow]
  split_ifs <;> simp

/-- Exact packed depth-two endpoint law in its unnormalized form. This is
obtained by applying the fully proved rectangular intertwining at the packed
fibre, rather than postulating Gibbs preservation. -/
theorem packed_kernel_twoRow (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (z w : ℕ) :
    ENNReal.ofReal (BoundedAlternating.kernel E 2 t (packed 2) (twoRowState z w)) =
      if z ≤ w then ENNReal.ofReal (BoundedPaths.kernel E true t (some 0) (some w)) *
        ENNReal.ofReal (weight E.rates z) else 0 := by
  have h := congrFun (congrFun (kernel_intertwining E t ht) (some 0)) (twoRowState z w)
  have hr : comp (fibreMass E)
      (fun a b => ENNReal.ofReal (BoundedAlternating.kernel E 2 t a b))
      (some 0) (twoRowState z w) =
      ENNReal.ofReal (BoundedAlternating.kernel E 2 t (packed 2) (twoRowState z w)) := by
    simp [comp, fibreMass_zero, ite_mul]
  rw [hr] at h
  rw [← h]
  unfold comp
  by_cases hzw : z ≤ w
  · rw [ite_eq_left hzw, tsum_eq_single (some w)]
    · rw [fibreMass_twoRow]
      simp only [hzw, and_self, ite_true]
      rw [FiniteBoxComparison.kernel_bounds_independent (commonEnvironment E) E rfl true t ht 0 w]
    · intro u hu
      cases u with
      | none => simp [fibreMass]
      | some y =>
        have hy : y ≠ w := fun h => hu (congrArg some h)
        simp [fibreMass_twoRow, hy]
  · rw [ite_eq_right hzw]
    apply ENNReal.tsum_eq_zero.mpr
    intro u
    cases u with
    | none => simp [fibreMass]
    | some y =>
      have hn : ¬ (y = w ∧ z ≤ y) := by omega
      simp [fibreMass_twoRow, hn]

/-- Literal actual dual Doob row as a PMF, with proved normalization. -/
def dualTopPMF (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber E.rates.lattice (n + 1)) : PMF (Chamber E.rates.lattice (n + 1)) :=
  ⟨fun y => ENNReal.ofReal (DoobTransform.dual E.rates E.halfLine n t x y), by
    apply ENNReal.summable.hasSum_iff.mpr
    have hn : ∀ y, 0 ≤ DoobTransform.dual E.rates E.halfLine n t x y :=
      fun y => DoobTransform.lower_nonneg E (n + 1) t ht x y
    rw [← ENNReal.ofReal_tsum_of_nonneg hn
      (DoobTransform.dual_hasSum E n t ht x).summable,
      (DoobTransform.dual_hasSum E n t ht x).tsum_eq, ENNReal.ofReal_one]⟩

@[simp] theorem dualTopPMF_apply (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice (n + 1)) :
    dualTopPMF E n t ht x y =
      ENNReal.ofReal (DoobTransform.dual E.rates E.halfLine n t x y) := rfl

@[simp] theorem dualState_singletonChambers (E : BoundedPaths.Environment) (z w : ℕ) :
    GibbsState.dualState E.rates E.halfLine 0 (singletonChamber E z, singletonChamber E w) =
      twoRowState z w := by
  unfold GibbsState.dualState
  rw [originalState_singletonChamber]
  funext l i
  fin_cases l <;> fin_cases i <;>
    simp [GibbsState.stack, GibbsState.paddedRow, GibbsState.chamberRow, singletonChamber,
      LinkIntertwining.oneChamber, BoundedPaths.liveSite, twoRowState, singletonState, rowSize]

@[simp] theorem harmonicSum_zero (E : BoundedPaths.Environment) :
    harmonicSum E.rates 0 = 1 := by simp [harmonicSum, weight]

/-- The genuine state-realized Gibbs law at every padded two-row endpoint. -/
theorem dualStateLaw_twoRow (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (z w : ℕ) :
    GibbsState.dualStateLaw E.positive E.halfLine 0
      (dualTopPMF E 0 t ht (singletonChamber E 0)) (twoRowState z w) =
      if z ≤ w then ENNReal.ofReal (BoundedPaths.kernel E true t (some 0) (some w)) *
        ENNReal.ofReal (weight E.rates z) else 0 := by
  have h := GibbsState.dualStateLaw_apply E.positive E.halfLine 0
    (dualTopPMF E 0 t ht (singletonChamber E 0))
      (singletonChamber E z, singletonChamber E w)
  rw [dualState_singletonChambers] at h
  rw [h]
  simp only [GibbsTower.dualTop, GibbsTower.dualWeight, GibbsTower.originalTop,
    GibbsTower.originalWeight, mul_one, dualTopPMF_apply]
  rw [← ENNReal.ofReal_mul (show 0 ≤ DoobTransform.dual E.rates E.halfLine 0 t
      (singletonChamber E 0) (singletonChamber E w) from
    DoobTransform.lower_nonneg E 1 t ht _ _)]
  rw [dual_zero_eq_kernel E t ht, normalizedSame_singleton, harmonicSum_zero]
  by_cases hzw : z ≤ w
  · simp only [hzw, ite_true, div_one]
    have hw := (harmonicSum_pos E w).ne'
    rw [show BoundedPaths.kernel E true t (some 0) (some w) * harmonicSum E.rates w *
        (weight E.rates z / harmonicSum E.rates w) =
        BoundedPaths.kernel E true t (some 0) (some w) * weight E.rates z by
      field_simp [hw]]
    exact ENNReal.ofReal_mul ((BoundedPaths.kernel_stochasticSemigroup E true).1 t ht _ _)
  · simp [hzw]

theorem twoRowState_of_admissible (a : State 2) (ha : Admissible a) :
    twoRowState (a 0 0) (a 1 0) = a := by
  funext l i
  fin_cases l <;> fin_cases i
  · rfl
  · exact (ha.1 0 1 (by simp [rowSize])).symm
  · rfl
  · exact (ha.1 1 1 (by simp [rowSize])).symm

/-- Literal packed Gibbs evolution at depth two, for every square state.
The proof uses the actual clocks, the proved generator transfer and the
actual killed-dual h-transform as the top row. -/
theorem packed_dualStateLaw_zero (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (a : State 2) :
    BoundedAlternating.kernel E 2 t (packed 2) a =
      (GibbsState.dualStateLaw E.positive E.halfLine 0
        (dualTopPMF E 0 t ht (singletonChamber E 0)) a).toReal := by
  by_cases ha : Admissible a
  · have he := twoRowState_of_admissible a ha
    rw [← he]
    rw [dualStateLaw_twoRow, ← packed_kernel_twoRow E t ht]
    exact (ENNReal.toReal_ofReal
      ((BoundedAlternating.kernel_stochasticSemigroup E 2).1 t ht _ _)).symm
  · have hk : BoundedAlternating.kernel E 2 t (packed 2) a = 0 :=
      DetStructures.poissonEvolution_invariant_support
        (BoundedAlternating.holding_zero_of_not_admissible E)
        (BoundedAlternating.clock E 2) t (packed 2) a
        (BoundedAlternating.packed_admissible 2) ha
    have hg : GibbsState.dualStateLaw E.positive E.halfLine 0
        (dualTopPMF E 0 t ht (singletonChamber E 0)) a = 0 := by
      apply (PMF.apply_eq_zero_iff _ _).mpr
      exact fun hs => ha (GibbsState.dualStateLaw_support_admissible E.positive E.halfLine 0 _ a hs)
    rw [hk, hg, ENNReal.toReal_zero]

@[simp] theorem singletonChamber_zero_eq_packedRow (E : BoundedPaths.Environment) :
    singletonChamber E 0 = GibbsPacked.packedRow E.rates E.halfLine 1 := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  simp [singletonChamber, LinkIntertwining.oneChamber, BoundedPaths.liveSite,
    GibbsPacked.packedRow, HalfLineChambers.sourceOrdered, HalfLineChambers.natSite]

/-- Depth-two statement with the literal packed chamber as the Doob start. -/
theorem packed_dualStateLaw_zero_packedRow (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (a : State 2) :
    BoundedAlternating.kernel E 2 t (packed 2) a =
      (GibbsState.dualStateLaw E.positive E.halfLine 0
        (dualTopPMF E 0 t ht (GibbsPacked.packedRow E.rates E.halfLine 1)) a).toReal := by
  rw [← singletonChamber_zero_eq_packedRow]
  exact packed_dualStateLaw_zero E t ht a

/-- Depth-one counterpart with the same literal packed-chamber adapter. -/
theorem packed_originalStateLaw_zero_packedRow (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (a : State 1) :
    BoundedAlternating.kernel E 1 t (packed 1) a =
      (GibbsState.originalStateLaw E.positive E.halfLine 0
        (originalTopPMF E 0 t ht (GibbsPacked.packedRow E.rates E.halfLine 1)) a).toReal := by
  rw [← singletonChamber_zero_eq_packedRow]
  exact packed_originalStateLaw_zero E t ht a

#print axioms packed_dualStateLaw_zero_packedRow
#print axioms packed_originalStateLaw_zero_packedRow
#print axioms packed_dualStateLaw_zero
#print axioms dualStateLaw_twoRow
#print axioms packed_kernel_twoRow
#print axioms kernel_intertwining

end KM.TwoRowGibbsEvolution
