module

public import InhomogeneousModels.BesselEdgeTailExpectation
public import InhomogeneousModels.ContinuousTopProcess
public import InhomogeneousModels.PackedBirthLaw

/-! Uniform right-tail control for the short-time top row in Theorem 2.20.
Only the right-diagonal clocks can move the top rightmost particle.
The deterministic lower bound uses the strict chamber. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal ENNReal
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- The rightmost particle in the top row of a nonempty finite array. -/
def besselTopRight {N : ℕ} (z : Array (N + 1)) : ℕ :=
  (topRow z).val (Fin.last N)

namespace BesselEdgeTail

private theorem topRight_birth_le {N : ℕ} (x : Array (N + 1)) (q : Slot (N + 1)) :
    besselTopRight (birthArray x q) ≤ besselTopRight x + 1 := by
  change birthUpdate x.val q (Fin.last N) (Fin.last (Fin.last N).val) ≤
    x.val (Fin.last N) (Fin.last (Fin.last N).val) + 1
  unfold birthUpdate
  split_ifs <;> omega

private theorem topRight_birth_eq_of_interior {N : ℕ} (x : Array (N + 1)) (q : Slot (N + 1))
    (hq : q.2.val ≠ q.1.val) : besselTopRight (birthArray x q) = besselTopRight x :=
  congrFun (congrArg Subtype.val (birthArray_right_interior x q hq)) (Fin.last N)

private theorem rightSlot_card (n : ℕ) :
    (Finset.univ.filter fun q : Slot n => q.2.val = q.1.val).card = n := by
  let e : Fin n → Slot n := fun i => ⟨i, Fin.last i.val⟩
  have he : Function.Injective e := fun i j h => congrArg Sigma.fst h
  have hset : (Finset.univ.filter fun q : Slot n => q.2.val = q.1.val) =
      Finset.univ.image e := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rcases q with ⟨i, j⟩
      intro hij
      have hj : j = Fin.last i.val := Fin.ext hij
      subst j
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      rfl
  rw [hset, Finset.card_image_of_injective _ he]
  simp

private theorem delta_expectation_hasSum {S : Type*} [DecidableEq S] (f : S → ℝ) (x : S) :
    HasSum (fun y => (delta x y : ℝ) * f y) (f x) := by
  apply (hasSum_ite_eq x (f x)).congr_fun
  intro y
  by_cases hy : x = y
  · subst y
    simp [delta]
  · simp [delta, hy, Ne.symm hy]

/-- Integrating the literal linear combination of clock attempts gives
one holding term and the finite sum of attempted changes. -/
private theorem arrayHolding_expectation (a : Rates) {n : ℕ} (x : Array n)
    (f : Array n → ℝ) :
    (∑' y, arrayHolding a x y * f y) =
      f x + ∑ q : Slot n, (a.atSite (x.val q.1 q.2) / arrayClock a n) *
        (f (birthArray x q) - f x) := by
  let w (q : Slot n) := a.atSite (x.val q.1 q.2) / arrayClock a n
  have h := ((delta_expectation_hasSum f x).mul_left (1 - ∑ q, w q)).add
    (hasSum_sum (s := Finset.univ) fun q _ =>
      (delta_expectation_hasSum f (birthArray x q)).mul_left (w q))
  have he : HasSum (fun y => arrayHolding a x y * f y)
      ((1 - ∑ q, w q) * f x + ∑ q, w q * f (birthArray x q)) := by
    apply h.congr_fun
    intro y
    have hd (q : Slot n) : (delta (birthUpdate x.val q) y.val : ℝ) = delta (birthArray x q) y := by
      simp only [delta, birthArray, Subtype.ext_iff]
    simp only [arrayHolding, hd, w, add_mul, Finset.sum_mul, mul_assoc]
  rw [he.tsum_eq]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- The capped displacement divided by its cap, a test between zero and
one which is one whenever the displacement reaches the cap. -/
def cappedDisplacement {N : ℕ} (L : ℕ) (z : Array (N + 1)) : ℝ :=
  (min L (besselTopRight z - N) : ℕ) / (L : ℝ)

private theorem cappedDisplacement_nonneg {N : ℕ} (L : ℕ) (z : Array (N + 1)) :
    0 ≤ cappedDisplacement L z := by
  unfold cappedDisplacement
  positivity

private theorem cappedDisplacement_le_one {N L : ℕ} (hL : 0 < L) (z : Array (N + 1)) :
    cappedDisplacement L z ≤ 1 := by
  unfold cappedDisplacement
  apply (div_le_one (by exact_mod_cast hL)).2
  exact_mod_cast min_le_left L (besselTopRight z - N)

private theorem cappedDisplacement_one_of_tail {N L : ℕ} (hL : 0 < L) (z : Array (N + 1))
    (hz : N + L ≤ besselTopRight z) : cappedDisplacement L z = 1 := by
  have hb : L ≤ besselTopRight z - N := by omega
  simp [cappedDisplacement, min_eq_left hb, Nat.cast_ne_zero.mpr hL.ne']

private theorem cappedDisplacement_birth_drift {N L : ℕ} (hL : 0 < L)
    (x : Array (N + 1)) (q : Slot (N + 1)) :
    cappedDisplacement L (birthArray x q) - cappedDisplacement L x ≤ 1 / (L : ℝ) := by
  have htop := topRight_birth_le x q
  have hmin : min L (besselTopRight (birthArray x q) - N) ≤
      min L (besselTopRight x - N) + 1 := by omega
  let u := min L (besselTopRight (birthArray x q) - N)
  let v := min L (besselTopRight x - N)
  have hc : (u : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hmin
  have hminR : (u : ℝ) ≤ (v : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hc
  change (u : ℝ) / (L : ℝ) - (v : ℝ) / (L : ℝ) ≤ 1 / (L : ℝ)
  rw [← sub_div]
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  linarith only [hminR]

/-- At most one clock slot per level can move the top rightmost particle,
and every such attempt increases the capped test by at most 1/L. -/
theorem cappedDisplacement_attempt_drift (a : Rates) {N L : ℕ} (hL : 0 < L)
    (x : Array (N + 1)) :
    (∑' y, arrayHolding a x y * cappedDisplacement L y) ≤
      cappedDisplacement L x + ((N + 1 : ℕ) : ℝ) * a.upper /
        (arrayClock a (N + 1) * (L : ℝ)) := by
  rw [arrayHolding_expectation]
  apply add_le_add_right
  let C := arrayClock a (N + 1)
  have hC := arrayClock_pos a (N + 1)
  have hq (q : Slot (N + 1)) :
      (a.atSite (x.val q.1 q.2) / C) *
        (cappedDisplacement L (birthArray x q) - cappedDisplacement L x) ≤
      if q.2.val = q.1.val then a.upper / (C * (L : ℝ)) else 0 := by
    by_cases he : q.2.val = q.1.val
    · rw [ite_eq_left he]
      calc
        _ ≤ (a.atSite (x.val q.1 q.2) / C) * (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (cappedDisplacement_birth_drift hL x q)
            (div_nonneg (a.atSite_pos _).le hC.le)
        _ ≤ (a.upper / C) * (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (a.le_upper _) hC.le) (by positivity)
        _ = _ := by ring
    · have htop := topRight_birth_eq_of_interior x q he
      simp [he, cappedDisplacement, htop]
  calc
    _ ≤ ∑ q : Slot (N + 1), if q.2.val = q.1.val then a.upper / (C * (L : ℝ)) else 0 :=
      Finset.sum_le_sum (fun q _ => hq q)
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, rightSlot_card, nsmul_eq_mul, mul_div_assoc]

private theorem cappedDisplacement_packed {N L : ℕ} :
    cappedDisplacement L (packed (N + 1)) = 0 := by
  have ht : besselTopRight (packed (N + 1)) = N := rfl
  simp [cappedDisplacement, ht]

end BesselEdgeTail

/-- The direct uniform tail bound for the actual packed array law at
time ζ/(N+1). The starting rightmost position is N. -/
theorem arrayBirth_packed_rightTail_le (a : Rates) (N : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ)
    {L : ℕ} (hL : 0 < L) :
    (∑' z : Array (N + 1), if N + L ≤ besselTopRight z then
        arrayBirth a (ζ / ((N + 1 : ℕ) : ℝ)) (packed (N + 1)) z else 0) ≤
      ζ * a.upper / (L : ℝ) := by
  let n := N + 1
  let x := packed n
  let C := arrayClock a n
  let t := ζ / (n : ℝ)
  let f : Array n → ℝ := BesselEdgeTail.cappedDisplacement L
  let d := (n : ℝ) * a.upper / (C * (L : ℝ))
  have hC := arrayClock_pos a n
  have ht : 0 ≤ t := div_nonneg hζ (by positivity)
  have htC : 0 ≤ C * t := mul_nonneg hC.le ht
  have hp (z : Array n) := arrayHolding_countingProbability a z
  have hf₀ : ∀ z, 0 ≤ f z := BesselEdgeTail.cappedDisplacement_nonneg L
  have hf₁ : ∀ z, f z ≤ 1 := BesselEdgeTail.cappedDisplacement_le_one hL
  have hstep (z : Array n) : (∑' y, arrayHolding a z y * f y) ≤ f z + d :=
    BesselEdgeTail.cappedDisplacement_attempt_drift a hL z
  have hbound := BesselEdgeTail.poissonEvolution_expectation_le hp hf₀ hf₁ d hstep C t htC x
  have heq : arrayBirth a t x = DetStructures.poissonEvolution C (arrayHolding a) t x := by
    unfold arrayBirth
    rw [uniformized_eq_countingPoisson]
  have hP : DetStructures.CountingProbability (arrayBirth a t x) := by
    rw [heq]
    exact DetStructures.poissonEvolution_countingProbability hp C t htC x
  have hs := BesselEdgeTail.bounded_expectation_summable hP hf₀ hf₁
  have htail : Summable (fun z : Array n => if N + L ≤ besselTopRight z then
      arrayBirth a t x z else 0) := by
    apply hP.2.1.of_nonneg_of_le
    · intro z
      split_ifs with h
      · exact hP.1 z
      · exact le_rfl
    · intro z
      split_ifs with h
      · exact le_rfl
      · exact hP.1 z
  change (∑' z : Array n, if N + L ≤ besselTopRight z then arrayBirth a t x z else 0) ≤ _
  calc
    _ ≤ ∑' z : Array n, arrayBirth a t x z * f z := by
      apply Summable.tsum_le_tsum _ htail hs
      intro z
      by_cases hz : N + L ≤ besselTopRight z
      · rw [ite_eq_left hz, show f z = 1 from BesselEdgeTail.cappedDisplacement_one_of_tail hL z hz, mul_one]
      · rw [ite_eq_right hz]
        exact mul_nonneg (hP.1 z) (hf₀ z)
    _ ≤ f x + C * t * d := by rw [heq]; exact hbound
    _ = ζ * a.upper / (L : ℝ) := by
      have hf : f x = 0 := BesselEdgeTail.cappedDisplacement_packed
      rw [hf, zero_add]
      have hn : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
      have hC' : C ≠ 0 := hC.ne'
      dsimp only [t, d]
      field_simp [hC', hn]

/-- Every particle's zero-based position is at least its index in the
strict chamber. -/
theorem strictRow_index_le {k : ℕ} (v : W k) (i : Fin k) : i.val ≤ v.val i := by
  have h (j : ℕ) (hj : j < k) : j ≤ v.val ⟨j, hj⟩ := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hprev : j < k := (Nat.lt_succ_self j).trans hj
      have hmono : v.val ⟨j, hprev⟩ < v.val ⟨j + 1, hj⟩ :=
        v.property (show j < j + 1 from Nat.lt_succ_self j)
      exact (Nat.succ_le_succ (ih hprev)).trans hmono
  exact h i.val i.isLt

/-- Centering a strict row by its size gives a lower bound of -m on the
mth largest particle, for every m between one and the row size. -/
theorem mth_largest_centered_ge {k m : ℕ} (v : W k) (hm : 0 < m) (hmk : m ≤ k) :
    -(m : ℤ) ≤ (v.val ⟨k - m, by omega⟩ : ℤ) - (k : ℤ) := by
  have h := strictRow_index_le v ⟨k - m, by omega⟩
  change k - m ≤ v.val ⟨k - m, by omega⟩ at h
  omega

private theorem rightTail_event_eq {N R : ℕ} :
    {z : InfiniteArray | (R : ℤ) ≤ (z.data N (Fin.last N) : ℤ) - (N + 1 : ℤ)} =
      (fun z : InfiniteArray => z.truncate (N + 1)) ⁻¹'
        {z : Array (N + 1) | N + (R + 1) ≤ besselTopRight z} := by
  ext z
  change (R : ℤ) ≤ (z.data N (Fin.last N) : ℤ) - (N + 1 : ℤ) ↔
    N + (R + 1) ≤ z.data N (Fin.last N)
  omega

/-- Uniform upper tail for the top row under the actual fixed-time packed
law, in the centering convention of Theorem 2.20. -/
theorem packedBirthMeasure_rightTail_le (a : Rates) (N R : ℕ) (ζ : ℝ≥0) :
    ((packedBirthMeasure a (ζ / (N + 1 : ℝ≥0)))
      {z | (R : ℤ) ≤ (z.data N (Fin.last N) : ℤ) - (N + 1 : ℤ)}).toReal ≤
      (ζ : ℝ) * a.upper / (R + 1 : ℝ) := by
  rw [rightTail_event_eq, real_measure_preimage_eq_tsum _ (measurable_truncate (N + 1))]
  simp only [Set.mem_ofPred_eq]
  simp_rw [show ∀ z : Array (N + 1),
      ((packedBirthMeasure a (ζ / (N + 1 : ℝ≥0)))
        ((fun u : InfiniteArray => u.truncate (N + 1)) ⁻¹' {z})).toReal =
      arrayBirth a ((ζ : ℝ) / ((N + 1 : ℕ) : ℝ)) (packed (N + 1)) z from fun z => by
        have h := packedBirthMeasure_cylinder a (ζ / (N + 1 : ℝ≥0)) (N + 1) z
        change ((packedBirthMeasure a (ζ / (N + 1 : ℝ≥0)))
          ((fun u : InfiniteArray => u.truncate (N + 1)) ⁻¹' {z})).toReal = _ at h
        simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
          Nat.cast_add, Nat.cast_one] using h]
  simpa only [Nat.cast_add, Nat.cast_one] using
    arrayBirth_packed_rightTail_le a N ζ ζ.property (L := R + 1) (Nat.succ_pos R)

/-- The same bound on the actual packed infinite-array path measure. -/
theorem packedContinuous_rightTail_le (a : Rates) (N R : ℕ) (ζ : ℝ≥0) :
    ((packedContinuousPathMeasure a)
      {ω | (R : ℤ) ≤ ((ω (ζ / (N + 1 : ℝ≥0))).data N (Fin.last N) : ℤ) - (N + 1 : ℤ)}).toReal ≤
      (ζ : ℝ) * a.upper / (R + 1 : ℝ) := by
  let t : ℝ≥0 := ζ / (N + 1 : ℝ≥0)
  let A : Set InfiniteArray := {z | (R : ℤ) ≤ (z.data N (Fin.last N) : ℤ) - (N + 1 : ℤ)}
  have hA : MeasurableSet A := by
    change MeasurableSet {z : InfiniteArray | (R : ℤ) ≤ (z.data N (Fin.last N) : ℤ) - (N + 1 : ℤ)}
    rw [rightTail_event_eq]
    exact measurable_truncate (N + 1) (show MeasurableSet _ from trivial)
  change ((packedContinuousPathMeasure a) ((fun ω : ℝ≥0 → InfiniteArray => ω t) ⁻¹' A)).toReal ≤ _
  rw [← Measure.map_apply (measurable_pi_apply t) hA]
  exact packedBirthMeasure_rightTail_le a N R ζ

/-- The cutoff is uniform over every positive particle count. -/
theorem packedContinuous_rightTail_uniform (a : Rates) (ζ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ N : ℕ,
      ((packedContinuousPathMeasure a)
        {ω | (R : ℤ) ≤ ((ω (ζ / (N + 1 : ℝ≥0))).data N (Fin.last N) : ℤ) -
          (N + 1 : ℤ)}).toReal ≤ ε := by
  obtain ⟨R, hR⟩ := exists_nat_gt ((ζ : ℝ) * a.upper / ε)
  refine ⟨R, fun N => (packedContinuous_rightTail_le a N R ζ).trans ?_⟩
  have hn := (div_lt_iff₀ hε).mp hR
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

end InhomogeneousModels
