module

public import KM.BlockKernels
public import KM.Reversibility

/-! Discrete cumulative identities for the literal kernels in (16) and (19).
The ENNReal step formulas use the actual minimal kernel without a finiteness
hypothesis. Their real versions below use the bounded half-line construction. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
namespace KM.BlockKernels

/-- A target-site mass, extended by zero off the live lattice. -/
def targetMass (R : Rates) (dual : Bool) (t : ℝ)
    (x : Site R.lattice) (c : ℤ) : ℝ≥0∞ :=
  if hc : InLattice R.lattice c then transitionMass R dual t x ⟨c, hc⟩ else 0

theorem tsum_targetMass (R : Rates) (dual : Bool) (t : ℝ)
    (x : Site R.lattice) (c : ℤ) :
    (∑' z : Site R.lattice, if z.val = c then transitionMass R dual t x z else 0) =
      targetMass R dual t x c := by
  classical
  by_cases hc : InLattice R.lattice c
  · rw [targetMass, dite_eq_left hc]
    rw [tsum_eq_single (⟨c, hc⟩ : Site R.lattice)]
    · simp
    · intro z hz
      have hne : z.val ≠ c := fun h => hz (Subtype.ext h)
      simp [hne]
  · rw [targetMass, dite_eq_right hc]
    have hz (z : Site R.lattice) :
        (if z.val = c then transitionMass R dual t x z else 0) = 0 := by
      have hne : z.val ≠ c := fun h => hc (h ▸ z.property)
      simp [hne]
    simp only [hz, tsum_zero]

/-- The lower CDF adds exactly the atom at its new endpoint. -/
theorem cumulativeMass_lower_step (R : Rates) (dual : Bool) (t : ℝ)
    (x : Site R.lattice) (c : ℤ) :
    cumulativeMass R dual false t x c =
      cumulativeMass R dual false t x (c - 1) + targetMass R dual t x c := by
  rw [← tsum_targetMass]
  unfold cumulativeMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro z
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : z.val ≤ c - 1
  · have hle : z.val ≤ c := by omega
    have hne : z.val ≠ c := by omega
    simp [hlt, hle, hne]
  · by_cases he : z.val = c
    · simp [he]
    · have hnle : ¬ z.val ≤ c := by omega
      simp [hlt, he, hnle]

/-- The upper tail adds exactly the atom at its new endpoint. -/
theorem cumulativeMass_upper_step (R : Rates) (dual : Bool) (t : ℝ)
    (x : Site R.lattice) (c : ℤ) :
    cumulativeMass R dual true t x c =
      cumulativeMass R dual true t x (c + 1) + targetMass R dual t x c := by
  rw [← tsum_targetMass]
  unfold cumulativeMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro z
  simp only [↓reduceIte]
  by_cases hlt : c + 1 ≤ z.val
  · have hle : c ≤ z.val := by omega
    have hne : z.val ≠ c := by omega
    simp [hlt, hle, hne]
  · by_cases he : z.val = c
    · simp [he]
    · have hnle : ¬ c ≤ z.val := by omega
      simp [hlt, he, hnle]


theorem cumulativeMass_ne_top (E : BoundedPaths.Environment)
    (dual upper : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site E.rates.lattice) (c : ℤ) :
    cumulativeMass E.rates dual upper t x c ≠ ∞ := by
  obtain ⟨n, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 x
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (cumulativeMass_le_one E dual upper t ht n c)

theorem targetMass_ne_top (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x : Site E.rates.lattice) (c : ℤ) :
    targetMass E.rates dual t x c ≠ ∞ := by
  unfold targetMass
  split_ifs with hc
  · exact FiniteBoxComparison.transition_finite E dual t ht x ⟨c, hc⟩
  · exact ENNReal.zero_ne_top

theorem targetMass_toReal (R : Rates) (dual : Bool) (t : ℝ)
    (x : Site R.lattice) (c : ℤ) :
    (targetMass R dual t x c).toReal = transitionInt R dual t x.val c := by
  unfold targetMass transitionInt
  simp only [dite_eq_left x.property]
  split_ifs <;> rfl

/-- Real lower-CDF step, including cutoffs and sources off the live lattice. -/
theorem cumulativeInt_lower_step (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x c : ℤ) :
    cumulativeInt E.rates dual false t x c =
      cumulativeInt E.rates dual false t x (c - 1) + transitionInt E.rates dual t x c := by
  by_cases hx : InLattice E.rates.lattice x
  · have h := congrArg ENNReal.toReal
      (cumulativeMass_lower_step E.rates dual t ⟨x, hx⟩ c)
    rw [ENNReal.toReal_add (cumulativeMass_ne_top E dual false t ht _ _)
      (targetMass_ne_top E dual t ht _ _), targetMass_toReal] at h
    simpa only [cumulativeInt, dite_eq_left hx] using h
  · simp [cumulativeInt, transitionInt, hx]

/-- Real upper-tail step, including cutoffs and sources off the live lattice. -/
theorem cumulativeInt_upper_step (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x c : ℤ) :
    cumulativeInt E.rates dual true t x c =
      cumulativeInt E.rates dual true t x (c + 1) + transitionInt E.rates dual t x c := by
  by_cases hx : InLattice E.rates.lattice x
  · have h := congrArg ENNReal.toReal
      (cumulativeMass_upper_step E.rates dual t ⟨x, hx⟩ c)
    rw [ENNReal.toReal_add (cumulativeMass_ne_top E dual true t ht _ _)
      (targetMass_ne_top E dual t ht _ _), targetMass_toReal] at h
    simpa only [cumulativeInt, dite_eq_left hx] using h
  · simp [cumulativeInt, transitionInt, hx]

theorem backwardDifference_lower (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x c : ℤ) :
    backwardDifference (fun z => cumulativeInt E.rates dual false t x z) c =
      - transitionInt E.rates dual t x c := by
  have h := cumulativeInt_lower_step E dual t ht x c
  unfold backwardDifference
  linarith

theorem forwardDifference_upper (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x c : ℤ) :
    forwardDifference (fun z => cumulativeInt E.rates dual true t x z) c =
      - transitionInt E.rates dual t x c := by
  have h := cumulativeInt_upper_step E dual t ht x c
  unfold forwardDifference
  linarith

/-- The C block of (16), preserving its backward target difference. -/
theorem up_mixed_difference (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y x' : ℤ) :
    forwardDifference (fun y => backwardDifference
      (fun z => cumulativeInt E.rates false false t y z) x') y =
      transitionInt E.rates false t y x' - transitionInt E.rates false t (y + 1) x' := by
  unfold forwardDifference
  dsimp only
  rw [backwardDifference_lower E false t ht, backwardDifference_lower E false t ht]
  ring

/-- The C block of (19); the source -1 is interpreted as zero. -/
theorem same_mixed_difference (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y x' : ℤ) :
    backwardDifference (fun y => forwardDifference
      (fun z => cumulativeInt E.rates true true t y z) x') y =
      transitionInt E.rates true t y x' - transitionInt E.rates true t (y - 1) x' := by
  unfold backwardDifference
  dsimp only
  rw [forwardDifference_upper E true t ht, forwardDifference_upper E true t ht]
  ring


/-- Weighted reversibility of the real minimal kernel. This algebraic identity
holds even before the bounded construction supplies its finiteness. -/
theorem transition_balance (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (t : ℝ) (x y : Site R.lattice) :
    Reversibility.rateWeight R dual x.val * transition R dual t x y =
      Reversibility.rateWeight R dual y.val * transition R dual t y x := by
  have h := congrArg ENNReal.toReal
    (Reversibility.transitionMass_balance R hR dual t x y)
  simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Reversibility.rateWeight_pos R hR dual x.val x.property).le,
    ENNReal.toReal_ofReal (Reversibility.rateWeight_pos R hR dual y.val y.property).le,
    transition] using h

@[simp] theorem live_iff_nonneg (E : BoundedPaths.Environment) (x : ℤ) :
    InLattice E.rates.lattice x ↔ 0 ≤ x := by
  simp [InLattice, E.halfLine]

theorem live_nonneg (E : BoundedPaths.Environment) (x : Site E.rates.lattice) :
    0 ≤ x.val := (live_iff_nonneg E x.val).mp x.property

theorem transitionInt_live (R : Rates) (dual : Bool) (t : ℝ)
    (x y : Site R.lattice) :
    transitionInt R dual t x.val y.val = transition R dual t x y := by
  simp [transitionInt, x.property, y.property]

/-- Real Siegmund duality for the bounded half-line kernels. -/
theorem cumulativeInt_duality (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site E.rates.lattice) :
    cumulativeInt E.rates false false t x.val y.val =
      cumulativeInt E.rates true true t y.val x.val := by
  have h := congrArg ENNReal.toReal (FiniteBoxComparison.siegmund_duality E t ht x y)
  change (cumulativeMass E.rates false false t x y.val).toReal =
    (cumulativeMass E.rates true true t y x.val).toReal at h
  simpa only [cumulativeInt, dite_eq_left x.property, dite_eq_left y.property] using h

/-- No original lower cumulative mass lies below the reflecting wall. -/
theorem cumulativeInt_lower_negative (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (x c : ℤ) (hc : c < 0) :
    cumulativeInt E.rates dual false t x c = 0 := by
  unfold cumulativeInt
  split_ifs with hx
  · have hz (z : Site E.rates.lattice) : ¬ z.val ≤ c := by
      have := live_nonneg E z
      omega
    simp [cumulativeMass, hz]
  · rfl

/-- The predecessor duality formula includes the source cemetery -1 by zero
extension and the original empty lower CDF at cutoff -1. -/
theorem predecessor_duality (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y y' : Site E.rates.lattice) :
    cumulativeInt E.rates true true t (y.val - 1) y'.val =
      cumulativeInt E.rates false false t y'.val (y.val - 1) := by
  by_cases h : 0 ≤ y.val - 1
  · exact (cumulativeInt_duality E t ht y' ⟨y.val - 1, (live_iff_nonneg E _).mpr h⟩).symm
  · rw [cumulativeInt_lower_negative E false t y'.val (y.val - 1) (by omega)]
    simp [cumulativeInt, (show ¬ InLattice E.rates.lattice (y.val - 1) from
      fun hh => h ((live_iff_nonneg E _).mp hh))]

/-- The D block of (16) written as an original lower-CDF source difference. -/
theorem up_D_cumulative (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y y' : Site E.rates.lattice) :
    transition E.rates true t y y' =
      -(dualWeight E.rates y'.val / dualWeight E.rates y.val) *
        (cumulativeInt E.rates false false t (y.val + 1) y'.val -
          cumulativeInt E.rates false false t y.val y'.val) := by
  let yp : Site E.rates.lattice :=
    ⟨y.val + 1, (live_iff_nonneg E _).mpr (by have := live_nonneg E y; omega)⟩
  rw [cumulativeInt_duality E t ht yp y', cumulativeInt_duality E t ht y y']
  have hs := cumulativeInt_upper_step E true t ht y'.val y.val
  rw [transitionInt_live] at hs
  have hb := transition_balance E.rates E.positive true t y y'
  simp only [Reversibility.rateWeight, ↓reduceIte] at hb
  have hw := (E.positive.dualWeight_pos y.property).ne'
  change transition E.rates true t y y' =
    -(dualWeight E.rates y'.val / dualWeight E.rates y.val) *
      (cumulativeInt E.rates true true t y'.val (y.val + 1) -
        cumulativeInt E.rates true true t y'.val y.val)
  have hd : cumulativeInt E.rates true true t y'.val (y.val + 1) -
      cumulativeInt E.rates true true t y'.val y.val = - transition E.rates true t y' y := by
    linarith [hs]
  rw [hd]
  field_simp
  nlinarith [hb]

/-- The D block of (19) written as a dual upper-tail source difference.
The first cutoff is y', correcting the x' typo in the proof of Prop. 2.13. -/
theorem same_D_cumulative (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y y' : Site E.rates.lattice) :
    transition E.rates false t y y' =
      -(weight E.rates y'.val / weight E.rates y.val) *
        (cumulativeInt E.rates true true t (y.val - 1) y'.val -
          cumulativeInt E.rates true true t y.val y'.val) := by
  rw [predecessor_duality E t ht y y', ← cumulativeInt_duality E t ht y' y]
  have hs := cumulativeInt_lower_step E false t ht y'.val y.val
  rw [transitionInt_live] at hs
  have hb := transition_balance E.rates E.positive false t y y'
  simp only [Reversibility.rateWeight, Bool.false_eq_true, ↓reduceIte] at hb
  have hw := (E.positive.weight_pos y.property).ne'
  have hd : cumulativeInt E.rates false false t y'.val (y.val - 1) -
      cumulativeInt E.rates false false t y'.val y.val = - transition E.rates false t y' y := by
    linarith [hs]
  rw [hd]
  field_simp
  nlinarith [hb]


/-- A finite integer interval telescopes the literal forward difference. -/
theorem sum_forwardDifference (f : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, forwardDifference f k) = f b - f a := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc,
      ← Finset.sum_Ico_add_eq_sum_Ico_add_one (show a ≤ a + (n : ℤ) by omega), ih]
    unfold forwardDifference
    ring

/-- Lower-CDF endpoint subtraction. Prop. 2.11, source line 559, repeats
its upper endpoint in the second term; the lower endpoint here is a-1. -/
theorem transitionInt_sum_lower (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x a b : ℤ) (hab : a ≤ b) :
    (∑ c ∈ Finset.Ico a b, transitionInt E.rates dual t x c) =
      cumulativeInt E.rates dual false t x (b - 1) -
        cumulativeInt E.rates dual false t x (a - 1) := by
  calc
    _ = ∑ c ∈ Finset.Ico a b,
        forwardDifference (fun z => cumulativeInt E.rates dual false t x (z - 1)) c := by
      apply Finset.sum_congr rfl
      intro c _
      unfold forwardDifference
      dsimp only
      rw [show c + 1 - 1 = c by omega]
      linarith [cumulativeInt_lower_step E dual t ht x c]
    _ = _ := sum_forwardDifference _ a b hab

/-- Upper-tail endpoint subtraction, including cutoff zero. -/
theorem transitionInt_sum_upper (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (x a b : ℤ) (hab : a ≤ b) :
    (∑ c ∈ Finset.Ico a b, transitionInt E.rates dual t x c) =
      cumulativeInt E.rates dual true t x a - cumulativeInt E.rates dual true t x b := by
  have h := sum_forwardDifference (fun z => cumulativeInt E.rates dual true t x z) a b hab
  simp_rw [forwardDifference_upper E dual t ht] at h
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- Target-interval telescoping for the C block of (16), the second
finite-interval identity used in the proof of Prop. 2.11. -/
theorem up_C_sum_target (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y a b : ℤ) (hab : a ≤ b) :
    (∑ c ∈ Finset.Ico a b, (dualWeight E.rates y)⁻¹ *
      forwardDifference (fun y => backwardDifference
        (fun z => cumulativeInt E.rates false false t y z) c) y) =
      -(dualWeight E.rates y)⁻¹ *
        forwardDifference (fun z => cumulativeInt E.rates false false t z (b - 1)) y +
        (dualWeight E.rates y)⁻¹ *
          forwardDifference (fun z => cumulativeInt E.rates false false t z (a - 1)) y := by
  simp_rw [up_mixed_difference E t ht]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    transitionInt_sum_lower E false t ht y a b hab,
    transitionInt_sum_lower E false t ht (y + 1) a b hab]
  unfold forwardDifference
  ring

/-- Target-interval telescoping for the C block of (19). -/
theorem same_C_sum_target (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y a b : ℤ) (hab : a ≤ b) :
    (∑ c ∈ Finset.Ico a b, (weight E.rates y)⁻¹ *
      backwardDifference (fun y => forwardDifference
        (fun z => cumulativeInt E.rates true true t y z) c) y) =
      -(weight E.rates y)⁻¹ *
        backwardDifference (fun z => cumulativeInt E.rates true true t z a) y +
        (weight E.rates y)⁻¹ *
          backwardDifference (fun z => cumulativeInt E.rates true true t z b) y := by
  simp_rw [same_mixed_difference E t ht]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    transitionInt_sum_upper E true t ht y a b hab,
    transitionInt_sum_upper E true t ht (y - 1) a b hab]
  unfold backwardDifference
  ring


/-- A finite integer interval telescopes the literal backward difference. -/
theorem sum_backwardDifference (f : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, backwardDifference f k) = f (a - 1) - f (b - 1) := by
  have h := sum_forwardDifference (fun z => f (z - 1)) a b hab
  have he (k : ℤ) : backwardDifference f k =
      -forwardDifference (fun z => f (z - 1)) k := by
    simp only [backwardDifference, forwardDifference]
    rw [show k + 1 - 1 = k by omega]
    ring
  simp_rw [he]
  rw [Finset.sum_neg_distrib, h]
  ring

/-- Weighted source-interval telescoping for C in (16). The target difference
remains BACKWARD, correcting the forward symbol in the proof of Prop. 2.13. -/
theorem up_C_sum_source (E : BoundedPaths.Environment)
    (t : ℝ) (y' a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ y ∈ Finset.Ico a b, dualWeight E.rates y * ((dualWeight E.rates y)⁻¹ *
      forwardDifference (fun y => backwardDifference
        (fun z => cumulativeInt E.rates false false t y z) y') y)) =
      backwardDifference (fun z => cumulativeInt E.rates false false t b z) y' -
        backwardDifference (fun z => cumulativeInt E.rates false false t a z) y' := by
  calc
    _ = ∑ y ∈ Finset.Ico a b, forwardDifference (fun y => backwardDifference
        (fun z => cumulativeInt E.rates false false t y z) y') y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hylive : InLattice E.rates.lattice y :=
        (live_iff_nonneg E _).mpr (by have := (Finset.mem_Ico.mp hy).1; omega)
      rw [mul_inv_cancel_left₀ (E.positive.dualWeight_pos hylive).ne']
    _ = _ := sum_forwardDifference _ a b hab

/-- Weighted source-interval telescoping for C in (19). -/
theorem same_C_sum_source (E : BoundedPaths.Environment)
    (t : ℝ) (y' a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ y ∈ Finset.Ico a b, weight E.rates y * ((weight E.rates y)⁻¹ *
      backwardDifference (fun y => forwardDifference
        (fun z => cumulativeInt E.rates true true t y z) y') y)) =
      forwardDifference (fun z => cumulativeInt E.rates true true t (a - 1) z) y' -
        forwardDifference (fun z => cumulativeInt E.rates true true t (b - 1) z) y' := by
  calc
    _ = ∑ y ∈ Finset.Ico a b, backwardDifference (fun y => forwardDifference
        (fun z => cumulativeInt E.rates true true t y z) y') y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hylive : InLattice E.rates.lattice y :=
        (live_iff_nonneg E _).mpr (by have := (Finset.mem_Ico.mp hy).1; omega)
      rw [mul_inv_cancel_left₀ (E.positive.weight_pos hylive).ne']
    _ = _ := sum_backwardDifference _ a b hab

/-- Weighted source-interval telescoping for D in (16). The target cutoff
is y' in both endpoint CDFs, correcting the x' in source line 578. -/
theorem up_D_sum_source (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y' : Site E.rates.lattice)
    (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ y ∈ Finset.Ico a b, dualWeight E.rates y * transitionInt E.rates true t y y'.val) =
      -dualWeight E.rates y'.val *
        (cumulativeInt E.rates false false t b y'.val -
          cumulativeInt E.rates false false t a y'.val) := by
  calc
    _ = ∑ y ∈ Finset.Ico a b, -dualWeight E.rates y'.val *
        forwardDifference (fun z => cumulativeInt E.rates false false t z y'.val) y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hylive : InLattice E.rates.lattice y :=
        (live_iff_nonneg E _).mpr (by have := (Finset.mem_Ico.mp hy).1; omega)
      let ys : Site E.rates.lattice := ⟨y, hylive⟩
      rw [show transitionInt E.rates true t y y'.val = transition E.rates true t ys y'
        from transitionInt_live E.rates true t ys y', up_D_cumulative E t ht ys y']
      unfold forwardDifference
      dsimp only [ys]
      field_simp [(E.positive.dualWeight_pos hylive).ne']
    _ = _ := by rw [← Finset.mul_sum, sum_forwardDifference _ a b hab]

/-- Weighted source-interval telescoping for D in (19); a=0 retains the
zero extension at the killed dual's source cemetery. -/
theorem same_D_sum_source (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (y' : Site E.rates.lattice)
    (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ y ∈ Finset.Ico a b, weight E.rates y * transitionInt E.rates false t y y'.val) =
      -weight E.rates y'.val *
        (cumulativeInt E.rates true true t (a - 1) y'.val -
          cumulativeInt E.rates true true t (b - 1) y'.val) := by
  calc
    _ = ∑ y ∈ Finset.Ico a b, -weight E.rates y'.val *
        backwardDifference (fun z => cumulativeInt E.rates true true t z y'.val) y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hylive : InLattice E.rates.lattice y :=
        (live_iff_nonneg E _).mpr (by have := (Finset.mem_Ico.mp hy).1; omega)
      let ys : Site E.rates.lattice := ⟨y, hylive⟩
      rw [show transitionInt E.rates false t y y'.val = transition E.rates false t ys y'
        from transitionInt_live E.rates false t ys y', same_D_cumulative E t ht ys y']
      unfold backwardDifference
      dsimp only [ys]
      field_simp [(E.positive.weight_pos hylive).ne']
    _ = _ := by rw [← Finset.mul_sum, sum_backwardDifference _ a b hab]

                                                                             
                                            
theorem upMatrix_C (E : BoundedPaths.Environment) {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : UpState E.rates n) (i : Fin n) (j : Fin (n + 1)) :
    upMatrix E.rates t a b (.inr i) (.inl j) =
      (transitionInt E.rates false t (a.y.val i).val (b.x.val j).val -
        transitionInt E.rates false t ((a.y.val i).val + 1) (b.x.val j).val) /
          dualWeight E.rates (a.y.val i).val := by
  simp only [upMatrix, up_mixed_difference E t ht, div_eq_mul_inv]
  ring

theorem sameMatrix_C (E : BoundedPaths.Environment) {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : SameState E.rates n) (i j : Fin n) :
    sameMatrix E.rates t a b (.inr i) (.inl j) =
      (transitionInt E.rates true t (a.y.val i).val (b.x.val j).val -
        transitionInt E.rates true t ((a.y.val i).val - 1) (b.x.val j).val) /
          weight E.rates (a.y.val i).val := by
  simp only [sameMatrix, same_mixed_difference E t ht, div_eq_mul_inv]
  ring

theorem upMatrix_D (E : BoundedPaths.Environment) {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : UpState E.rates n) (i j : Fin n) :
    upMatrix E.rates t a b (.inr i) (.inr j) =
      -(dualWeight E.rates (b.y.val j).val / dualWeight E.rates (a.y.val i).val) *
        (cumulativeInt E.rates false false t ((a.y.val i).val + 1) (b.y.val j).val -
          cumulativeInt E.rates false false t (a.y.val i).val (b.y.val j).val) :=
  up_D_cumulative E t ht (a.y.val i) (b.y.val j)

theorem sameMatrix_D (E : BoundedPaths.Environment) {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : SameState E.rates n) (i j : Fin n) :
    sameMatrix E.rates t a b (.inr i) (.inr j) =
      -(weight E.rates (b.y.val j).val / weight E.rates (a.y.val i).val) *
        (cumulativeInt E.rates true true t ((a.y.val i).val - 1) (b.y.val j).val -
          cumulativeInt E.rates true true t (a.y.val i).val (b.y.val j).val) :=
  same_D_cumulative E t ht (a.y.val i) (b.y.val j)

end KM.BlockKernels
