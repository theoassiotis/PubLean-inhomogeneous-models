module
public import DetStructures.Multilevel.ArrayGenerator.Clocks

/-! The actual bounded two-level Doob generator in transported lower-row and
upper-clock coordinates. This supplies the projected generator used in the
finite array induction; no Markov or intertwining conclusion is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

/-- The literal bounded lower row of an interlacing pair. -/
def lowerChamber {n B : ℕ} (q : TwoDynamics.FiniteTwo n B) : KM.Chamber n B :=
  ⟨(TwoDynamics.finiteCoords q).1, q.val.val.1.property⟩

@[simp] theorem chamberEmbed_lowerChamber {n B : ℕ} (q : TwoDynamics.FiniteTwo n B) :
    KM.chamberEmbed (lowerChamber q) = q.val.val.1 := by
  apply Subtype.ext
  rfl

@[simp] theorem lowerChamber_twoAsRowPair {n B : ℕ} (q : TwoDynamics.FiniteTwo n B) :
    lowerChamber q = (twoAsRowPair q).val.1 := rfl

/-- Product delta factors into the deltas of the actual two coordinates. -/
theorem delta_raw {n : ℕ} (q r : TwoDynamics.Raw n) :
    delta q r = delta q.1 r.1 * delta q.2 r.2 := by
  by_cases h₁ : q.1 = r.1 <;> by_cases h₂ : q.2 = r.2 <;>
    simp [delta, Prod.ext_iff, h₁, h₂]

theorem upperBirth_lower {n : ℕ} (q : TwoDynamics.Raw n) (j : Fin (n + 1)) :
    (TwoDynamics.upperBirth q j).1 = q.1 := by
  unfold TwoDynamics.upperBirth
  split_ifs <;> rfl

/-- A lower clock transports the upper row by the actual `liftUpper` map. -/
theorem lowerBirth_delta_difference {n : ℕ} (q r : TwoDynamics.Raw n) (i : Fin n) :
    delta (TwoDynamics.lowerBirth q i) r - delta q r =
      (delta (KM.rowJump q.1 i) r.1 - delta q.1 r.1) *
        delta (liftUpper q.1 r.1 q.2) r.2 := by
  have hl : TwoDynamics.lowerBirth q i =
      (KM.rowJump q.1 i, liftUpper q.1 (KM.rowJump q.1 i) q.2) :=
    (liftUpper_lowerBirth q.1 q.2 i).symm
  rw [hl, delta_raw, delta_raw]
  have hin : delta (KM.rowJump q.1 i) r.1 *
      delta (liftUpper q.1 (KM.rowJump q.1 i) q.2) r.2 =
      delta (KM.rowJump q.1 i) r.1 * delta (liftUpper q.1 r.1 q.2) r.2 := by
    by_cases h : KM.rowJump q.1 i = r.1
    · rw [h]
    · simp [delta, h]
  have hout : delta q.1 r.1 * delta q.2 r.2 =
      delta q.1 r.1 * delta (liftUpper q.1 r.1 q.2) r.2 := by
    by_cases h : q.1 = r.1
    · rw [← h, liftUpper_self]
    · simp [delta, h]
  rw [hin, hout, sub_mul]

/-- The raw two-level clock sum splits into a transported lower generator
and the actual blocked upper clocks. The identity also covers n = 0. -/
theorem twoClockGenerator_coupled (E : Environment) (n : ℕ) (q r : TwoDynamics.Raw n) :
    (∑ c : TwoDynamics.Clock n, TwoDynamics.rate E q c *
      (delta (TwoDynamics.move q c) r - delta q r)) =
    (∑ i : Fin n, E.rate (q.1 i) * (delta (KM.rowJump q.1 i) r.1 - delta q.1 r.1)) *
      delta (liftUpper q.1 r.1 q.2) r.2 +
    delta q.1 r.1 * ∑ j : Fin (n + 1), E.rate (q.2 j) *
      (delta (TwoDynamics.upperBirth q j).2 r.2 - delta q.2 r.2) := by
  rw [Fintype.sum_sum_type]
  simp only [TwoDynamics.rate, TwoDynamics.move, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_mul, Finset.mul_sum, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [lowerBirth_delta_difference]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [delta_raw, delta_raw, upperBirth_lower]
    ring

/-- The actual finite chamber Doob generator, expanded into its lower clocks. -/
theorem rowGenerator_clock_entry (E : Environment) (n B : ℕ) (a b : KM.Chamber n B) :
    rowGenerator E n B a b =
      h E n (KM.chamberEmbed b).val / h E n (KM.chamberEmbed a).val *
        ∑ i : Fin n, E.rate ((KM.chamberEmbed a).val i) *
          (delta (KM.rowJump (KM.chamberEmbed a).val i) (KM.chamberEmbed b).val -
            delta (KM.chamberEmbed a).val (KM.chamberEmbed b).val) := by
  have he : (KM.chamberEmbed a).val = (KM.chamberEmbed b).val ↔ a = b := by
    constructor
    · intro hab
      exact KM.chamberEmbed_injective n B (Subtype.ext hab)
    · rintro rfl
      rfl
  have hd : (if a = b then (1 : ℝ) else 0) =
      delta (KM.chamberEmbed a).val (KM.chamberEmbed b).val := by
    simp only [delta, he]
  change _ * ((KM.jointClock E n : ℝ) *
    (KM.scanStep E (KM.chamberEmbed a).val (KM.chamberEmbed b).val -
      (if a = b then 1 else 0))) = _
  rw [hd, KM.scan_generator]

/-- The exact actual two-level generator in transported lower-row and upper
clock coordinates, including the empty lower row. -/
theorem twoGenerator_coupled (E : Environment) (n B : ℕ)
    (q r : TwoDynamics.FiniteTwo n B) :
    FiniteDoob.twoGenerator E n B q r =
      rowGenerator E n B (lowerChamber q) (lowerChamber r) *
        delta (liftUpper (lowerRow q.val) (lowerRow r.val) (upperRow q.val)) (upperRow r.val) +
      delta (lowerRow q.val) (lowerRow r.val) *
        ∑ j : Fin (n + 1), E.rate (upperRow q.val j) *
          (delta (TwoDynamics.upperBirth (TwoDynamics.rawState q.val) j).2 (upperRow r.val) -
            delta (upperRow q.val) (upperRow r.val)) := by
  unfold FiniteDoob.twoGenerator FiniteIntertwining.gaugeMatrix FiniteDoob.twoH
  rw [TwoDynamics.finiteGenerator_entry, twoClockGenerator_coupled, rowGenerator_clock_entry]
  simp only [chamberEmbed_lowerChamber]
  change
    (h E n (lowerRow r.val) / h E n (lowerRow q.val)) *
      ((∑ i : Fin n, E.rate (lowerRow q.val i) *
        (delta (KM.rowJump (lowerRow q.val) i) (lowerRow r.val) -
          delta (lowerRow q.val) (lowerRow r.val))) *
        delta (liftUpper (lowerRow q.val) (lowerRow r.val) (upperRow q.val)) (upperRow r.val) +
      delta (lowerRow q.val) (lowerRow r.val) *
        ∑ j : Fin (n + 1), E.rate (upperRow q.val j) *
          (delta (TwoDynamics.upperBirth (TwoDynamics.rawState q.val) j).2 (upperRow r.val) -
            delta (upperRow q.val) (upperRow r.val))) = _
  dsimp only [lowerRow, upperRow, TwoDynamics.rawState]
  by_cases he : q.val.val.1.val = r.val.val.1.val
  · have hn := (h_pos E r.val.val.1.val r.val.val.1.property).ne'
    simp only [he, div_self hn]
    ring
  · have hd : delta q.val.val.1.val r.val.val.1.val = 0 := by simp [delta, he]
    rw [hd]
    ring

                                                                        
theorem twoGenerator_coupled_finite (E : Environment) (n B : ℕ)
    (q r : TwoDynamics.FiniteTwo n B) :
    FiniteDoob.twoGenerator E n B q r =
      rowGenerator E n B (lowerChamber q) (lowerChamber r) *
        upperTransport (lowerChamber q) (lowerChamber r)
          (FiniteDoob.upperChamber q) (FiniteDoob.upperChamber r) +
      delta (lowerChamber q) (lowerChamber r) *
        upperClockGenerator E (lowerChamber q) (FiniteDoob.upperChamber q) (FiniteDoob.upperChamber r) := by
  rw [twoGenerator_coupled]
  have he : lowerChamber q = lowerChamber r ↔ lowerRow q.val = lowerRow r.val := by
    constructor
    · intro hqr
      exact congrArg (fun a => (KM.chamberEmbed a).val) hqr
    · intro hqr
      apply KM.chamberEmbed_injective
      apply Subtype.ext
      exact hqr
  have hd : delta (lowerChamber q) (lowerChamber r) =
      delta (lowerRow q.val) (lowerRow r.val) := by
    by_cases hqr : lowerRow q.val = lowerRow r.val
    · simp only [delta, he.mpr hqr, hqr, ite_true]
    · have hn : lowerChamber q ≠ lowerChamber r := fun hh => hqr (he.mp hh)
      simp only [delta, hn, hqr, ite_false]
  rw [hd]
  simp only [upperTransport, upperClockGenerator, FiniteDoob.chamberEmbed_upperChamber,
    chamberEmbed_lowerChamber]
  rfl

@[simp] theorem lowerChamber_rowPairAsTwo {n B : ℕ} (p : RowPair n B) :
    lowerChamber (rowPairAsTwo p) = p.val.1 :=
  congrArg (fun r : RowPair n B => r.val.1) ((twoPairEquiv n B).right_inv p)

@[simp] theorem upperChamber_rowPairAsTwo {n B : ℕ} (p : RowPair n B) :
    FiniteDoob.upperChamber (rowPairAsTwo p) = p.val.2 :=
  congrArg (fun r : RowPair n B => r.val.2) ((twoPairEquiv n B).right_inv p)

/-- The exact projected extended generator on the bounded row-pair carrier. -/
theorem twoGenerator_rowPair (E : Environment) (n B : ℕ) (p q : RowPair n B) :
    FiniteDoob.twoGenerator E n B (rowPairAsTwo p) (rowPairAsTwo q) =
      GeneratorLift.projectedExtendedGenerator LegalRows (rowGenerator E n B)
        upperTransport (upperClockGenerator E) p q := by
  rw [twoGenerator_coupled_finite]
  simp only [lowerChamber_rowPairAsTwo, upperChamber_rowPairAsTwo,
    GeneratorLift.projectedExtendedGenerator, delta]
  split_ifs <;> ring

end DetStructures.Multilevel
