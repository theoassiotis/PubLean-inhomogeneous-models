module
public import DetStructures.TwoLevel.Dynamics
public import DetStructures.Uniformization.BoundsIndependence

/-! Exact endpoint-containing finite restrictions of the actual killed
push/block clock kernel. Increasing coordinates cannot leave a box and return. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.TwoDynamics

abbrev FiniteTwo (n B : ℕ) := {q : TwoLevel n // ∀ j, upperRow q j < B}

def finiteCoords {n B : ℕ} (q : FiniteTwo n B) :
    (Fin n → Fin B) × (Fin (n + 1) → Fin B) :=
  (fun i => ⟨lowerRow q.val i, lt_trans (q.val.property i).2 (q.property i.succ)⟩,
   fun j => ⟨upperRow q.val j, q.property j⟩)

theorem finiteCoords_injective (n B : ℕ) : Function.Injective (@finiteCoords n B) := by
  intro q r h
  apply Subtype.ext
  apply rawState_injective n
  apply Prod.ext
  · funext i
    exact congrArg (fun p : (Fin n → Fin B) × (Fin (n + 1) → Fin B) => (p.1 i).val) h
  · funext j
    exact congrArg (fun p : (Fin n → Fin B) × (Fin (n + 1) → Fin B) => (p.2 j).val) h

instance finiteTwoFintype (n B : ℕ) : Fintype (FiniteTwo n B) :=
  Fintype.ofInjective finiteCoords (finiteCoords_injective n B)

theorem row_le_rowJump {k : ℕ} (x : Row k) (i : Fin k) : x ≤ KM.rowJump x i := by
  intro j
  by_cases hj : j = i <;> simp [KM.rowJump, hj]

theorem le_move {n : ℕ} (q : Raw n) (c : Clock n) : q ≤ move q c := by
  cases c with
  | inl j =>
    change q ≤ upperBirth q j
    unfold upperBirth
    split_ifs
    · exact le_rfl
    · exact ⟨le_rfl, row_le_rowJump q.2 j⟩
  | inr i =>
    change q ≤ lowerBirth q i
    unfold lowerBirth
    split_ifs
    · exact ⟨row_le_rowJump q.1 i, row_le_rowJump q.2 i.succ⟩
    · exact ⟨row_le_rowJump q.1 i, le_rfl⟩

theorem rawStep_mono (E : Environment) {n : ℕ} (q r : Raw n)
    (h : rawStep E q r ≠ 0) : q ≤ r := by
  by_contra hqr
  have he : q ≠ r := fun he => hqr he.le
  have hm (c : Clock n) : move q c ≠ r := fun he => hqr ((le_move q c).trans_eq he)
  exact h (by simp [rawStep, delta, he, hm])

theorem matrixPower_eq_zero_of_not_le (E : Environment) {n : ℕ}
    (m : ℕ) (q r : TwoLevel n) (hqr : ¬ rawState q ≤ rawState r) :
    matrixPower (step E) m q r = 0 := by
  induction m generalizing q with
  | zero =>
    have he : q ≠ r := by rintro rfl; exact hqr le_rfl
    simp [matrixPower, delta, he]
  | succ m ih =>
    change (∑' z : TwoLevel n, step E q z * matrixPower (step E) m z r) = 0
    have hz (z : TwoLevel n) : step E q z * matrixPower (step E) m z r = 0 := by
      by_cases hqz : rawState q ≤ rawState z
      · rw [ih z (fun hzr => hqr (hqz.trans hzr)), mul_zero]
      · have hh : step E q z = 0 := by
          by_contra hh
          exact hqz (rawStep_mono E (rawState q) (rawState z) hh)
        rw [hh, zero_mul]
    simp only [hz, tsum_zero]

def finiteStep (E : Environment) (n B : ℕ) : Matrix (FiniteTwo n B) (FiniteTwo n B) ℝ :=
  fun q r => step E q.val r.val

def finiteGenerator (E : Environment) (n B : ℕ) : Matrix (FiniteTwo n B) (FiniteTwo n B) ℝ :=
  bound E n • (finiteStep E n B - 1)

theorem matrixPower_eq_finite (E : Environment) (n B m : ℕ) (q r : FiniteTwo n B) :
    matrixPower (step E) m q.val r.val = (finiteStep E n B ^ m) q r := by
  induction m generalizing q with
  | zero =>
    simp [matrixPower, delta, Matrix.one_apply, Subtype.val_injective.eq_iff]
  | succ m ih =>
    rw [matrixPower, pow_succ', Matrix.mul_apply]
    have hz (z : TwoLevel n) (hn : z ∉ Set.range (Subtype.val : FiniteTwo n B → TwoLevel n)) :
        step E q.val z * matrixPower (step E) m z r.val = 0 := by
      have hzr : ¬ rawState z ≤ rawState r.val := by
        intro hzr
        exact hn ⟨⟨z, fun j => (hzr.2 j).trans_lt (r.property j)⟩, rfl⟩
      rw [matrixPower_eq_zero_of_not_le E m z r.val hzr, mul_zero]
    have hs := (Subtype.val_injective.hasSum_iff hz).mp
      (hasSum_fintype (fun z : FiniteTwo n B => step E q.val z.val *
        matrixPower (step E) m z.val r.val))
    change (∑' z : TwoLevel n, step E q.val z * matrixPower (step E) m z r.val) = _
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih]
    rfl

theorem kernel_eq_finitePoissonFlow (E : Environment) (n B : ℕ) (t : ℝ)
    (q r : FiniteTwo n B) :
    kernel E n t q.val r.val = finitePoissonFlow (bound E n) (finiteStep E n B) t q r :=
  poissonEvolution_eq_finitePoissonFlow _ _ _ Subtype.val
    (fun m => matrixPower_eq_finite E n B m) t q r

theorem kernel_eq_finite_exp (E : Environment) (n B : ℕ) (t : ℝ)
    (q r : FiniteTwo n B) :
    kernel E n t q.val r.val = NormedSpace.exp (t • finiteGenerator E n B) q r := by
  rw [kernel_eq_finitePoissonFlow, finitePoissonFlow_eq_exp_generator]
  rfl

end DetStructures.TwoDynamics
