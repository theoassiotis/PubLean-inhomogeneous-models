module

public import InhomogeneousModels.HeightDualityEnvironment
public import InhomogeneousModels.HeightDualityDiscreteSlots
public import InhomogeneousModels.HeightDualityBirthWindowExtension

/-! Shifted column formulas for the literal (4) and (5) slot weights. -/
@[expose] public section

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality

open FiniteColumn

/-- The already-updated column that supplies a push. The left boundary
has the zero floor after removing its packed offset. -/
def previousColumn (x : StableArray) (i : ℕ) : FiniteColumn :=
  if i = 0 then HeightDualityBirthWindow.zeroColumn else column x (i-1)

@[simp] theorem previousColumn_height (x : StableArray) (i : ℕ) :
    previousColumn (height x) i = (previousColumn x i).transpose := by
  by_cases hi : i = 0 <;> simp [previousColumn, hi, column_height]

/-- The triangular slot at column i and shifted level r. -/
def physicalSlot (i r : ℕ) {N : ℕ} (hN : i+r < N) : Slot N :=
  ⟨⟨i+r,hN⟩,⟨i,by change i < i+r+1; omega⟩⟩

theorem physicalSlot_position (x : StableArray) (i r : ℕ) {N : ℕ}
    (hN : i+r < N) :
    (x.val.truncate N).val (physicalSlot i r hN).1 (physicalSlot i r hN).2 = i + (column x i).value r :=
  particle_eq_columnValue x.val i r

theorem physicalSlot_cap (x : StableArray) (i r : ℕ) {N : ℕ}
    (hN : i+r < N) :
    lowerRight (x.val.truncate N).val (physicalSlot i r hN) =
      if r = 0 then none else some (i + (column x i).value (r-1)) := by
  by_cases hr : r = 0
  · subst r
    simp [lowerRight,physicalSlot]
  · have he : i < i+r := by omega
    simp only [lowerRight,physicalSlot,Fin.val_mk,he,dite_true,hr,ite_false]
    congr 1
    have h := particle_eq_columnValue x.val i (r-1)
    change x.val.data (i+r-1) _ = i + columnValue x.val i (r-1)
    rw [← h]
    exact particle_congr x.val (n := i+r-1) (m := i+(r-1)) (by omega) (by rfl)

theorem physicalSlot_floor (x : StableArray) (i r : ℕ) {N : ℕ}
    (hN : i+r < N) :
    lowerLeftFloor (x.val.truncate N).val (physicalSlot i r hN) =
      i + (previousColumn x i).value r := by
  by_cases hi : i = 0
  · subst i
    simp [lowerLeftFloor,physicalSlot,previousColumn,HeightDualityBirthWindow.zeroColumn]
  · have hp : 0 < i := Nat.pos_of_ne_zero hi
    simp only [lowerLeftFloor,physicalSlot,Fin.val_mk,hp,dite_true,previousColumn,hi,ite_false]
    have h := particle_eq_columnValue x.val (i-1) r
    have he : x.val.data (i+r-1) ⟨i-1,by omega⟩ =
        x.val.data (i-1+r) ⟨i-1,by omega⟩ :=
      particle_congr x.val (n := i+r-1) (m := i-1+r) (by omega) (by rfl)
    change x.val.data (i+r-1) ⟨i-1,by omega⟩ + 1 = i+(column x (i-1)).value r
    change x.val.data (i+r-1) _ + 1 = i + columnValue x.val (i-1) r
    rw [he,h]
    change i - 1 + columnValue x.val (i-1) r + 1 = i + columnValue x.val (i-1) r
    omega

private theorem capAt_translate (i : ℕ) (cap : Option ℕ) (p : ℕ) :
    capAt (cap.map (fun q => i+q)) (i+p) = i + capAt cap p := by
  cases cap <;> simp [capAt,min_add_add_left]

private theorem delta_translate (i a b : ℕ) :
    (delta (i+a) (i+b) : ℝ) = delta a b := by
  simp [delta, Nat.add_left_cancel_iff]

/-- Literal Bernoulli cell factor with the packed offset restored. -/
theorem bernoulliSlotMass_eq_columnSlot (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x y : StableArray) (i r : ℕ) {N : ℕ} (hN : i+r < N) :
    bernoulliSlotMass (environmentRates θ h.continuous (i+r)) 1
      (x.val.truncate N).val (y.val.truncate N).val (physicalSlot i r hN) =
        bernoulliSlotFactor (fun c s => θ (i+c) (i+s))
          (column x i) (previousColumn y i) (column y i) r := by
  rw [bernoulliSlotMass_eq_clipped, physicalSlot_position,physicalSlot_position,
    physicalSlot_floor,physicalSlot_cap]
  unfold bernoulliClippedMass bernoulliSlotFactor
  simp only [environmentRates_atSite, one_mul, add_assoc]
  let cap := if r = 0 then none else some ((column y i).value (r-1))
  have hc : (if r = 0 then none else some (i + (column y i).value (r-1))) =
      cap.map (fun c => i+c) := by
    by_cases hr : r = 0 <;> simp [cap,hr]
  rw [hc, max_add_add_left, max_add_add_left, capAt_translate, capAt_translate,
    delta_translate,delta_translate]

private theorem geometricTail_eq_trialProduct (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (i r a b : ℕ) :
    geometricTail (geometricEnvironmentRates θ h (i+r)) 1 (i+a) (i+b) =
      ∏ c ∈ Finset.Ico a b, θ (i+c) (i+r) := by
  unfold geometricTail
  simp_rw [one_mul,geometricEnvironment_pass]
  exact (by simpa only [Nat.add_comm a i, Nat.add_comm b i] using
    (Finset.prod_Ico_add (fun c => θ c (i+r)) a b i).symm)

private theorem geometricMass_eq_trialProduct (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (i r a b : ℕ) (hab : a ≤ b) :
    geometricMass (geometricEnvironmentRates θ h (i+r)) 1 (i+a) (i+b) =
      (∏ c ∈ Finset.Ico a b, θ (i+c) (i+r)) * (1 - θ (i+b) (i+r)) := by
  rw [geometricMass, ite_eq_left (Nat.add_le_add_left hab i), geometricTail_eq_trialProduct]
  simp only [one_mul]
  rw [div_eq_mul_inv, ← one_div, geometricEnvironment_stop]

/-- Literal geometric cell factor with the packed offset restored and
with the old upper cap. The support hypotheses are the exact shifted
geometric range, not any contour condition. -/
theorem geometricSlotMass_eq_columnSlot (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x y : StableArray) (i r : ℕ) {N : ℕ} (hN : i+r < N)
    (hs : GeometricSupport (column x i) (previousColumn y i) (column y i)) :
    geometricSlotMass (geometricEnvironmentRates θ h (i+r)) 1
      (x.val.truncate N).val (y.val.truncate N).val (physicalSlot i r hN) =
        geometricSlotFactor (fun c s => θ (i+c) (i+s))
          (column x i) (previousColumn y i) (column y i) r := by
  rw [geometricSlotMass_eq_clipped, physicalSlot_position,physicalSlot_position,
    physicalSlot_floor,physicalSlot_cap,max_add_add_left]
  unfold geometricSlotFactor
  by_cases hr : r = 0
  · rw [ite_eq_left hr, geometricClippedMass, ite_eq_left (Or.inl hr)]
    exact geometricMass_eq_trialProduct θ h i r _ _ (hs.floor r)
  · rw [ite_eq_right hr, geometricClippedMass]
    have hc := hs.cap (r-1)
    rw [show r-1+1 = r by omega] at hc
    rcases lt_or_eq_of_le hc with hlt | heq
    · rw [ite_eq_left (Nat.add_lt_add_left hlt i), ite_eq_left (Or.inr hlt)]
      exact geometricMass_eq_trialProduct θ h i r _ _ (hs.floor r)
    · rw [ite_eq_right (by omega : ¬i+(column y i).value r < i+(column x i).value (r-1)),
        ite_eq_left (congrArg (i+·) heq), ite_eq_right (by omega :
          ¬(r = 0 ∨ (column y i).value r < (column x i).value (r-1))), mul_one,
        geometricTail_eq_trialProduct, heq]

end InhomogeneousModels.HeightDuality
