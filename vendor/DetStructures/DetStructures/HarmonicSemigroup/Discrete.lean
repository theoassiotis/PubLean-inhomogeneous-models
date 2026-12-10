module
public import DetStructures.HarmonicSemigroup.Generator
                                                                        
                                                                   
                                                                          
                                                           
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.HS
theorem h_zero_of_not_injective (E : Environment) {N : ℕ} (x : Fin N → ℕ)
    (hx : ¬ Function.Injective x) : harmonicDet E x = 0 := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i, j, he, hij⟩ := hx
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [he]

noncomputable def chamberH (E : Environment) {N : ℕ} (x : Fin N → ℕ) : ℝ :=
  if StrictMono x then harmonicDet E x else 0

theorem chamberH_jump (E : Environment) {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) (i : Fin N) :
    chamberH E (KM.rowJump x i) = harmonicDet E (KM.rowJump x i) := by
  unfold chamberH
  split_ifs with hy
  · rfl
  · have hn : ¬ Function.Injective (KM.rowJump x i) :=
      fun hi => hy ((KM.rowJump_monotone x hx i).strictMono_of_injective hi)
    exact (h_zero_of_not_injective E _ hn).symm

theorem scanStep_chamberH_hasSum (E : Environment) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) :
    HasSum (fun y => KM.scanStep E x y * chamberH E y) (harmonicDet E x) := by
  have hd (z : Fin N → ℕ) : HasSum (fun y => delta z y * chamberH E y) (chamberH E z) := by
    convert! hasSum_ite_eq z (chamberH E z) using 1
    funext y
    by_cases hy : y = z
    · subst y; simp [delta]
    · simp [delta, hy, Ne.symm hy]
  have hi (i : Fin N) := ((hd x).mul_left (1 - E.rate (x i) * (E.upper + 1)⁻¹)).add
    ((hd (KM.rowJump x i)).mul_left (E.rate (x i) * (E.upper + 1)⁻¹))
  have hs := ((hd x).add (hasSum_sum (s := Finset.univ) (fun i _ => hi i))).div_const (N + 1 : ℕ)
  have hxx : chamberH E x = harmonicDet E x := by simp [chamberH, hx]
  have hv : (chamberH E x + ∑ i : Fin N,
      ((1 - E.rate (x i) * (E.upper + 1)⁻¹) * chamberH E x +
        (E.rate (x i) * (E.upper + 1)⁻¹) * chamberH E (KM.rowJump x i))) / (N + 1 : ℕ) = harmonicDet E x := by
    simp only [hxx, chamberH_jump E x hx]
    have he (i : Fin N) :
        (1 - E.rate (x i) * (E.upper + 1)⁻¹) * harmonicDet E x +
          (E.rate (x i) * (E.upper + 1)⁻¹) * harmonicDet E (KM.rowJump x i) =
        harmonicDet E x + (E.upper + 1)⁻¹ * (E.rate (x i) * (harmonicDet E (KM.rowJump x i) - harmonicDet E x)) := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_birth_generator_zero E]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero,
      Nat.cast_add, Nat.cast_one]
    have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hv] at hs
  convert! hs using 1
  funext y
  unfold KM.scanStep
  rw [div_mul_eq_mul_div, add_mul, Finset.sum_mul]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- One-step harmonicity for the actual killed chamber matrix and recursive h. -/
theorem killedStep_h_hasSum (E : Environment) {n : ℕ} (x : W n) :
    HasSum (fun y : W n => KM.killedStep E x y * h E n y.val) (h E n x.val) := by
  have hs := scanStep_chamberH_hasSum E x.val x.property
  have hz (y : Row n) (hy : y ∉ Set.range (Subtype.val : W n → Row n)) :
      KM.scanStep E x.val y * chamberH E y = 0 := by
    have hyn : ¬ StrictMono y := fun hh => hy ⟨⟨y, hh⟩, rfl⟩
    simp [chamberH, hyn]
  have hsub := (Subtype.val_injective.hasSum_iff hz).mpr hs
  convert hsub using 1
  · funext y
    dsimp only [Function.comp_apply]
    simp only [KM.killedStep, chamberH, ite_eq_left y.property, harmonicDet_eq_h E y.val y.property]
  · exact (harmonicDet_eq_h E x.val x.property).symm

/-- The h-transform of the actual killed discrete chain. -/
def doobStep (E : Environment) {n : ℕ} (x y : W n) : ℝ :=
  h E n y.val / h E n x.val * KM.killedStep E x y

theorem doobStep_countingProbability (E : Environment) {n : ℕ} (x : W n) :
    CountingProbability (doobStep E x) := by
  have hx := (h_pos E x.val x.property).ne'
  have hs : HasSum (doobStep E x) 1 := by
    convert (killedStep_h_hasSum E x).mul_right (h E n x.val)⁻¹ using 1
    · funext y
      unfold doobStep
      ring
    · simp only [mul_inv_cancel₀ hx]
  refine ⟨?_, hs.summable, hs.tsum_eq⟩
  intro y
  exact mul_nonneg (div_nonneg (h_pos E y.val y.property).le (h_pos E x.val x.property).le)
    (KM.scanStep_nonneg E x.val y.val)

/-- The discrete h-transform identity is proved for the actual recursive powers. -/
theorem doobStep_matrixPower (E : Environment) {n : ℕ} (m : ℕ) (x y : W n) :
    matrixPower (doobStep E) m x y =
      h E n y.val / h E n x.val * matrixPower (KM.killedStep E) m x y := by
  induction m generalizing x with
  | zero =>
    by_cases hxy : x = y
    · subst y
      simp [matrixPower, delta, (h_pos E x.val x.property).ne']
    · simp [matrixPower, delta, hxy]
  | succ m ih =>
    change (∑' z : W n, doobStep E x z * matrixPower (doobStep E) m z y) =
      h E n y.val / h E n x.val * ∑' z : W n,
        KM.killedStep E x z * matrixPower (KM.killedStep E) m z y
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    rw [ih, doobStep]
    have hz := (h_pos E z.val z.property).ne'
    have hx := (h_pos E x.val x.property).ne'
    field_simp

/-- Exact h-transform correspondence after the literal Poissonization. -/
theorem doobStep_poissonEvolution (E : Environment) {n : ℕ} (t : ℝ) (x y : W n) :
    poissonEvolution (KM.jointClock E n) (doobStep E) t x y =
      h E n y.val / h E n x.val * KM.killedKernel E n t x y := by
  unfold KM.killedKernel poissonEvolution
  simp_rw [doobStep_matrixPower]
  have heq : (fun m : ℕ => (KM.jointClock E n * t) ^ m / (m.factorial : ℝ) *
      (h E n y.val / h E n x.val * matrixPower (KM.killedStep E) m x y)) =
      (fun m => h E n y.val / h E n x.val * ((KM.jointClock E n * t) ^ m /
        (m.factorial : ℝ) * matrixPower (KM.killedStep E) m x y)) := by funext m; ring
  rw [heq, tsum_mul_left]
  ring

end DetStructures.HS
