module
public import KM.BilateralIntertwining

/-! The literal bilateral minimal killed-generator kernel is the
Karlin--McGregor determinant. Nested-box monotonicity is proved at the
independently defined generator level, without a killed-path premise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator
namespace KM.BilateralKilledKarlinMcGregor
open FiniteBoxComparison BilateralFiniteKarlinMcGregor

theorem matrixPower_nonneg {α : Type*} (p : α → α → ℝ) (hp : ∀ a b, 0 ≤ p a b)
    (m : ℕ) (a b : α) : 0 ≤ DetStructures.matrixPower p m a b := by
  induction m generalizing a with
  | zero => simp [DetStructures.matrixPower, DetStructures.delta]; positivity
  | succ m ih => exact tsum_nonneg (fun k => mul_nonneg (hp a k) (ih k))

theorem matrixPower_injection_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : Matrix α α ℝ) (q : Matrix β β ℝ)
    (hq : ∀ a b, 0 ≤ q a b)
    (e : α → β) (he : Function.Injective e) (hentry : ∀ a b, p a b = q (e a) (e b))
    (m : ℕ) (a b : α) :
    DetStructures.matrixPower p m a b ≤ DetStructures.matrixPower q m (e a) (e b) := by
  induction m generalizing a with
  | zero =>
    simp only [DetStructures.matrixPower, DetStructures.delta, he.eq_iff]
    split_ifs <;> norm_num
  | succ m ih =>
    simp only [DetStructures.matrixPower, tsum_fintype]
    calc
      _ ≤ ∑ k : α, q (e a) (e k) * DetStructures.matrixPower q m (e k) (e b) := by
        apply Finset.sum_le_sum
        intro k _
        rw [hentry]
        exact mul_le_mul_of_nonneg_left (ih k) (hq _ _)
      _ = ∑ k ∈ Finset.univ.image e,
          q (e a) k * DetStructures.matrixPower q m k (e b) := by
        rw [Finset.sum_image (fun _ _ _ _ h => he h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => mul_nonneg (hq _ _) (matrixPower_nonneg q hq m _ _))

theorem poisson_series_summable {α : Type*} [Fintype α] [DecidableEq α]
    (c t : ℝ) (p : Matrix α α ℝ) (a b : α) :
    Summable (fun m : ℕ => (c * t) ^ m / (m.factorial : ℝ) *
      DetStructures.matrixPower p m a b) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((c * t) • p)
  have h' := ((Pi.hasSum.mp ((Pi.hasSum.mp h) a)) b)
  convert h'.summable using 1
  funext m
  simp only [matrixPower_finite, smul_pow, Matrix.smul_apply, smul_eq_mul]
  ring

/-- An exact principal submatrix of a finite Metzler generator has an
entrywise smaller nonnegative-time exponential along its injection. -/
theorem exp_injection_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℝ) (D : Matrix β β ℝ)
    (hD : ∀ a b, a ≠ b → 0 ≤ D a b) (e : α → β) (he : Function.Injective e)
    (hentry : ∀ a b, A a b = D (e a) (e b))
    (t : ℝ) (ht : 0 ≤ t) (a b : α) :
    NormedSpace.exp (t • A) a b ≤ NormedSpace.exp (t • D) (e a) (e b) := by
  let c : ℝ := 1 + ∑ k, |D k k|
  have hc : 0 < c := by dsimp [c]; positivity
  let p : Matrix α α ℝ := 1 + c⁻¹ • A
  let q : Matrix β β ℝ := 1 + c⁻¹ • D
  have hq (i j : β) : 0 ≤ q i j := by
    dsimp [q]
    simp only [Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      have hs := Finset.single_le_sum (s := Finset.univ) (f := fun k => |D k k|)
        (fun k _ => abs_nonneg (D k k)) (Finset.mem_univ i)
      have hab := neg_abs_le (D i i)
      have hb : -c ≤ D i i := by dsimp [c]; linarith
      have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le)
      have hh : c⁻¹ * (-c) = -1 := by field_simp
      rw [hh] at hm
      linarith
    · simp only [hij, ite_false, zero_add]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (hD i j hij)
  have hpq (i j : α) : p i j = q (e i) (e j) := by
    simp [p, q, Matrix.one_apply, he.eq_iff, hentry]
  have hgA : c • (p - 1) = A := by
    dsimp [p]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hgD : c • (q - 1) = D := by
    dsimp [q]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [← hgA, ← hgD, ← poissonEvolution_finite, ← poissonEvolution_finite]
  unfold DetStructures.poissonEvolution
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply Summable.tsum_le_tsum
  · intro m
    exact mul_le_mul_of_nonneg_left
      (matrixPower_injection_le p q hq e he hpq m a b)
      (div_nonneg (pow_nonneg (mul_nonneg hc.le ht) _) (Nat.cast_nonneg _))
  · exact poisson_series_summable c t p a b
  · exact poisson_series_summable c t q (e a) (e b)

/-- Coordinate-preserving inclusion of signed boxes. -/
def siteEmbed {B C : ℕ} (hBC : B ≤ C) (i : Fin (2 * B + 1)) : Fin (2 * C + 1) :=
  ⟨i.val + (C - B), by have := i.isLt; omega⟩

theorem siteEmbed_injective {B C : ℕ} (hBC : B ≤ C) :
    Function.Injective (siteEmbed hBC) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [siteEmbed] at this
  omega

@[simp] theorem boxSite_siteEmbed {B C : ℕ} (hBC : B ≤ C) (i : Fin (2 * B + 1)) :
    boxSite C (siteEmbed hBC i) = boxSite B i := by
  dsimp [boxSite, siteEmbed]
  omega

def configEmbed {n B C : ℕ} (hBC : B ≤ C) (a : BoxConfig n B) : BoxConfig n C :=
  fun i => siteEmbed hBC (a i)

theorem configEmbed_injective {n B C : ℕ} (hBC : B ≤ C) :
    Function.Injective (@configEmbed n B C hBC) := by
  intro a b h
  funext i
  exact siteEmbed_injective hBC (congrFun h i)

@[simp] theorem boxConfig_configEmbed {n B C : ℕ} (hBC : B ≤ C) (a : BoxConfig n B) :
    boxConfig (configEmbed hBC a) = boxConfig a := by
  funext i
  exact boxSite_siteEmbed hBC (a i)

theorem killedGenerator_embed (R : Rates) (dual : Bool) {n B C : ℕ} (hBC : B ≤ C)
    (a b : BoxConfig n B) :
    killedGenerator R dual n B a b =
      killedGenerator R dual n C (configEmbed hBC a) (configEmbed hBC b) := by
  simp only [killedGenerator, boxConfig_configEmbed, (configEmbed_injective hBC).eq_iff]

theorem killed_exp_embed_le (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (dual : Bool) {n B C : ℕ} (hBC : B ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (a b : BoxConfig n B) :
    NormedSpace.exp (t • killedGenerator R dual n B) a b ≤
      NormedSpace.exp (t • killedGenerator R dual n C) (configEmbed hBC a) (configEmbed hBC b) :=
  exp_injection_le _ _ (killedGenerator_offdiag_nonneg R hR hL dual n C)
    (configEmbed hBC) (configEmbed_injective hBC) (killedGenerator_embed R dual hBC) t ht a b

/-- A source endpoint outside the finite box cannot be selected by the literal
endpoint sum, including when the other endpoint remains in the box. -/
theorem finiteKilled_zero_left (R : Rates) (dual : Bool) {n : ℕ} (B : ℕ) (t : ℝ)
    (x y : Chamber R.lattice n)
    (hx : ¬ ∀ i, -(B : ℤ) ≤ (x.val i).val ∧ (x.val i).val ≤ B) :
    finiteKilled R dual B t x y = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hx
  have hbad (a : BoxConfig n B) : ¬ ∀ j, boxConfig a j = (x.val j).val := by
    intro ha
    have hb := boxSite_bounds B (a i)
    exact hi (ha i ▸ hb)
  simp [finiteKilled, hbad]

theorem finiteKilled_zero_right (R : Rates) (dual : Bool) {n : ℕ} (B : ℕ) (t : ℝ)
    (x y : Chamber R.lattice n)
    (hy : ¬ ∀ i, -(B : ℤ) ≤ (y.val i).val ∧ (y.val i).val ≤ B) :
    finiteKilled R dual B t x y = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hy
  have hbad (b : BoxConfig n B) : ¬ ∀ j, boxConfig b j = (y.val j).val := by
    intro hb
    have ha := boxSite_bounds B (b i)
    exact hi (hb i ▸ ha)
  simp [finiteKilled, hbad]

/-- Genuine nested-box monotonicity of the independently defined killed
finite generator, proved by injection comparison of nonnegative powers. -/
theorem finiteKilled_monotone {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x y : Chamber R.lattice n) : Monotone (fun B : ℕ => finiteKilled R dual B t x y) := by
  intro B C hBC
  dsimp only
  by_cases hx : ∀ i, -(B : ℤ) ≤ (x.val i).val ∧ (x.val i).val ≤ B
  · by_cases hy : ∀ i, -(B : ℤ) ≤ (y.val i).val ∧ (y.val i).val ≤ B
    · let a : BoxConfig n B := (chamberInBox R x hx).val
      let b : BoxConfig n B := (chamberInBox R y hy).val
      have ha (i : Fin n) : boxConfig a i = (x.val i).val := chamberInBox_site R x hx i
      have hb (i : Fin n) : boxConfig b i = (y.val i).val := chamberInBox_site R y hy i
      have hca (i : Fin n) : boxConfig (configEmbed hBC a) i = (x.val i).val := by
        rw [boxConfig_configEmbed]; exact ha i
      have hcb (i : Fin n) : boxConfig (configEmbed hBC b) i = (y.val i).val := by
        rw [boxConfig_configEmbed]; exact hb i
      rw [FiniteKarlinMcGregor.finiteKilled_entry R dual B t x y a b ha hb,
        FiniteKarlinMcGregor.finiteKilled_entry R dual C t x y
          (configEmbed hBC a) (configEmbed hBC b) hca hcb]
      exact killed_exp_embed_le R hR hL dual hBC t ht a b
    · rw [finiteKilled_zero_right R dual B t x y hy]
      exact finiteKilled_nonneg R hR hL dual C t ht x y
  · rw [finiteKilled_zero_left R dual B t x y hx]
    exact finiteKilled_nonneg R hR hL dual C t ht x y

/-- Continuity of the actual determinant gives an independent real limit of
finite killed entries after source one-particle finiteness is proved. -/
theorem finiteKilled_tendsto {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) (dual : Bool)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    Tendsto (fun B : ℕ => finiteKilled R dual B t x y) atTop (𝓝 (kmDet R dual t x y)) := by
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun B i j =>
    finiteTransition R dual B t (x.val i).val (y.val j).val
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => transition R dual t (x.val i) (y.val j)
  have hA : Tendsto A atTop (𝓝 D) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      BilateralMinimalSemigroup.finiteTransition_tendsto hR hL hN dual t ht (x.val i) (y.val j)
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp hA
  simpa only [A, D, Function.comp_def, id_eq, finiteKilled_eq_det R hL, kmDet] using hd

                                                                            
                                                                        
                                                  
theorem killedKMIdentity {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (hN : NaturalBilateral R) : KilledKMIdentity R := by
  intro dual n t ht x y
  have hlim := finiteKilled_tendsto hR hL hN dual n t ht x y
  refine ⟨BilateralIntertwining.kmDet_nonneg R hR hL hN dual n t ht x y, ?_⟩
  exact iSup_eq_of_tendsto
    (fun B C hBC => ENNReal.ofReal_le_ofReal (finiteKilled_monotone hR hL dual n t ht x y hBC))
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim)

end KM.BilateralKilledKarlinMcGregor
