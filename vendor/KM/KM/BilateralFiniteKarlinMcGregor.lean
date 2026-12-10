module

public import KM.FiniteKarlinMcGregor
public import KM.RateLemmas

/-! Finite signed-box Karlin--McGregor algebra on the bilateral lattice.
The literal killed matrix retains all outgoing diagonal losses. Positivity is
proved from its actual finite Metzler generator, without a path-law input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace KM.BilateralFiniteKarlinMcGregor
open FiniteKarlinMcGregor FiniteBoxComparison

theorem boxSite_strictMono (B : ℕ) : StrictMono (boxSite B) := by
  intro i j hij
  dsimp [boxSite]
  exact sub_lt_sub_right (by exact_mod_cast hij) _

def liveEmbed {n B : ℕ} (x : Increasing n (2 * B + 1)) : BoxConfig n B := x.val

theorem liveEmbed_injective (n B : ℕ) : Function.Injective (@liveEmbed n B) :=
  Subtype.val_injective

theorem valid_iff_range_liveEmbed (R : Rates) (hL : R.lattice = .bilateral)
    {n B : ℕ} (a : BoxConfig n B) :
    validConfig R (boxConfig a) ↔ a ∈ Set.range (@liveEmbed n B) := by
  constructor
  · intro ha
    refine ⟨⟨a, ?_⟩, rfl⟩
    intro i j hij
    exact (boxSite_strictMono B).lt_iff_lt.mp (ha.1 hij)
  · rintro ⟨x, rfl⟩
    exact ⟨(boxSite_strictMono B).comp x.property, fun _ => Or.inl hL⟩

def liveDiag (R : Rates) (dual : Bool) {B : ℕ} (i : Fin (2 * B + 1)) : ℝ :=
  -((activeRates R dual).birth (boxSite B i) + (activeRates R dual).death (boxSite B i))
def liveUp (R : Rates) (dual : Bool) {B : ℕ} (i : Fin (2 * B + 1)) : ℝ :=
  (activeRates R dual).birth (boxSite B i)
def liveDown (R : Rates) (dual : Bool) {B : ℕ} (i : Fin (2 * B + 1)) : ℝ :=
  (activeRates R dual).death (boxSite B i)

theorem boxGenerator_eq_neighbor (R : Rates) (hL : R.lattice = .bilateral)
    (dual : Bool) (B : ℕ) :
    boxGenerator R dual B = neighborMatrix (2 * B + 1)
      (liveDiag R dual) (liveUp R dual) (liveDown R dual) := by
  ext i j
  have hi : InLattice R.lattice (boxSite B i) := Or.inl hL
  have hj : InLattice R.lattice (boxSite B j) := Or.inl hL
  simp only [boxGenerator, generator, hi, hj, and_self, ↓reduceIte, neighborMatrix,
    liveDiag, liveUp, liveDown, delta, DetStructures.delta]
  dsimp [boxSite]
  split_ifs <;> first | omega | ring

/-- A common spatial translation leaves the Kronecker delta unchanged. -/
theorem delta_shift {n : ℕ} (a b : Fin n → ℤ) (B : ℕ) :
    delta (fun i => a i - B) (fun i => b i - B) = delta a b := by
  have h : (fun i => a i - (B : ℤ)) = (fun i => b i - B) ↔ a = b := by
    constructor
    · intro he
      funext i
      exact sub_left_injective (congrFun he i)
    · rintro rfl; rfl
  simp [delta, DetStructures.delta, h]

theorem delta_update_shift {n : ℕ} (a b : Fin n → ℤ) (B : ℕ) (i : Fin n) (d : ℤ) :
    delta (Function.update (fun k => a k - B) i (a i - B + d)) (fun k => b k - B) =
      delta (Function.update a i (a i + d)) b := by
  have he : Function.update (fun k => a k - (B : ℤ)) i (a i - B + d) =
      fun k => Function.update a i (a i + d) k - B := by
    funext k
    by_cases h : k = i <;> simp [h]
    ring
  rw [he, delta_shift]

theorem killedGenerator_live (R : Rates) (hL : R.lattice = .bilateral)
    (dual : Bool) (n B : ℕ) (x y : Increasing n (2 * B + 1)) :
    killedGenerator R dual n B (liveEmbed x) (liveEmbed y) =
      neighborChamberGenerator n (2 * B + 1)
        (liveDiag R dual) (liveUp R dual) (liveDown R dual) x y := by
  have hx : validConfig R (boxConfig (liveEmbed x)) :=
    (valid_iff_range_liveEmbed R hL _).mpr ⟨x, rfl⟩
  have hy : validConfig R (boxConfig (liveEmbed y)) :=
    (valid_iff_range_liveEmbed R hL _).mpr ⟨y, rfl⟩
  have heq : integerRow x = integerRow y ↔ x = y := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      apply Fin.ext
      have hi : ((x.val i).val : ℤ) = ((y.val i).val : ℤ) := congrFun h i
      exact_mod_cast hi
    · rintro rfl; rfl
  have hshift (a : Increasing n (2 * B + 1)) :
      boxConfig (liveEmbed a) = fun i => integerRow a i - B := rfl
  simp only [killedGenerator, hx, hy, and_self, ↓reduceIte,
    (liveEmbed_injective n B).eq_iff, neighborChamberGenerator,
    liveDiag, liveUp, liveDown]
  rw [hshift x, hshift y]
  have hdown (i : Fin n) :
      delta (Function.update (integerRow x) i (integerRow x i - 1)) (integerRow y) =
        delta (Function.update (fun k => integerRow x k - (B : ℤ)) i
          (integerRow x i - B - 1)) (fun k => integerRow y k - B) := by
    simpa only [sub_eq_add_neg] using
      (delta_update_shift (integerRow x) (integerRow y) B i (-1)).symm
  simp only [hdown, ← delta_update_shift (integerRow x) (integerRow y) B,
    ← delta_shift (integerRow x) (integerRow y) B]
  simp only [delta, DetStructures.delta]
  have hs : (fun i => integerRow x i - (B : ℤ)) =
      (fun i => integerRow y i - B) ↔ x = y := by
    constructor
    · intro h
      apply heq.mp
      funext i
      exact sub_left_injective (congrFun h i)
    · rintro rfl; rfl
  have hn (i : Fin n) (d : ℤ) (hd : d = 1 ∨ d = -1) :
      Function.update (fun k => integerRow x k - (B : ℤ)) i
        (integerRow x i - B + d) ≠ (fun k => integerRow x k - B) := by
    intro h
    have hi := congrFun h i
    simp only [Function.update_self] at hi
    rcases hd with rfl | rfl <;> omega
  by_cases hxy : x = y
  · subst y
    simp only [ite_true, ite_eq_right (hn _ 1 (Or.inl rfl)),
      mul_one, mul_zero, add_zero]
    simp only [show ∀ i, integerRow x i - (B : ℤ) - 1 = integerRow x i - B + (-1) by intro i; omega,
      ite_eq_right (hn _ (-1) (Or.inr rfl)), mul_zero, add_zero]
    rw [Finset.sum_neg_distrib]
    rfl
  · simp only [ite_eq_right hxy, ite_eq_right (mt hs.mp hxy), mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_ite, mul_one, mul_zero, eq_comm (a := fun k => integerRow y k - (B : ℤ))]
    simp only [sub_eq_add_neg]
    rfl

theorem killed_exp_live (R : Rates) (hL : R.lattice = .bilateral)
    (dual : Bool) (n B : ℕ) (t : ℝ) (x y : Increasing n (2 * B + 1)) :
    NormedSpace.exp (t • killedGenerator R dual n B) (liveEmbed x) (liveEmbed y) =
      NormedSpace.exp (t • neighborChamberGenerator n (2 * B + 1)
        (liveDiag R dual) (liveUp R dual) (liveDown R dual)) x y := by
  apply exp_restrict _ _ liveEmbed (liveEmbed_injective n B)
    (killedGenerator_live R hL dual n B) _ t x y
  intro i a ha
  have hb : ¬ validConfig R (boxConfig a) := mt (valid_iff_range_liveEmbed R hL a).mp ha
  simp [killedGenerator, hb]

theorem finiteTransition_box_entry (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (i j : Fin (2 * B + 1)) :
    finiteTransition R dual B t (boxSite B i) (boxSite B j) =
      NormedSpace.exp (t • boxGenerator R dual B) i j := by
  simp [finiteTransition, (boxSite_injective B).eq_iff, ite_and]

theorem killed_exp_det_finiteTransition (R : Rates) (hL : R.lattice = .bilateral)
    (dual : Bool) (n B : ℕ) (t : ℝ) (x y : Increasing n (2 * B + 1)) :
    NormedSpace.exp (t • killedGenerator R dual n B) (liveEmbed x) (liveEmbed y) =
      Matrix.det (fun i j => finiteTransition R dual B t
        (boxSite B (x.val i)) (boxSite B (y.val j))) := by
  rw [killed_exp_live R hL, neighbor_exp_det]
  simp_rw [finiteTransition_box_entry, boxGenerator_eq_neighbor R hL]

/-- An actual signed-box label for any endpoint whose coordinates lie inside it. -/
def chamberInBox (R : Rates) {n B : ℕ} (x : Chamber R.lattice n)
    (hx : ∀ i, -(B : ℤ) ≤ (x.val i).val ∧ (x.val i).val ≤ B) :
    Increasing n (2 * B + 1) := by
  let f : Fin n → Fin (2 * B + 1) := fun i =>
    ⟨((x.val i).val + (B : ℤ)).toNat, by have := hx i; omega⟩
  refine ⟨f, ?_⟩
  intro i j hij
  have h := x.property hij
  have hi := hx i
  have hj := hx j
  change (x.val i).val < (x.val j).val at h
  change (f i).val < (f j).val
  dsimp [f]
  omega

theorem chamberInBox_site (R : Rates) {n B : ℕ} (x : Chamber R.lattice n)
    (hx : ∀ i, -(B : ℤ) ≤ (x.val i).val ∧ (x.val i).val ≤ B) (i : Fin n) :
    boxSite B ((chamberInBox R x hx).val i) = (x.val i).val := by
  have := hx i
  dsimp [chamberInBox, boxSite]
  omega

theorem finiteKilled_eq_det_inBox (R : Rates) (hL : R.lattice = .bilateral)
    (dual : Bool) {n : ℕ} (B : ℕ) (t : ℝ) (x y : Chamber R.lattice n)
    (hx : ∀ i, -(B : ℤ) ≤ (x.val i).val ∧ (x.val i).val ≤ B)
    (hy : ∀ i, -(B : ℤ) ≤ (y.val i).val ∧ (y.val i).val ≤ B) :
    finiteKilled R dual B t x y =
      Matrix.det (fun i j => finiteTransition R dual B t (x.val i).val (y.val j).val) := by
  rw [finiteKilled_entry R dual B t x y
    (liveEmbed (chamberInBox R x hx)) (liveEmbed (chamberInBox R y hy))
    (chamberInBox_site R x hx) (chamberInBox_site R y hy),
    killed_exp_det_finiteTransition R hL]
  simp_rw [chamberInBox_site]

/-- Every label in the signed box lies between its two endpoints. -/
theorem boxSite_bounds (B : ℕ) (i : Fin (2 * B + 1)) :
    -(B : ℤ) ≤ boxSite B i ∧ boxSite B i ≤ B := by
  have := i.isLt
  dsimp [boxSite]
  constructor <;> omega

theorem finiteTransition_zero_row (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (x y : ℤ) (hx : ∀ i : Fin (2 * B + 1), boxSite B i ≠ x) :
    finiteTransition R dual B t x y = 0 := by
  simp [finiteTransition, hx]

theorem finiteTransition_zero_column (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (x y : ℤ) (hy : ∀ i : Fin (2 * B + 1), boxSite B i ≠ y) :
    finiteTransition R dual B t x y = 0 := by
  simp [finiteTransition, hy]

/-- The finite signed-box identity also holds for endpoints outside the box:
both sides vanish through a missing row or column. -/
theorem finiteKilled_eq_det (R : Rates) (hL : R.lattice = .bilateral)
    (dual : Bool) {n : ℕ} (B : ℕ) (t : ℝ) (x y : Chamber R.lattice n) :
    finiteKilled R dual B t x y =
      Matrix.det (fun i j => finiteTransition R dual B t (x.val i).val (y.val j).val) := by
  by_cases hx : ∀ i, -(B : ℤ) ≤ (x.val i).val ∧ (x.val i).val ≤ B
  · by_cases hy : ∀ i, -(B : ℤ) ≤ (y.val i).val ∧ (y.val i).val ≤ B
    · exact finiteKilled_eq_det_inBox R hL dual B t x y hx hy
    · obtain ⟨j, hj⟩ := not_forall.mp hy
      have hmiss (a : Fin (2 * B + 1)) : boxSite B a ≠ (y.val j).val := by
        intro h
        exact hj (h ▸ boxSite_bounds B a)
      have hzero : finiteKilled R dual B t x y = 0 := by
        have hbad (b : BoxConfig n B) : ¬ (∀ i, boxConfig b i = (y.val i).val) := by
          intro hb
          exact hmiss (b j) (hb j)
        simp [finiteKilled, hbad]
      rw [hzero, Matrix.det_eq_zero_of_column_eq_zero j]
      intro i
      exact finiteTransition_zero_column R dual B t _ _ hmiss
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have hmiss (a : Fin (2 * B + 1)) : boxSite B a ≠ (x.val i).val := by
      intro h
      exact hi (h ▸ boxSite_bounds B a)
    have hzero : finiteKilled R dual B t x y = 0 := by
      have hbad (a : BoxConfig n B) : ¬ (∀ j, boxConfig a j = (x.val j).val) := by
        intro ha
        exact hmiss (a i) (ha i)
      simp [finiteKilled, hbad]
    rw [hzero, Matrix.det_eq_zero_of_row_eq_zero i]
    intro j
    exact finiteTransition_zero_row R dual B t _ _ hmiss

/-- A finite real matrix with nonnegative off-diagonal entries has a
nonnegative exponential at every nonnegative time. The proof uses its actual
finite uniformization series and a concrete finite diagonal bound. -/
theorem exp_nonneg_of_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (t : ℝ) (ht : 0 ≤ t) (i j : ι) : 0 ≤ NormedSpace.exp (t • Q) i j := by
  let c : ℝ := 1 + ∑ a, |Q a a|
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hbound (a : ι) : -c ≤ Q a a := by
    have hsum := Finset.single_le_sum (s := Finset.univ) (f := fun b => |Q b b|)
      (fun b _ => abs_nonneg (Q b b)) (Finset.mem_univ a)
    have habs := neg_abs_le (Q a a)
    dsimp [c]
    linarith
  let p : Matrix ι ι ℝ := 1 + c⁻¹ • Q
  have hp (a b : ι) : 0 ≤ p a b := by
    dsimp [p]
    simp only [Matrix.one_apply]
    by_cases hab : a = b
    · subst b
      simp only [ite_true]
      have := (mul_le_mul_of_nonneg_left (hbound a) (inv_nonneg.mpr hc.le))
      have he : c⁻¹ * (-c) = -1 := by field_simp
      rw [he] at this
      linarith
    · simp only [ite_false, zero_add, hab]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (hQ a b hab)
  have hpow (m : ℕ) (a b : ι) : 0 ≤ DetStructures.matrixPower p m a b := by
    induction m generalizing a with
    | zero => simp [DetStructures.matrixPower, DetStructures.delta]; positivity
    | succ m ih =>
      exact tsum_nonneg (fun k => mul_nonneg (hp a k) (ih k))
  have hgen : c • (p - 1) = Q := by
    dsimp [p]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [← hgen, ← poissonEvolution_finite]
  unfold DetStructures.poissonEvolution
  exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun m =>
    mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hc.le ht) _) (Nat.cast_nonneg _))
      (hpow m i j))

theorem active_birth_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (dual : Bool) (x : ℤ) :
    0 ≤ (activeRates R dual).birth x := by
  cases dual
  · exact (hR.birth_pos (Or.inl hL)).le
  · exact (hR.death_pos (Or.inl hL) (Or.inl hL)).le

theorem active_death_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (dual : Bool) (x : ℤ) :
    0 ≤ (activeRates R dual).death x := by
  cases dual
  · exact (hR.death_pos (Or.inl hL) (Or.inl hL)).le
  · exact (hR.birth_pos (Or.inl hL)).le

theorem killedGenerator_offdiag_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (dual : Bool) (n B : ℕ)
    (a b : BoxConfig n B) (hab : a ≠ b) :
    0 ≤ killedGenerator R dual n B a b := by
  unfold killedGenerator
  split_ifs
  · apply Finset.sum_nonneg
    intro i _
    apply add_nonneg
    · split_ifs
      · exact active_birth_nonneg R hR hL dual _
      · exact le_rfl
    · split_ifs
      · exact active_death_nonneg R hR hL dual _
      · exact le_rfl
  · exact le_rfl

/-- Actual finite killed entries are nonnegative; no path interpretation or
natural-boundary assumption is supplied to this proof. -/
theorem finiteKilled_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (dual : Bool) {n : ℕ} (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    0 ≤ finiteKilled R dual B t x y := by
  unfold finiteKilled
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact exp_nonneg_of_offdiag _ (killedGenerator_offdiag_nonneg R hR hL dual n B) t ht a b
  · exact le_rfl

theorem finiteTransition_det_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (dual : Bool) {n : ℕ} (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    0 ≤ Matrix.det (fun i j => finiteTransition R dual B t (x.val i).val (y.val j).val) := by
  rw [← finiteKilled_eq_det R hL]
  exact finiteKilled_nonneg R hR hL dual B t ht x y

end KM.BilateralFiniteKarlinMcGregor
