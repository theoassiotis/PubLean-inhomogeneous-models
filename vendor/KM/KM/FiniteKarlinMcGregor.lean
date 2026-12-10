module

public import KM.Semigroups
public import KM.FiniteBoxComparison
public import DetStructures.KarlinMcGregor.MinorSemigroup

                                                                           
                                                                      
                                                                       
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace KM.FiniteKarlinMcGregor
abbrev Increasing := DetStructures.KM.MinorSemigroup.Chamber
abbrev delta := @DetStructures.delta

                                                                           
                                          
theorem det_delta_ordered {α : Type*} [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (hx : StrictMono x) (hy : StrictMono y) :
    Matrix.det (fun i j => delta (x i) (y j)) = delta x y := by
  rw [Matrix.det_apply']
  have hzero (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
      (∏ i, delta (x (σ i)) (y i)) = 0 := by
    by_contra hprod
    have heq (i : Fin n) : x (σ i) = y i := by
      by_contra hne
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta, DetStructures.delta, hne]))
    have hm : StrictMono σ := by
      intro i j hij
      apply hx.lt_iff_lt.mp
      rw [heq, heq]
      exact hy hij
    exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    by_cases hxy : x = y
    · subst y
      simp [delta, DetStructures.delta]
    · rw [show delta x y = 0 by simp [delta, DetStructures.delta, hxy]]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! h
        exact hxy (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta, DetStructures.delta, hi])
  · intro σ _ hσ
    rw [hzero σ hσ, mul_zero]
  · simp

/-- Colliding weakly ordered rows have zero determinant. -/
theorem det_delta_monotone {α : Type*} [LinearOrder α] {n : ℕ}
    (x y : Fin n → α) (hx : Monotone x) (hy : StrictMono y) :
    Matrix.det (fun i j => delta (x i) (y j)) = delta x y := by
  by_cases hs : StrictMono x
  · exact det_delta_ordered x y hs hy
  · have hn : ¬ Function.Injective x := fun hi => hs (hx.strictMono_of_injective hi)
    obtain ⟨i, j, heq, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      simpa only [Function.Injective, not_forall, exists_prop] using hn
    rw [Matrix.det_zero_of_row_eq hne (by funext k; rw [heq])]
    have hxy : x ≠ y := by rintro rfl; exact hs hy
    simp [delta, DetStructures.delta, hxy]

def integerRow {n m : ℕ} (x : Increasing n m) : Fin n → ℤ := fun i => (x.val i).val

theorem integerRow_strictMono {n m : ℕ} (x : Increasing n m) : StrictMono (integerRow x) := by
  intro i j hij
  dsimp only [integerRow]
  exact_mod_cast x.property hij

/-- Moving one coordinate by one lattice unit preserves weak order. -/
theorem update_neighbor_monotone {n : ℕ} (x : Fin n → ℤ) (hx : StrictMono x)
    (i : Fin n) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    Monotone (Function.update x i (x i + d)) := by
  intro j k hjk
  rcases lt_or_eq_of_le hjk with hjk | rfl
  · have h := hx hjk
    by_cases hji : j = i <;> by_cases hki : k = i <;>
      simp_all <;> omega
  · exact le_rfl

/-- A general tridiagonal matrix with independent retained diagonal. -/
def neighborMatrix (m : ℕ) (diag up down : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => diag i * delta (i.val : ℤ) (j.val : ℤ) +
    up i * delta ((i.val : ℤ) + 1) (j.val : ℤ) +
    down i * delta ((i.val : ℤ) - 1) (j.val : ℤ)

/-- Independent one-coordinate moves, with collisions removed by the strict
chamber. This definition includes the full sum of retained diagonal terms. -/
def neighborChamberGenerator (n m : ℕ) (diag up down : Fin m → ℝ) :
    Matrix (Increasing n m) (Increasing n m) ℝ := fun x y =>
  ∑ i, (diag (x.val i) * delta (integerRow x) (integerRow y) +
    up (x.val i) * delta (Function.update (integerRow x) i (integerRow x i + 1)) (integerRow y) +
    down (x.val i) * delta (Function.update (integerRow x) i (integerRow x i - 1)) (integerRow y))

/-- The additive exterior compound has exactly the nearest-neighbour killed
chamber entries, with positive move signs in both directions. -/
theorem lift_neighborMatrix (n m : ℕ) (diag up down : Fin m → ℝ) :
    DetStructures.KM.MinorSemigroup.liftGenerator n (neighborMatrix m diag up down) =
      neighborChamberGenerator n m diag up down := by
  ext x y
  let a := integerRow x
  let b := integerRow y
  let D : Matrix (Fin n) (Fin n) ℝ := fun k j => delta (a k) (b j)
  have hbase : (1 : Matrix (Fin m) (Fin m) ℝ).submatrix x.val y.val = D := by
    ext i j
    simp [D, a, b, integerRow, delta, DetStructures.delta, Matrix.one_apply, Fin.ext_iff]
  have hrow (i : Fin n) : (fun j => neighborMatrix m diag up down (x.val i) (y.val j)) =
      diag (x.val i) • D i +
      up (x.val i) • (fun j => delta (a i + 1) (b j)) +
      down (x.val i) • (fun j => delta (a i - 1) (b j)) := rfl
  have hupdate (i : Fin n) (d : ℤ) : D.updateRow i (fun j => delta (a i + d) (b j)) =
      fun k j => delta (Function.update a i (a i + d) k) (b j) := by
    ext k j
    by_cases hk : k = i <;> simp [Matrix.updateRow, hk, D]
  change (∑ i, Matrix.det (Function.update _ i _)) = _
  simp only [hbase, hrow]
  change (∑ i, (D.updateRow i _).det) = _
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hD : D.det = delta a b :=
    det_delta_ordered a b (integerRow_strictMono x) (integerRow_strictMono y)
  simp_rw [sub_eq_add_neg, hD, hupdate]
  unfold neighborChamberGenerator
  simp only [sub_eq_add_neg]
  apply Finset.sum_congr rfl
  intro i _
  rw [det_delta_monotone _ _
      (update_neighbor_monotone a (integerRow_strictMono x) i 1 (Or.inl rfl))
      (integerRow_strictMono y),
    det_delta_monotone _ _
      (update_neighbor_monotone a (integerRow_strictMono x) i (-1) (Or.inr rfl))
      (integerRow_strictMono y)]

                                                                            
                                                                        
theorem neighbor_exp_det (n m : ℕ) (diag up down : Fin m → ℝ) (t : ℝ)
    (x y : Increasing n m) :
    NormedSpace.exp (t • neighborChamberGenerator n m diag up down) x y =
      Matrix.det (fun i j => NormedSpace.exp (t • neighborMatrix m diag up down) (x.val i) (y.val j)) := by
  rw [← lift_neighborMatrix, ← DetStructures.KM.MinorSemigroup.compound_exp]
  rfl

open FiniteBoxComparison

/-- Exponentials restrict along any injection whose retained rows have no
entries outside the image. No stochasticity or rate bounds are required. -/
theorem exp_restrict {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (D : Matrix β β ℝ)
    (e : β → α) (he : Function.Injective e) (hD : ∀ i j, A (e i) (e j) = D i j)
    (hz : ∀ i k, k ∉ Set.range e → A (e i) k = 0) (t : ℝ) (i j : β) :
    NormedSpace.exp (t • A) (e i) (e j) = NormedSpace.exp (t • D) i j := by
  have hstep (i j : β) : (1 + A) (e i) (e j) = (1 + D) i j := by
    simp [Matrix.add_apply, Matrix.one_apply, he.eq_iff, hD]
  have hout (i : β) (k : α) (hk : k ∉ Set.range e) : (1 + A) (e i) k = 0 := by
    have hne : e i ≠ k := fun h => hk ⟨i, h⟩
    simp [Matrix.add_apply, hne, hz i k hk]
  have hseries : DetStructures.poissonEvolution 1 (1 + A) t (e i) (e j) =
      DetStructures.poissonEvolution 1 (1 + D) t i j := by
    unfold DetStructures.poissonEvolution
    congr 1
    apply tsum_congr
    intro n
    congr 1
    rw [matrixPower_restrict _ _ e he hstep hout, matrixPower_finite]
  rw [poissonEvolution_finite, poissonEvolution_finite] at hseries
  simpa only [add_sub_cancel_left, one_smul] using hseries

/-- The increasing live box is labelled by 0,...,B. -/
def liveEmbed {n B : ℕ} (x : Increasing n (B + 1)) : BoxConfig n B :=
  fun i => boxEmbed B (x.val i)

theorem liveEmbed_injective (n B : ℕ) : Function.Injective (@liveEmbed n B) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact boxEmbed_injective B (congrFun h i)

@[simp] theorem boxConfig_liveEmbed {n B : ℕ} (x : Increasing n (B + 1)) :
    boxConfig (liveEmbed x) = integerRow x := by
  funext i
  exact boxSite_boxEmbed B (x.val i)

theorem liveEmbed_valid (R : Rates) (hL : R.lattice = .halfLine) {n B : ℕ}
    (x : Increasing n (B + 1)) : validConfig R (boxConfig (liveEmbed x)) := by
  rw [boxConfig_liveEmbed]
  refine ⟨integerRow_strictMono x, ?_⟩
  intro i
  simp [InLattice, hL, integerRow]

/-- Every valid signed-box tuple is uniquely an embedded live increasing tuple. -/
theorem valid_iff_range_liveEmbed (R : Rates) (hL : R.lattice = .halfLine) {n B : ℕ}
    (a : BoxConfig n B) : validConfig R (boxConfig a) ↔ a ∈ Set.range (@liveEmbed n B) := by
  constructor
  · intro ha
    have hnonneg (i : Fin n) : 0 ≤ boxConfig a i := by
      simpa [InLattice, hL] using ha.2 i
    let f : Fin n → Fin (B + 1) := fun i => ⟨(a i).val - B, by
      have hi := (a i).isLt
      have h := hnonneg i
      dsimp [boxConfig, boxSite] at h
      omega⟩
    have hf : StrictMono f := by
      intro i j hij
      have h := ha.1 hij
      have hi := hnonneg i
      have hj := hnonneg j
      change (a i).val - B < (a j).val - B
      dsimp [boxConfig, boxSite] at h hi hj
      omega
    refine ⟨⟨f, hf⟩, ?_⟩
    funext i
    apply Fin.ext
    have h := hnonneg i
    dsimp [liveEmbed, f, boxEmbed, boxConfig, boxSite] at *
    omega
  · rintro ⟨x, rfl⟩
    exact liveEmbed_valid R hL x

def liveDiag (R : Rates) (dual : Bool) {B : ℕ} (i : Fin (B + 1)) : ℝ :=
  -((activeRates R dual).birth i.val + (activeRates R dual).death i.val)
def liveUp (R : Rates) (dual : Bool) {B : ℕ} (i : Fin (B + 1)) : ℝ :=
  (activeRates R dual).birth i.val
def liveDown (R : Rates) (dual : Bool) {B : ℕ} (i : Fin (B + 1)) : ℝ :=
  (activeRates R dual).death i.val

theorem generator_live_neighbor (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (i j : Fin (B + 1)) :
    generator R dual i.val j.val = neighborMatrix (B + 1) (liveDiag R dual)
      (liveUp R dual) (liveDown R dual) i j := by
  have hi : InLattice R.lattice (i.val : ℤ) := by simp [InLattice, hL]
  have hj : InLattice R.lattice (j.val : ℤ) := by simp [InLattice, hL]
  simp only [generator, hi, hj, and_self, ↓reduceIte, neighborMatrix,
    liveDiag, liveUp, liveDown, delta, DetStructures.delta]
  split_ifs <;> first | omega | ring

/-- The existing killed generator, restricted to live increasing tuples,
is exactly the checked two-sided additive compound generator. -/
theorem killedGenerator_live (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B : ℕ) (x y : Increasing n (B + 1)) :
    killedGenerator R dual n B (liveEmbed x) (liveEmbed y) =
      neighborChamberGenerator n (B + 1) (liveDiag R dual) (liveUp R dual) (liveDown R dual) x y := by
  have hx := liveEmbed_valid R hL x
  have hy := liveEmbed_valid R hL y
  have heq : integerRow x = integerRow y ↔ x = y := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      apply Fin.ext
      have hi : ((x.val i).val : ℤ) = ((y.val i).val : ℤ) := congrFun h i
      exact_mod_cast hi
    · rintro rfl
      rfl
  have hneigh (i : Fin n) (d : ℤ) (hd : d = 1 ∨ d = -1) :
      Function.update (integerRow x) i (integerRow x i + d) ≠ integerRow x := by
    intro h
    have hi := congrFun h i
    simp only [Function.update_self] at hi
    rcases hd with rfl | rfl <;> omega
  have hxi : validConfig R (integerRow x) := by simpa only [boxConfig_liveEmbed] using hx
  have hyi : validConfig R (integerRow y) := by simpa only [boxConfig_liveEmbed] using hy
  simp only [killedGenerator, boxConfig_liveEmbed, hxi, hyi, and_self, ↓reduceIte,
    (liveEmbed_injective n B).eq_iff, neighborChamberGenerator,
    boxConfig_liveEmbed, liveDiag, liveUp, liveDown, delta, DetStructures.delta]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true, sub_eq_add_neg, ite_eq_right (hneigh _ 1 (Or.inl rfl)),
      ite_eq_right (hneigh _ (-1) (Or.inr rfl)), mul_one, mul_zero, add_zero]
    rw [Finset.sum_neg_distrib]
    rfl
  · simp only [ite_eq_right hxy, ite_eq_right (mt heq.mp hxy), mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_ite, mul_one, mul_zero, eq_comm (a := integerRow y)]
    rfl

/-- Invalid configurations form an isolated block of the literal generator. -/
theorem killedGenerator_zero_outside (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B : ℕ) (x : Increasing n (B + 1)) (a : BoxConfig n B)
    (ha : a ∉ Set.range (@liveEmbed n B)) :
    killedGenerator R dual n B (liveEmbed x) a = 0 := by
  have hb : ¬ validConfig R (boxConfig a) := mt (valid_iff_range_liveEmbed R hL a).mp ha
  simp [killedGenerator, hb]

theorem killed_exp_live (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B : ℕ) (t : ℝ) (x y : Increasing n (B + 1)) :
    NormedSpace.exp (t • killedGenerator R dual n B) (liveEmbed x) (liveEmbed y) =
      NormedSpace.exp (t • neighborChamberGenerator n (B + 1)
        (liveDiag R dual) (liveUp R dual) (liveDown R dual)) x y :=
  exp_restrict _ _ liveEmbed (liveEmbed_injective n B)
    (killedGenerator_live R hL dual n B) (killedGenerator_zero_outside R hL dual n B) t x y

/-- The signed one-particle box has the same live exponential as the
nearest-neighbour matrix, including retained loss on its diagonal. -/
theorem box_exp_neighbor (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (t : ℝ) (i j : Fin (B + 1)) :
    NormedSpace.exp (t • boxGenerator R dual B) (boxEmbed B i) (boxEmbed B j) =
      NormedSpace.exp (t • neighborMatrix (B + 1)
        (liveDiag R dual) (liveUp R dual) (liveDown R dual)) i j := by
  apply exp_restrict _ _ (boxEmbed B) (boxEmbed_injective B)
  · intro i j
    simpa only [boxGenerator, boxSite_boxEmbed] using generator_live_neighbor R hL dual B i j
  · intro i k hk
    have hneg : k.val < B := by
      by_contra h
      apply hk
      refine ⟨⟨k.val - B, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp [boxEmbed]
      omega
    have hbad : ¬ InLattice R.lattice (boxSite B k) := by
      rw [InLattice, hL]
      rintro (h | h)
      · cases h
      · dsimp [boxSite] at h
        omega
    simp [boxGenerator, generator, hbad]

theorem finiteTransition_live_entry (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (i j : Fin (B + 1)) :
    finiteTransition R dual B t i.val j.val =
      NormedSpace.exp (t • boxGenerator R dual B) (boxEmbed B i) (boxEmbed B j) := by
  have hi (a : Fin (2 * B + 1)) : boxSite B a = (i.val : ℤ) ↔ a = boxEmbed B i := by
    rw [← boxSite_boxEmbed B i, (boxSite_injective B).eq_iff]
  have hj (a : Fin (2 * B + 1)) : boxSite B a = (j.val : ℤ) ↔ a = boxEmbed B j := by
    rw [← boxSite_boxEmbed B j, (boxSite_injective B).eq_iff]
  simp [finiteTransition, hi, hj, ite_and]

theorem finiteTransition_eq_neighbor (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (B : ℕ) (t : ℝ) (i j : Fin (B + 1)) :
    finiteTransition R dual B t i.val j.val =
      NormedSpace.exp (t • neighborMatrix (B + 1)
        (liveDiag R dual) (liveUp R dual) (liveDown R dual)) i j := by
  rw [finiteTransition_live_entry, box_exp_neighbor R hL]

/-- Exact live-block finite-box KM identity for both original and dual
birth--death generators. It needs no global bound on the rates. -/
theorem killed_exp_det_finiteTransition (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B : ℕ) (t : ℝ) (x y : Increasing n (B + 1)) :
    NormedSpace.exp (t • killedGenerator R dual n B) (liveEmbed x) (liveEmbed y) =
      Matrix.det (fun i j => finiteTransition R dual B t (x.val i).val (y.val j).val) := by
  rw [killed_exp_live R hL, neighbor_exp_det]
  congr 1
  ext i j
  exact (finiteTransition_eq_neighbor R hL dual B t (x.val i) (y.val j)).symm

                                                                        
                                                                             
def chamberInBox (R : Rates) (hL : R.lattice = .halfLine) {n B : ℕ}
    (x : Chamber R.lattice n) (hx : ∀ i, (x.val i).val ≤ B) : Increasing n (B + 1) := by
  have hnonneg (i : Fin n) : 0 ≤ (x.val i).val := by
    simpa [InLattice, hL] using (x.val i).property
  refine ⟨fun i => ⟨(x.val i).val.toNat, by have hi := hx i; have hn := hnonneg i; omega⟩, ?_⟩
  intro i j hij
  have h := x.property hij
  change (x.val i).val < (x.val j).val at h
  change (x.val i).val.toNat < (x.val j).val.toNat
  have hi := hnonneg i
  have hj := hnonneg j
  omega

@[simp] theorem chamberInBox_site (R : Rates) (hL : R.lattice = .halfLine) {n B : ℕ}
    (x : Chamber R.lattice n) (hx : ∀ i, (x.val i).val ≤ B) (i : Fin n) :
    ((chamberInBox R hL x hx).val i).val = (x.val i).val.toNat := rfl

theorem chamberInBox_integerRow (R : Rates) (hL : R.lattice = .halfLine) {n B : ℕ}
    (x : Chamber R.lattice n) (hx : ∀ i, (x.val i).val ≤ B) :
    integerRow (chamberInBox R hL x hx) = fun i => (x.val i).val := by
  funext i
  have hn : 0 ≤ (x.val i).val := by simpa [InLattice, hL] using (x.val i).property
  dsimp only [integerRow]
  rw [chamberInBox_site]
  exact Int.toNat_of_nonneg hn

/-- The literal endpoint double sum selects the unique labelled box entries. -/
theorem finiteKilled_entry (R : Rates) (dual : Bool) {n : ℕ} (B : ℕ) (t : ℝ)
    (x y : Chamber R.lattice n) (a b : BoxConfig n B)
    (hx : ∀ i, boxConfig a i = (x.val i).val)
    (hy : ∀ i, boxConfig b i = (y.val i).val) :
    finiteKilled R dual B t x y = NormedSpace.exp (t • killedGenerator R dual n B) a b := by
  have hax (c : BoxConfig n B) : (∀ i, boxConfig c i = (x.val i).val) ↔ c = a := by
    constructor
    · intro h
      funext i
      apply boxSite_injective B
      exact (h i).trans (hx i).symm
    · rintro rfl
      exact hx
  have hby (c : BoxConfig n B) : (∀ i, boxConfig c i = (y.val i).val) ↔ c = b := by
    constructor
    · intro h
      funext i
      apply boxSite_injective B
      exact (h i).trans (hy i).symm
    · rintro rfl
      exact hy
  simp [finiteKilled, hax, hby, ite_and]

                                                                       
                                                                           
                                                                          
                                                                          
theorem finiteKilled_eq_det (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) {n : ℕ} (B : ℕ) (t : ℝ) (x y : Chamber R.lattice n)
    (hx : ∀ i, (x.val i).val ≤ B) (hy : ∀ i, (y.val i).val ≤ B) :
    finiteKilled R dual B t x y =
      Matrix.det (fun i j => finiteTransition R dual B t (x.val i).val (y.val j).val) := by
  let a := chamberInBox R hL x hx
  let b := chamberInBox R hL y hy
  have ha : boxConfig (liveEmbed a) = fun i => (x.val i).val := by
    rw [boxConfig_liveEmbed]
    exact chamberInBox_integerRow R hL x hx
  have hb : boxConfig (liveEmbed b) = fun i => (y.val i).val := by
    rw [boxConfig_liveEmbed]
    exact chamberInBox_integerRow R hL y hy
  rw [finiteKilled_entry R dual B t x y (liveEmbed a) (liveEmbed b)
    (congrFun ha) (congrFun hb), killed_exp_det_finiteTransition R hL]
  congr 1
  ext i j
  have hai := congrFun ha i
  have hbj := congrFun hb j
  simpa only [boxConfig_liveEmbed, integerRow] using congrArg₂
    (fun u v => finiteTransition R dual B t u v) hai hbj

end KM.FiniteKarlinMcGregor
