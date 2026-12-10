module

public import KM.FiniteKarlinMcGregor
public import KM.BoundedNoncolliding

                                                                              
                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology
namespace KM.BoundedKarlinMcGregor
open BoundedPaths
open FiniteKarlinMcGregor
open FiniteBoxComparison

abbrev Increasing := FiniteKarlinMcGregor.Increasing

def finiteRow {N B : ℕ} (x : Increasing (N + 1) (B + 1)) : BoundedNoncolliding.Row N :=
  fun i => some (x.val i).val

theorem finiteRow_injective (N B : ℕ) : Function.Injective (@finiteRow N B) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact Fin.ext (Option.some.inj (congrFun h i))

/-- Safety includes strict order, live coordinates, and the upper box edge. -/
def SafeBox {N : ℕ} (B : ℕ) (x : BoundedNoncolliding.Row N) : Prop :=
  BoundedNoncolliding.Safe x ∧ ∀ i k, x i = some k → k ≤ B

theorem finiteRow_safe {N B : ℕ} (x : Increasing (N + 1) (B + 1)) : SafeBox B (finiteRow x) := by
  refine ⟨⟨fun i => (x.val i).val, fun _ _ h => x.property h, rfl⟩, ?_⟩
  intro i k hk
  have he := Option.some.inj hk
  have hi := (x.val i).isLt
  omega

def safeFiniteEmbed {N B : ℕ} (x : Increasing (N + 1) (B + 1)) :
    {a : BoundedNoncolliding.Row N // SafeBox B a} := ⟨finiteRow x, finiteRow_safe x⟩

theorem safeFiniteEmbed_bijective (N B : ℕ) : Function.Bijective (@safeFiniteEmbed N B) := by
  constructor
  · intro x y h
    exact finiteRow_injective N B (congrArg Subtype.val h)
  · intro x
    obtain ⟨a, ha, hxa⟩ := x.property.1
    have hbound (i : Fin (N + 1)) : a i ≤ B :=
      x.property.2 i (a i) (congrFun hxa i)
    let y : Increasing (N + 1) (B + 1) :=
      ⟨fun i => ⟨a i, by have hi := hbound i; omega⟩, fun i j h => ha h⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    exact hxa.symm

def safeFiniteEquiv (N B : ℕ) : Increasing (N + 1) (B + 1) ≃
    {a : BoundedNoncolliding.Row N // SafeBox B a} :=
  Equiv.ofBijective safeFiniteEmbed (safeFiniteEmbed_bijective N B)

private theorem mapped_update_eq_iff {α β ι : Type*} [DecidableEq ι]
    (f : α → β) (hf : Function.Injective f) (a b : ι → α) (i : ι) (v : α) :
    Function.update (fun j => f (a j)) i (f v) = (fun j => f (b j)) ↔
      Function.update a i v = b := by
  constructor
  · intro h
    funext j
    apply hf
    have hj := congrFun h j
    by_cases hji : j = i <;> simpa [Function.update_apply, hji] using hj
  · intro h
    funext j
    have hj := congrFun h j
    by_cases hji : j = i <;> simpa [Function.update_apply, hji] using congrArg f hj

private theorem up_delta {N B : ℕ} (x y : Increasing (N + 1) (B + 1)) (i : Fin (N + 1)) :
    DetStructures.delta (Function.update (finiteRow x) i (some ((x.val i).val + 1))) (finiteRow y) =
      DetStructures.delta (Function.update (integerRow x) i (integerRow x i + 1)) (integerRow y) := by
  have ho := mapped_update_eq_iff (some : ℕ → Option ℕ) (Option.some_injective ℕ)
    (fun j => (x.val j).val) (fun j => (y.val j).val) i ((x.val i).val + 1)
  have hi := mapped_update_eq_iff (fun k : ℕ => (k : ℤ)) Int.ofNat_injective
    (fun j => (x.val j).val) (fun j => (y.val j).val) i ((x.val i).val + 1)
  simp only [Nat.cast_add, Nat.cast_one] at hi
  have he : Function.update (finiteRow x) i (some ((x.val i).val + 1)) = finiteRow y ↔
      Function.update (integerRow x) i (integerRow x i + 1) = integerRow y := ho.trans hi.symm
  unfold DetStructures.delta
  exact congrArg (fun p : Prop => @ite ℝ p (Classical.propDecidable p) 1 0) (propext he)

private theorem down_delta {N B : ℕ} (x y : Increasing (N + 1) (B + 1)) (i : Fin (N + 1)) :
    DetStructures.delta (Function.update (finiteRow x) i (BoundedPaths.down (x.val i).val)) (finiteRow y) =
      DetStructures.delta (Function.update (integerRow x) i (integerRow x i - 1)) (integerRow y) := by
  cases hk : (x.val i).val with
  | zero =>
    have ho : Function.update (finiteRow x) i (BoundedPaths.down (x.val i).val) ≠ finiteRow y := by
      intro h
      have hi := congrFun h i
      simp [hk, BoundedPaths.down, finiteRow] at hi
    have hi : Function.update (integerRow x) i (integerRow x i - 1) ≠ integerRow y := by
      intro h
      have he := congrFun h i
      simp only [Function.update_self, integerRow, hk, Nat.cast_zero] at he
      have hn := Int.natCast_nonneg (y.val i).val
      omega
    rw [hk] at ho
    unfold DetStructures.delta
    rw [ite_eq_right ho, ite_eq_right hi]
  | succ k =>
    have ho := mapped_update_eq_iff (some : ℕ → Option ℕ) (Option.some_injective ℕ)
      (fun j => (x.val j).val) (fun j => (y.val j).val) i k
    have hi := mapped_update_eq_iff (fun k : ℕ => (k : ℤ)) Int.ofNat_injective
      (fun j => (x.val j).val) (fun j => (y.val j).val) i k
    have hz : integerRow x i - 1 = (k : ℤ) := by simp [integerRow, hk]
    have he : Function.update (finiteRow x) i (BoundedPaths.down (x.val i).val) = finiteRow y ↔
        Function.update (integerRow x) i (integerRow x i - 1) = integerRow y := by
      have hdown : BoundedPaths.down (x.val i).val = some k := by rw [hk]; rfl
      rw [hdown, hz]
      exact ho.trans hi.symm
    rw [hk] at he
    unfold DetStructures.delta
    exact congrArg (fun p : Prop => @ite ℝ p (Classical.propDecidable p) 1 0) (propext he)

                                                                          
                                                   
theorem finite_generator_eq_source (E : Environment) (dual : Bool) (N B : ℕ)
    (x y : Increasing (N + 1) (B + 1)) :
    BoundedNoncolliding.jointClock E N *
      (BoundedNoncolliding.holding E dual (finiteRow x) (finiteRow y) - DetStructures.delta x y) =
      killedGenerator E.rates dual (N + 1) B (liveEmbed x) (liveEmbed y) := by
  let a : BoundedNoncolliding.FiniteChamber N (B + 1) := ⟨x.val, fun _ _ h => x.property h⟩
  let b : BoundedNoncolliding.FiniteChamber N (B + 1) := ⟨y.val, fun _ _ h => y.property h⟩
  have heq : x = y ↔ a = b := by
    constructor <;> intro h <;> apply Subtype.ext <;> exact congrArg Subtype.val h
  have h := BoundedNoncolliding.finiteKilledGenerator_eq_source_rates E dual N (B + 1) a b
  change BoundedNoncolliding.jointClock E N *
      (BoundedNoncolliding.holding E dual (finiteRow x) (finiteRow y) - DetStructures.delta a b) = _ at h
  have hd : DetStructures.delta a b = DetStructures.delta x y := by
    simp only [DetStructures.delta, heq]
    split_ifs <;> rfl
  rw [hd] at h
  rw [h, killedGenerator_live E.rates E.halfLine]
  simp only [neighborChamberGenerator, liveDiag, liveUp, liveDown]
  apply Finset.sum_congr rfl
  intro i _
  have hdxy : DetStructures.delta x y = DetStructures.delta (integerRow x) (integerRow y) := by
    have he : integerRow x = integerRow y ↔ x = y := by
      constructor
      · intro h
        apply Subtype.ext
        funext j
        apply Fin.ext
        have hj : ((x.val j).val : ℤ) = ((y.val j).val : ℤ) := congrFun h j
        exact_mod_cast hj
      · rintro rfl
        rfl
    simp only [DetStructures.delta, he]
    split_ifs <;> rfl
  change (activeRates E.rates dual).birth (x.val i).val *
      (DetStructures.delta (Function.update (finiteRow x) i (some ((x.val i).val + 1))) (finiteRow y) -
        DetStructures.delta x y) +
    (activeRates E.rates dual).death (x.val i).val *
      (DetStructures.delta (Function.update (finiteRow x) i (BoundedPaths.down (x.val i).val)) (finiteRow y) -
        DetStructures.delta x y) = _
  rw [up_delta, down_delta, hdxy]
  ring

                                                                         
                                                          
theorem pathLaw_box_eq_killed_exp (E : Environment) (dual : Bool) (N B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Increasing (N + 1) (B + 1)) :
    (BoundedNoncolliding.pathLaw E dual (finiteRow x)).real
      (DetStructures.Path.JointEvent (SafeBox B) t (finiteRow y)) =
      NormedSpace.exp (t • killedGenerator E.rates dual (N + 1) B) (liveEmbed x) (liveEmbed y) := by
  have hs := DetStructures.Path.jointEvent_real_eq_poisson
    (BoundedNoncolliding.jointClock_pos E N) (BoundedNoncolliding.holding E dual)
    (BoundedNoncolliding.holding_countingProbability E dual) (SafeBox B) t ht
    (safeFiniteEmbed x) (safeFiniteEmbed y)
  change (BoundedNoncolliding.pathLaw E dual (finiteRow x)).real
      (DetStructures.Path.JointEvent (SafeBox B) t (finiteRow y)) = _ at hs
  rw [hs]
  have heq : DetStructures.poissonEvolution (BoundedNoncolliding.jointClock E N)
      (fun a b : {a : BoundedNoncolliding.Row N // SafeBox B a} =>
        BoundedNoncolliding.holding E dual a.val b.val) t (safeFiniteEmbed x) (safeFiniteEmbed y) =
      DetStructures.poissonEvolution (BoundedNoncolliding.jointClock E N)
        (fun a b : Increasing (N + 1) (B + 1) =>
          BoundedNoncolliding.holding E dual (finiteRow a) (finiteRow b)) t x y := by
    unfold DetStructures.poissonEvolution
    congr 1
    apply tsum_congr
    intro n
    congr 1
    exact matrixPower_equiv _ (safeFiniteEquiv N B) n x y
  rw [heq, poissonEvolution_finite]
  let q : Matrix (Increasing (N + 1) (B + 1)) (Increasing (N + 1) (B + 1)) ℝ :=
    fun a b => BoundedNoncolliding.holding E dual (finiteRow a) (finiteRow b)
  change NormedSpace.exp (t • (BoundedNoncolliding.jointClock E N • (q - 1))) x y = _
  have hg : BoundedNoncolliding.jointClock E N • (q - 1) =
      neighborChamberGenerator (N + 1) (B + 1)
        (liveDiag E.rates dual) (liveUp E.rates dual) (liveDown E.rates dual) := by
    ext a b
    have hd : (1 : Matrix (Increasing (N + 1) (B + 1)) (Increasing (N + 1) (B + 1)) ℝ) a b =
        DetStructures.delta a b := by
      by_cases h : a = b <;> simp [Matrix.one_apply, DetStructures.delta, h]
    rw [Matrix.smul_apply, Matrix.sub_apply, hd]
    exact (finite_generator_eq_source E dual N B a b).trans
      (killedGenerator_live E.rates E.halfLine dual (N + 1) B a b)
  rw [hg, ← killed_exp_live E.rates E.halfLine]

                                                                        
def sourceRow (E : Environment) {N : ℕ} (x : KM.Chamber E.rates.lattice (N + 1)) :
    BoundedNoncolliding.Row N := fun i => some (x.val i).val.toNat

theorem sourceRow_safe (E : Environment) {N : ℕ} (x : KM.Chamber E.rates.lattice (N + 1)) :
    BoundedNoncolliding.Safe (sourceRow E x) := by
  refine ⟨fun i => (x.val i).val.toNat, ?_, rfl⟩
  intro i j hij
  have hi : 0 ≤ (x.val i).val := by simpa [InLattice, E.halfLine] using (x.val i).property
  have hj : 0 ≤ (x.val j).val := by simpa [InLattice, E.halfLine] using (x.val j).property
  have h := x.property hij
  change (x.val i).val < (x.val j).val at h
  change (x.val i).val.toNat < (x.val j).val.toNat
  omega

theorem finiteKilled_eq_pathLaw_box (E : Environment) (dual : Bool) (N B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (N + 1))
    (hx : ∀ i, (x.val i).val ≤ B) (hy : ∀ i, (y.val i).val ≤ B) :
    finiteKilled E.rates dual B t x y =
      (BoundedNoncolliding.pathLaw E dual (sourceRow E x)).real
        (DetStructures.Path.JointEvent (SafeBox B) t (sourceRow E y)) := by
  let a := chamberInBox E.rates E.halfLine x hx
  let b := chamberInBox E.rates E.halfLine y hy
  have ha : boxConfig (liveEmbed a) = fun i => (x.val i).val := by
    rw [boxConfig_liveEmbed]
    exact chamberInBox_integerRow E.rates E.halfLine x hx
  have hb : boxConfig (liveEmbed b) = fun i => (y.val i).val := by
    rw [boxConfig_liveEmbed]
    exact chamberInBox_integerRow E.rates E.halfLine y hy
  rw [finiteKilled_entry E.rates dual B t x y (liveEmbed a) (liveEmbed b) (congrFun ha) (congrFun hb)]
  exact (pathLaw_box_eq_killed_exp E dual N B t ht a b).symm

theorem finiteKilled_zero_of_start_outside (R : Rates) (dual : Bool) {n : ℕ}
    (B : ℕ) (t : ℝ) (x y : KM.Chamber R.lattice n) (i : Fin n)
    (hi : (B : ℤ) < (x.val i).val) : finiteKilled R dual B t x y = 0 := by
  have hbad (a : BoxConfig n B) : ¬ ∀ j, boxConfig a j = (x.val j).val := by
    intro h
    have he := h i
    have hb := (a i).isLt
    dsimp [boxConfig, boxSite] at he
    omega
  simp [finiteKilled, hbad]

theorem finiteKilled_zero_of_end_outside (R : Rates) (dual : Bool) {n : ℕ}
    (B : ℕ) (t : ℝ) (x y : KM.Chamber R.lattice n) (i : Fin n)
    (hi : (B : ℤ) < (y.val i).val) : finiteKilled R dual B t x y = 0 := by
  have hbad (a : BoxConfig n B) : ¬ ∀ j, boxConfig a j = (y.val j).val := by
    intro h
    have he := h i
    have hb := (a i).isLt
    dsimp [boxConfig, boxSite] at he
    omega
  simp [finiteKilled, hbad]

private theorem finiteTransition_row_zero (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (x y : ℤ) (hx : (B : ℤ) < x) : finiteTransition R dual B t x y = 0 := by
  have hbad (i : Fin (2 * B + 1)) : boxSite B i ≠ x := by
    have hi := i.isLt
    dsimp [boxSite]
    omega
  simp [finiteTransition, hbad]

private theorem finiteTransition_column_zero (R : Rates) (dual : Bool) (B : ℕ) (t : ℝ)
    (x y : ℤ) (hy : (B : ℤ) < y) : finiteTransition R dual B t x y = 0 := by
  have hbad (i : Fin (2 * B + 1)) : boxSite B i ≠ y := by
    have hi := i.isLt
    dsimp [boxSite]
    omega
  simp [finiteTransition, hbad]

/-- The finite determinant identity includes endpoints outside the box, where
both the killed entry and the relevant determinant row or column vanish. -/
theorem finiteKilled_eq_det_all (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool)
    {n : ℕ} (B : ℕ) (t : ℝ) (x y : KM.Chamber R.lattice n) :
    finiteKilled R dual B t x y =
      Matrix.det (fun i j => finiteTransition R dual B t (x.val i).val (y.val j).val) := by
  by_cases hx : ∀ i, (x.val i).val ≤ B
  · by_cases hy : ∀ i, (y.val i).val ≤ B
    · exact FiniteKarlinMcGregor.finiteKilled_eq_det R hL dual B t x y hx hy
    · obtain ⟨j, hj⟩ : ∃ j, (B : ℤ) < (y.val j).val := by simpa only [not_forall, not_le] using hy
      rw [finiteKilled_zero_of_end_outside R dual B t x y j hj]
      exact (Matrix.det_eq_zero_of_column_eq_zero j (fun i =>
        finiteTransition_column_zero R dual B t _ _ hj)).symm
  · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (x.val i).val := by simpa only [not_forall, not_le] using hx
    rw [finiteKilled_zero_of_start_outside R dual B t x y i hi]
    exact (Matrix.det_eq_zero_of_row_eq_zero i (fun j =>
      finiteTransition_row_zero R dual B t _ _ hi)).symm

theorem safeBox_monotone {N : ℕ} {B C : ℕ} (hBC : B ≤ C) :
    ∀ a : BoundedNoncolliding.Row N, SafeBox B a → SafeBox C a := by
  rintro a ⟨ha, hB⟩
  exact ⟨ha, fun i k hk => (hB i k hk).trans hBC⟩

theorem boxEvent_monotone {N : ℕ} (t : ℝ) (y : BoundedNoncolliding.Row N) :
    Monotone (fun B => DetStructures.Path.JointEvent (SafeBox B) t y) := by
  intro B C hBC ω hω
  exact ⟨hω.1, fun s hs hst => safeBox_monotone hBC _ (hω.2 s hs hst)⟩

theorem finiteKilled_nonneg (E : Environment) (dual : Bool) (N B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (N + 1)) :
    0 ≤ finiteKilled E.rates dual B t x y := by
  by_cases hx : ∀ i, (x.val i).val ≤ B
  · by_cases hy : ∀ i, (y.val i).val ≤ B
    · rw [finiteKilled_eq_pathLaw_box E dual N B t ht x y hx hy]
      exact measureReal_nonneg
    · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (y.val i).val := by simpa only [not_forall, not_le] using hy
      rw [finiteKilled_zero_of_end_outside E.rates dual B t x y i hi]
  · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (x.val i).val := by simpa only [not_forall, not_le] using hx
    rw [finiteKilled_zero_of_start_outside E.rates dual B t x y i hi]

theorem finiteKilled_le_one (E : Environment) (dual : Bool) (N B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (N + 1)) :
    finiteKilled E.rates dual B t x y ≤ 1 := by
  by_cases hx : ∀ i, (x.val i).val ≤ B
  · by_cases hy : ∀ i, (y.val i).val ≤ B
    · rw [finiteKilled_eq_pathLaw_box E dual N B t ht x y hx hy]
      exact measureReal_le_one
    · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (y.val i).val := by simpa only [not_forall, not_le] using hy
      rw [finiteKilled_zero_of_end_outside E.rates dual B t x y i hi]
      norm_num
  · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (x.val i).val := by simpa only [not_forall, not_le] using hx
    rw [finiteKilled_zero_of_start_outside E.rates dual B t x y i hi]
    norm_num

theorem finiteKilled_monotone (E : Environment) (dual : Bool) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (N + 1)) :
    Monotone (fun B => finiteKilled E.rates dual B t x y) := by
  intro B C hBC
  change finiteKilled E.rates dual B t x y ≤ finiteKilled E.rates dual C t x y
  by_cases hx : ∀ i, (x.val i).val ≤ B
  · by_cases hy : ∀ i, (y.val i).val ≤ B
    · rw [finiteKilled_eq_pathLaw_box E dual N B t ht x y hx hy,
        finiteKilled_eq_pathLaw_box E dual N C t ht x y
          (fun i => (hx i).trans (by exact_mod_cast hBC))
          (fun i => (hy i).trans (by exact_mod_cast hBC))]
      exact measureReal_mono (boxEvent_monotone t (sourceRow E y) hBC)
    · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (y.val i).val := by simpa only [not_forall, not_le] using hy
      rw [finiteKilled_zero_of_end_outside E.rates dual B t x y i hi]
      exact finiteKilled_nonneg E dual N C t ht x y
  · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (x.val i).val := by simpa only [not_forall, not_le] using hx
    rw [finiteKilled_zero_of_start_outside E.rates dual B t x y i hi]
    exact finiteKilled_nonneg E dual N C t ht x y

theorem finiteTransition_nonneg_nat (E : Environment) (dual : Bool) (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) : 0 ≤ finiteTransition E.rates dual B t n m := by
  by_cases hn : n ≤ B
  · by_cases hm : m ≤ B
    · rw [finiteTransition_eq_pathLaw_box E dual B t ht ⟨n, by omega⟩ ⟨m, by omega⟩]
      exact measureReal_nonneg
    · rw [finiteTransition_zero_outside E dual B t n m (Or.inr (by omega))]
  · rw [finiteTransition_zero_outside E dual B t n m (Or.inl (by omega))]

                                                                          
                                                                               
theorem finiteTransition_tendsto (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x y : Site E.rates.lattice) :
    Tendsto (fun B : ℕ => finiteTransition E.rates dual B t x.val y.val) atTop
      (𝓝 (transition E.rates dual t x y)) := by
  have hxn : ((x.val.toNat : ℕ) : ℤ) = x.val := Int.toNat_of_nonneg
    (by simpa [InLattice, E.halfLine] using x.property)
  have hyn : ((y.val.toNat : ℕ) : ℤ) = y.val := Int.toNat_of_nonneg
    (by simpa [InLattice, E.halfLine] using y.property)
  have hnonneg (B : ℕ) : 0 ≤ finiteTransition E.rates dual B t x.val y.val := by
    simpa only [hxn, hyn] using finiteTransition_nonneg_nat E dual B t ht x.val.toNat y.val.toNat
  have hmono : Monotone (fun B : ℕ => ENNReal.ofReal (finiteTransition E.rates dual B t x.val y.val)) := by
    intro B C hBC
    change ENNReal.ofReal (finiteTransition E.rates dual B t x.val y.val) ≤
      ENNReal.ofReal (finiteTransition E.rates dual C t x.val y.val)
    rw [← hxn, ← hyn, ofReal_finiteTransition_eq_pathLaw_box E dual B t ht,
      ofReal_finiteTransition_eq_pathLaw_box E dual C t ht]
    exact measure_mono (jointEvent_box_monotone t y.val.toNat hBC)
  have hlim := tendsto_atTop_iSup hmono
  have hreal := (ENNReal.tendsto_toReal (transition_finite E dual t ht x y)).comp hlim
  change Tendsto (fun B : ℕ => (ENNReal.ofReal
    (finiteTransition E.rates dual B t x.val y.val)).toReal) atTop
      (𝓝 (transition E.rates dual t x y)) at hreal
  simp_rw [ENNReal.toReal_ofReal (hnonneg _)] at hreal
  exact hreal

/-- Determinant continuity identifies the real finite killed limit, after
all finite determinant and source-entry adapters have been checked. -/
theorem finiteKilled_tendsto (E : Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice n) :
    Tendsto (fun B : ℕ => finiteKilled E.rates dual B t x y) atTop
      (𝓝 (kmDet E.rates dual t x y)) := by
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun B i j =>
    finiteTransition E.rates dual B t (x.val i).val (y.val j).val
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => transition E.rates dual t (x.val i) (y.val j)
  have hm : Tendsto A atTop (𝓝 D) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact finiteTransition_tendsto E dual t ht (x.val i) (y.val j)
  have hd := ((continuous_id : Continuous (id : Matrix (Fin n) (Fin n) ℝ →
    Matrix (Fin n) (Fin n) ℝ)).matrix_det.tendsto D).comp hm
  change Tendsto (fun B : ℕ => (A B).det) atTop (𝓝 D.det) at hd
  simpa only [A, D, finiteKilled_eq_det_all E.rates E.halfLine, kmDet] using hd

/-- The empty determinant and the empty killed box both have mass one. -/
theorem finiteKilled_empty (E : Environment) (dual : Bool) (B : ℕ) (t : ℝ)
    (x y : KM.Chamber E.rates.lattice 0) : finiteKilled E.rates dual B t x y = 1 := by
  rw [finiteKilled_eq_det_all E.rates E.halfLine]
  simp

theorem finiteKilled_nonneg_all (E : Environment) (dual : Bool) (n B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice n) :
    0 ≤ finiteKilled E.rates dual B t x y := by
  cases n with
  | zero => rw [finiteKilled_empty]; norm_num
  | succ N => exact finiteKilled_nonneg E dual N B t ht x y

theorem finiteKilled_monotone_all (E : Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice n) :
    Monotone (fun B => finiteKilled E.rates dual B t x y) := by
  cases n with
  | zero => simp only [finiteKilled_empty]; exact monotone_const
  | succ N => exact finiteKilled_monotone E dual N t ht x y

theorem finiteKilled_le_one_all (E : Environment) (dual : Bool) (n B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice n) :
    finiteKilled E.rates dual B t x y ≤ 1 := by
  cases n with
  | zero => rw [finiteKilled_empty]
  | succ N => exact finiteKilled_le_one E dual N B t ht x y

theorem killedMass_le_one (E : Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice n) :
    killedMass E.rates dual t x y ≤ 1 := by
  apply iSup_le
  intro B
  exact ENNReal.ofReal_le_one.mpr (finiteKilled_le_one_all E dual n B t ht x y)

                                                                       
                                                                          
                                                                      
theorem killedKMIdentity (E : Environment) : KM.KilledKMIdentity E.rates := by
  intro dual n t ht x y
  have hlim := finiteKilled_tendsto E dual n t ht x y
  refine ⟨ge_of_tendsto hlim (Eventually.of_forall (fun B =>
    finiteKilled_nonneg_all E dual n B t ht x y)), ?_⟩
  exact iSup_eq_of_tendsto
    (fun B C hBC => ENNReal.ofReal_le_ofReal (finiteKilled_monotone_all E dual n t ht x y hBC))
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim)

theorem row_pathLaw_ae_start (E : Environment) (dual : Bool) {N : ℕ}
    (x : BoundedNoncolliding.Row N) :
    ∀ᵐ ω ∂BoundedNoncolliding.pathLaw E dual x, BoundedNoncolliding.process 0 ω = x := by
  let := DetStructures.Path.Clock.clockMeasure_probability (BoundedNoncolliding.jointClock_pos E N)
  change ∀ᵐ ω ∂(DetStructures.Path.Clock.clockMeasure (BoundedNoncolliding.jointClock E N)).prod
    (DetStructures.Path.trajectoryMeasure (BoundedNoncolliding.holding E dual)
      (BoundedNoncolliding.holding_countingProbability E dual) x),
      DetStructures.Path.timeState 0 ω = x
  simp only [DetStructures.Path.timeState_zero]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    ((measurable_pi_apply 0).comp measurable_snd) measurable_const)).mpr
  exact Eventually.of_forall (fun _ => DetStructures.Path.trajectoryMeasure_initial_ae
    (BoundedNoncolliding.holding E dual) (BoundedNoncolliding.holding_countingProbability E dual) x)

/-- Exact finite-box probability for every box, including the zero
probability when an initial or terminal coordinate lies outside the box. -/
theorem ofReal_finiteKilled_eq_pathLaw_box (E : Environment) (dual : Bool) (N B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (N + 1)) :
    ENNReal.ofReal (finiteKilled E.rates dual B t x y) =
      BoundedNoncolliding.pathLaw E dual (sourceRow E x)
        (DetStructures.Path.JointEvent (SafeBox B) t (sourceRow E y)) := by
  by_cases hx : ∀ i, (x.val i).val ≤ B
  · by_cases hy : ∀ i, (y.val i).val ≤ B
    · rw [finiteKilled_eq_pathLaw_box E dual N B t ht x y hx hy, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (y.val i).val := by simpa only [not_forall, not_le] using hy
      rw [finiteKilled_zero_of_end_outside E.rates dual B t x y i hi, ENNReal.ofReal_zero]
      have he : DetStructures.Path.JointEvent (SafeBox B) t (sourceRow E y) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have hb := (hω.2 t ht le_rfl).2 i (y.val i).val.toNat
          (by rw [hω.1]; rfl)
        have hn : 0 ≤ (y.val i).val := by simpa [InLattice, E.halfLine] using (y.val i).property
        omega
      rw [he, measure_empty]
  · obtain ⟨i, hi⟩ : ∃ i, (B : ℤ) < (x.val i).val := by simpa only [not_forall, not_le] using hx
    rw [finiteKilled_zero_of_start_outside E.rates dual B t x y i hi, ENNReal.ofReal_zero]
    symm
    trans (BoundedNoncolliding.pathLaw E dual (sourceRow E x)) ∅
    · apply measure_congr
      filter_upwards [row_pathLaw_ae_start E dual (sourceRow E x)] with ω hstart
      apply propext
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have hstart' : DetStructures.Path.timeState 0 ω = sourceRow E x := hstart
      have hb := (hω.2 0 le_rfl ht).2 i (x.val i).val.toNat
        (by rw [hstart']; rfl)
      have hn : 0 ≤ (x.val i).val := by simpa [InLattice, E.halfLine] using (x.val i).property
      omega
    · exact measure_empty

/-- Every finite row-clock trajectory visits only finitely many coordinate
sites on a compact time interval, on all samples including erased bad clocks. -/
theorem row_process_locally_bounded {N : ℕ} (ω : BoundedNoncolliding.Sample N)
    (t : ℝ) : ∃ B : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ (i : Fin (N + 1)) (k : ℕ),
      BoundedNoncolliding.process s ω i = some k → k ≤ B := by
  let f : ℕ → ℕ := fun n => Finset.univ.sup (fun i : Fin (N + 1) => (ω.2 n i).getD 0)
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · let B := (Finset.range (DetStructures.Path.Clock.count t ω.1 + 1)).sup f
    refine ⟨B, ?_⟩
    intro s hs hst i k hk
    have hc := DetStructures.Path.Clock.count_mono hG hs hst
    have hm : DetStructures.Path.Clock.count s ω.1 ∈
        Finset.range (DetStructures.Path.Clock.count t ω.1 + 1) := by simp; omega
    have hi : (ω.2 (DetStructures.Path.Clock.count s ω.1) i).getD 0 ≤
        f (DetStructures.Path.Clock.count s ω.1) :=
      Finset.le_sup (f := fun j : Fin (N + 1) => (ω.2 (DetStructures.Path.Clock.count s ω.1) j).getD 0)
        (Finset.mem_univ i)
    have hb := Finset.le_sup (f := f) hm
    simp only [BoundedNoncolliding.process, DetStructures.Path.timeState, ite_eq_left hG] at hk
    rw [hk] at hi
    exact hi.trans hb
  · refine ⟨f 0, ?_⟩
    intro s _ _ i k hk
    have hi : (ω.2 0 i).getD 0 ≤ f 0 :=
      Finset.le_sup (f := fun j : Fin (N + 1) => (ω.2 0 j).getD 0) (Finset.mem_univ i)
    simp only [BoundedNoncolliding.process, DetStructures.Path.timeState, ite_eq_right hG] at hk
    rw [hk] at hi
    exact hi

/-- Finite box safety exhausts the literal all-real-times strict-chamber
survival event, without allowing exits followed by re-entry. -/
theorem jointEvent_box_exhaustion {N : ℕ} (t : ℝ) (y : BoundedNoncolliding.Row N) :
    (⋃ B : ℕ, DetStructures.Path.JointEvent (SafeBox B) t y) =
      DetStructures.Path.JointEvent BoundedNoncolliding.Safe t y := by
  ext ω
  constructor
  · intro hω
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hω
    exact ⟨hB.1, fun s hs hst => (hB.2 s hs hst).1⟩
  · intro hω
    obtain ⟨B, hB⟩ := row_process_locally_bounded ω t
    exact Set.mem_iUnion.mpr ⟨B, hω.1, fun s hs hst =>
      ⟨hω.2 s hs hst, fun i k hk => hB s hs hst i k hk⟩⟩

/-- The source minimal killed kernel is the actual strict-chamber endpoint
and survival probability of the constructed bounded independent row. -/
theorem killedMass_eq_survival (E : Environment) (dual : Bool) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (N + 1)) :
    killedMass E.rates dual t x y =
      BoundedNoncolliding.pathLaw E dual (sourceRow E x)
        (DetStructures.Path.JointEvent BoundedNoncolliding.Safe t (sourceRow E y)) := by
  unfold killedMass
  simp_rw [ofReal_finiteKilled_eq_pathLaw_box E dual N _ t ht x y]
  rw [← (boxEvent_monotone t (sourceRow E y)).measure_iUnion, jointEvent_box_exhaustion]

/-- Actual all-real-times noncollision and absorption survival has the KM
probability. Product independence is supplied by the separate row-law adapter. -/
theorem pathLaw_survival_eq_kmDet (E : Environment) (dual : Bool) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (N + 1)) :
    BoundedNoncolliding.pathLaw E dual (sourceRow E x)
      (DetStructures.Path.JointEvent BoundedNoncolliding.Safe t (sourceRow E y)) =
      ENNReal.ofReal (kmDet E.rates dual t x y) := by
  rw [← killedMass_eq_survival E dual N t ht x y]
  exact (killedKMIdentity E dual (N + 1) t ht x y).2

end KM.BoundedKarlinMcGregor
