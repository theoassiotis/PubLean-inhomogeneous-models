module

public import KM.BoundedPaths
public import KM.Dynamics

                                                                      
                                                                          
                                                                      
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators
namespace KM.BoundedAlternating

abbrev Environment := KM.BoundedPaths.Environment
abbrev Sample (d : ℕ) := DetStructures.Path.Sample (KM.State d)

instance (d : ℕ) : TopologicalSpace (KM.State d) := ⊥
instance (d : ℕ) : DiscreteTopology (KM.State d) := ⟨rfl⟩
instance (d : ℕ) : MeasurableSpace (KM.State d) := ⊤
instance (d : ℕ) : MeasurableSingletonClass (KM.State d) := ⟨fun _ => trivial⟩

/-- Strict order restricted to the actual coordinates of a row. -/
def RowStrict (l : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ i j, i < j → j < KM.rowSize l → r i < r j

theorem rowSize_le_depth {d l : ℕ} (hl : l < d) : KM.rowSize l ≤ d := by
  unfold KM.rowSize
  omega

theorem rowStrict_of_neighbors (l : ℕ) (r : ℕ → ℕ)
    (h : ∀ i, i + 1 < KM.rowSize l → r i < r (i + 1)) : RowStrict l r := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i; exact h j hj
    · exact lt_trans (ih (by omega) (by omega)) (h j hj)

theorem adjacent_rowStrict {l : ℕ} (hl : 0 < l) (lower upper : ℕ → ℕ)
    (ha : KM.Adjacent l lower upper) : RowStrict l upper := by
  apply rowStrict_of_neighbors
  intro i hi
  unfold KM.Adjacent at ha
  split_ifs at ha with hp
  · exact lt_of_lt_of_le ((ha i (by omega)).2 hi) ((ha (i + 1) hi).1)
  · have hb : i < KM.rowSize (l - 1) := by
      unfold KM.rowSize at *
      omega
    exact lt_of_le_of_lt (ha i hb).1 (ha i hb).2

theorem repairRow_adjacent {l : ℕ} (hl : 0 < l) (lower old : ℕ → ℕ)
    (hs : RowStrict (l - 1) lower) :
    KM.Adjacent l lower (KM.repairRow l lower old) := by
  unfold KM.Adjacent
  split_ifs with hp
  · intro i hi
    have hir : i < KM.rowSize (l - 1) := by unfold KM.rowSize at *; omega
    simp only [KM.repairRow, hi, hp, ite_true]
    refine ⟨le_max_left _ _, ?_⟩
    intro hn
    have hnr : i + 1 < KM.rowSize (l - 1) := by unfold KM.rowSize at *; omega
    have hlt := hs i (i + 1) (by omega) hnr
    rw [ite_eq_left hn]
    apply max_lt
    · exact hlt
    · exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  · intro i hi
    have hir : i < KM.rowSize l := by unfold KM.rowSize at *; omega
    have hnext : i + 1 < KM.rowSize l := by unfold KM.rowSize at *; omega
    simp only [KM.repairRow, hir, hnext, hp, ite_false, hi, ite_true]
    constructor
    · apply max_le
      · by_cases he : i = 0
        · simp [he]
        · simp only [ite_eq_right he]
          have hs' := hs (i - 1) i (by omega) hi
          omega
      · exact min_le_right _ _
    · have hn : i + 1 ≠ 0 := by omega
      simp only [ite_eq_right hn, Nat.add_sub_cancel]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

theorem propagatedRows_before {d : ℕ} (a : KM.State d) (source index : ℕ)
    (dir : KM.Direction) {m : ℕ} (hm : m < source) :
    KM.propagatedRows a source index dir m = KM.entry a m := by
  cases m with
  | zero => simp [KM.propagatedRows, show source ≠ 0 by omega]
  | succ m => simp [KM.propagatedRows, hm]

theorem propagatedRows_good {d : ℕ} (a : KM.State d) (ha : KM.Admissible a)
    (source index : Fin d) (dir : KM.Direction)
    (he : KM.Enabled a source.val index.val dir) :
    ∀ m, m < d →
      RowStrict m (KM.propagatedRows a source.val index.val dir m) ∧
      (0 < m → KM.Adjacent m
        (KM.propagatedRows a source.val index.val dir (m - 1))
        (KM.propagatedRows a source.val index.val dir m)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    constructor
    · intro i j hij hj; unfold KM.rowSize at hj; omega
    · omega
  | succ m ih =>
    intro hm
    have hm' : m < d := by omega
    have prev := ih hm'
    by_cases hb : m + 1 < source.val
    · have hc := propagatedRows_before a source.val index.val dir hb
      have hcprev := propagatedRows_before a source.val index.val dir (m := m) (by omega)
      rw [hc]
      constructor
      · exact ha.2.1 ⟨m + 1, hm⟩
      · intro _
        rw [Nat.add_sub_cancel, hcprev]
        exact ha.2.2 (m + 1) (by omega) hm
    · by_cases heq : m + 1 = source.val
      · have hcprev := propagatedRows_before a source.val index.val dir (m := m) (by omega)
        have hadj := he.2.2.2 (by omega)
        have hrow : KM.propagatedRows a source.val index.val dir (m + 1) =
            KM.attemptedRow a source.val index.val dir := by
          simp [KM.propagatedRows, heq]
        rw [hrow]
        have hlink : KM.Adjacent (m + 1)
            (KM.propagatedRows a source.val index.val dir m)
            (KM.attemptedRow a source.val index.val dir) := by
          rw [hcprev]
          simpa only [← heq, Nat.add_sub_cancel] using hadj
        exact ⟨adjacent_rowStrict (by omega) _ _ hlink,
          fun _ => by simpa using hlink⟩
      · have hrow : KM.propagatedRows a source.val index.val dir (m + 1) =
            KM.repairRow (m + 1) (KM.propagatedRows a source.val index.val dir m)
              (KM.entry a (m + 1)) := by
          simp [KM.propagatedRows, hb, heq]
        rw [hrow]
        have hlink := repairRow_adjacent (l := m + 1) (by omega)
          (KM.propagatedRows a source.val index.val dir m) (KM.entry a (m + 1))
          (by simpa using prev.1)
        exact ⟨adjacent_rowStrict (by omega) _ _ hlink,
          fun _ => by simpa using hlink⟩

theorem entry_zero_of_dummy {d : ℕ} (a : KM.State d) (ha : KM.Admissible a)
    {m i : ℕ} (hm : m < d) (hi : KM.rowSize m ≤ i) : KM.entry a m i = 0 := by
  simp only [KM.entry, dite_eq_left hm]
  split_ifs with hid
  · exact ha.1 ⟨m, hm⟩ ⟨i, hid⟩ hi
  · rfl

theorem attemptedRow_zero_of_dummy {d : ℕ} (a : KM.State d) (ha : KM.Admissible a)
    (source index : Fin d) (dir : KM.Direction)
    (he : KM.Enabled a source.val index.val dir) {i : ℕ}
    (hi : KM.rowSize source.val ≤ i) :
    KM.attemptedRow a source.val index.val dir i = 0 := by
  have hne : i ≠ index.val := by have := he.2.1; omega
  simp only [KM.attemptedRow, Function.update_of_ne hne]
  exact entry_zero_of_dummy a ha source.isLt hi

theorem propagatedRows_zero_of_dummy {d : ℕ} (a : KM.State d) (ha : KM.Admissible a)
    (source index : Fin d) (dir : KM.Direction)
    (he : KM.Enabled a source.val index.val dir) {m i : ℕ}
    (hm : m < d) (hi : KM.rowSize m ≤ i) :
    KM.propagatedRows a source.val index.val dir m i = 0 := by
  cases m with
  | zero =>
    simp only [KM.propagatedRows]
    split_ifs with hs
    · have hi' : KM.rowSize source.val ≤ i := by simpa [hs] using hi
      simpa [hs] using attemptedRow_zero_of_dummy a ha source index dir he hi'
    · exact entry_zero_of_dummy a ha hm hi
  | succ m =>
    simp only [KM.propagatedRows]
    split_ifs with hb hs
    · exact entry_zero_of_dummy a ha hm hi
    · have heq : m + 1 = source.val := hs
      rw [heq]
      exact attemptedRow_zero_of_dummy a ha source index dir he (by simpa [heq] using hi)
    · simp [KM.repairRow, show ¬ i < KM.rowSize (m + 1) by omega]

theorem entry_clockMove {d : ℕ} (a : KM.State d) (ha : KM.Admissible a)
    (source index : Fin d) (dir : KM.Direction)
    (he : KM.Enabled a source.val index.val dir) {m : ℕ} (hm : m < d) :
    KM.entry (KM.clockMove a source index dir) m =
      KM.propagatedRows a source.val index.val dir m := by
  funext i
  by_cases hi : i < KM.rowSize m
  · have hid : i < d := lt_of_lt_of_le hi (rowSize_le_depth hm)
    simp [KM.entry, KM.clockMove, he, hm, hid, hi]
  · have hz := propagatedRows_zero_of_dummy a ha source index dir he hm (i := i)
      (by omega)
    rw [hz]
    unfold KM.entry
    split_ifs with hm'
    · simp [KM.clockMove, he, hi]
    all_goals rfl

                                                                          
theorem clockMove_admissible {d : ℕ} (a : KM.State d) (ha : KM.Admissible a)
    (source index : Fin d) (dir : KM.Direction) :
    KM.Admissible (KM.clockMove a source index dir) := by
  classical
  by_cases he : KM.Enabled a source.val index.val dir
  · refine ⟨?_, ?_, ?_⟩
    · intro l i hi
      simp [KM.clockMove, he, show ¬ i.val < KM.rowSize l.val by omega]
    · intro l i j hij hj
      rw [entry_clockMove a ha source index dir he l.isLt]
      exact (propagatedRows_good a ha source index dir he l.val l.isLt).1 i j hij hj
    · intro l hl hld
      rw [entry_clockMove a ha source index dir he hld,
        entry_clockMove a ha source index dir he (show l - 1 < d by omega)]
      exact (propagatedRows_good a ha source index dir he l hld).2 hl
  · simpa [KM.clockMove, he] using ha

theorem entry_packed {d : ℕ} {l i : ℕ} (hl : l < d) (hi : i < KM.rowSize l) :
    KM.entry (KM.packed d) l i = i := by
  have hid : i < d := lt_of_lt_of_le hi (rowSize_le_depth hl)
  simp [KM.entry, KM.packed, hl, hid, hi]

/-- The packed finite array is an admissible initial condition. -/
theorem packed_admissible (d : ℕ) : KM.Admissible (KM.packed d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l i hi
    simp [KM.packed, show ¬ i.val < KM.rowSize l.val by omega]
  · intro l i j hij hj
    rw [entry_packed l.isLt (lt_trans hij hj), entry_packed l.isLt hj]
    exact hij
  · intro l hl hld
    have hprev : l - 1 < d := by omega
    unfold KM.Adjacent
    split_ifs with hp
    · intro i hi
      have hip : i < KM.rowSize (l - 1) := by unfold KM.rowSize at *; omega
      rw [entry_packed hprev hip, entry_packed hld hi]
      refine ⟨le_rfl, ?_⟩
      intro hn
      have hnp : i + 1 < KM.rowSize (l - 1) := by unfold KM.rowSize at *; omega
      rw [entry_packed hprev hnp]
      omega
    · intro i hi
      have hir : i < KM.rowSize l := by unfold KM.rowSize at *; omega
      have hnr : i + 1 < KM.rowSize l := by unfold KM.rowSize at *; omega
      rw [entry_packed hprev hi, entry_packed hld hir, entry_packed hld hnr]
      omega

/-- One extra clock unit handles depth zero as well as positive depths. -/
def clock (E : Environment) (d : ℕ) : ℝ :=
  ((Fintype.card (KM.Clock d) : ℝ) + 1) * E.clock

theorem clock_pos (E : Environment) (d : ℕ) : 0 < clock E d := by
  unfold clock
  exact mul_pos (by positivity) E.clock_pos

theorem clockRate_nonneg (E : Environment) {d : ℕ} (a : KM.State d)
    (c : KM.Clock d) : 0 ≤ KM.clockRate E.rates a c := by
  unfold KM.clockRate
  split_ifs with hi
  · cases hd : c.2.2
    · simpa only [← KM.BoundedPaths.birthRate_eq_active] using
        KM.BoundedPaths.birthRate_nonneg E (KM.Level.ofHeight c.1.val).isDual (a c.1 c.2.1)
    · simpa only [← KM.BoundedPaths.deathRate_eq_active] using
        KM.BoundedPaths.deathRate_nonneg E (KM.Level.ofHeight c.1.val).isDual (a c.1 c.2.1)
  · exact le_rfl

theorem clockRate_le (E : Environment) {d : ℕ} (a : KM.State d)
    (c : KM.Clock d) : KM.clockRate E.rates a c ≤ E.clock := by
  have hb := KM.BoundedPaths.birthRate_nonneg E (KM.Level.ofHeight c.1.val).isDual
    (a c.1 c.2.1)
  have hd := KM.BoundedPaths.deathRate_nonneg E (KM.Level.ofHeight c.1.val).isDual
    (a c.1 c.2.1)
  have ht := KM.BoundedPaths.totalRate_le E (KM.Level.ofHeight c.1.val).isDual
    (a c.1 c.2.1)
  rw [KM.BoundedPaths.birthRate_eq_active] at hb ht
  rw [KM.BoundedPaths.deathRate_eq_active] at hd ht
  unfold KM.clockRate
  split_ifs with hi
  · cases he : c.2.2 <;> dsimp <;> linarith
  · exact E.clock_pos.le

def totalRate (E : Environment) {d : ℕ} (a : KM.State d) : ℝ :=
  ∑ c : KM.Clock d, KM.clockRate E.rates a c

theorem totalRate_nonneg (E : Environment) {d : ℕ} (a : KM.State d) :
    0 ≤ totalRate E a := Finset.sum_nonneg (fun c _ => clockRate_nonneg E a c)

theorem totalRate_le (E : Environment) {d : ℕ} (a : KM.State d) :
    totalRate E a ≤ clock E d := by
  calc
    totalRate E a ≤ ∑ _c : KM.Clock d, E.clock :=
      Finset.sum_le_sum (fun c _ => clockRate_le E a c)
    _ = (Fintype.card (KM.Clock d) : ℝ) * E.clock := by simp
    _ ≤ clock E d := by unfold clock; nlinarith [E.clock_pos]

/-- A real atom at an actual array state. -/
def atom {d : ℕ} (x : KM.State d) (r : ℝ) (y : KM.State d) : ℝ :=
  if y = x then r else 0

theorem atom_hasSum {d : ℕ} (x : KM.State d) (r : ℝ) :
    HasSum (atom x r) r := hasSum_ite_eq x r

theorem atom_nonneg {d : ℕ} (x y : KM.State d) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ atom x r y := by simp only [atom]; split_ifs <;> positivity

/-- Invalid initial arrays are absorbing. Every valid row is the sum of the
actual direction/cell clock atoms and an explicit nonnegative holding atom. -/
def holding (E : Environment) {d : ℕ} (a b : KM.State d) : ℝ := by
  classical
  exact if KM.Admissible a then
    (∑ c : KM.Clock d,
      atom (KM.clockMove a c.1 c.2.1 c.2.2) (KM.clockRate E.rates a c / clock E d) b) +
      atom a (1 - totalRate E a / clock E d) b
  else atom a 1 b

theorem holding_nonneg (E : Environment) {d : ℕ} (a b : KM.State d) :
    0 ≤ holding E a b := by
  classical
  unfold holding
  split_ifs with ha
  · apply add_nonneg
    · exact Finset.sum_nonneg (fun c _ => atom_nonneg _ _
        (div_nonneg (clockRate_nonneg E a c) (clock_pos E d).le))
    · exact atom_nonneg _ _ (sub_nonneg.mpr
        ((div_le_one (clock_pos E d)).mpr (totalRate_le E a)))
  · exact atom_nonneg _ _ zero_le_one

theorem holding_hasSum (E : Environment) {d : ℕ} (a : KM.State d) :
    HasSum (holding E a) 1 := by
  classical
  unfold holding
  split_ifs with ha
  · have hs := (hasSum_sum (s := Finset.univ)
      (fun c _ => atom_hasSum (KM.clockMove a c.1 c.2.1 c.2.2)
        (KM.clockRate E.rates a c / clock E d))).add
      (atom_hasSum a (1 - totalRate E a / clock E d))
    simpa [totalRate, Finset.sum_div] using hs
  · exact atom_hasSum a 1

theorem holding_countingProbability (E : Environment) {d : ℕ} (a : KM.State d) :
    DetStructures.CountingProbability (holding E a) :=
  ⟨holding_nonneg E a, (holding_hasSum E a).summable, (holding_hasSum E a).tsum_eq⟩

/-- Actual independent exponential clock and infinite stochastic skeleton. -/
def pathLaw (E : Environment) {d : ℕ} (a : KM.State d) : Measure (Sample d) :=
  DetStructures.Path.pathMeasure (clock E d) (holding E) (holding_countingProbability E) a

def process {d : ℕ} (t : ℝ) (ω : Sample d) : KM.State d :=
  DetStructures.Path.timeState t ω

def kernel (E : Environment) (d : ℕ) : ℝ → KM.State d → KM.State d → ℝ :=
  DetStructures.poissonEvolution (clock E d) (holding E)

instance pathLaw_probability (E : Environment) {d : ℕ} (a : KM.State d) :
    IsProbabilityMeasure (pathLaw E a) :=
  DetStructures.Path.pathMeasure_probability (clock_pos E d) _ _ a

theorem process_measurable {d : ℕ} (t : ℝ) : Measurable (process (d := d) t) :=
  DetStructures.Path.measurable_timeState t

theorem process_cadlag {d : ℕ} (ω : Sample d) :
    IsCadlag (fun t : ℝ => process t ω) :=
  DetStructures.Path.timeState_isCadlag ω

@[simp] theorem process_zero {d : ℕ} (ω : Sample d) : process 0 ω = ω.2 0 :=
  DetStructures.Path.timeState_zero ω

theorem pathLaw_fdd (E : Environment) {d : ℕ} (x : KM.State d)
    {n : ℕ} (times : Fin (n + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (n + 1) → KM.State d) :
    pathLaw E x {ω | (fun j => process (times j) ω) = a} =
      ENNReal.ofReal (DetStructures.fdd (kernel E d)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) :=
  DetStructures.Path.pathMeasure_fdd (clock_pos E d) _ _ x times hmono a

theorem kernel_stochasticSemigroup (E : Environment) (d : ℕ) :
    DetStructures.StochasticSemigroup (kernel E d) :=
  DetStructures.poissonEvolution_stochasticSemigroup
    (holding_countingProbability E) (clock E d) (clock_pos E d).le

                                                                              
                                                        
def clockGenerator (E : Environment) {d : ℕ} (a b : KM.State d) : ℝ := by
  classical
  exact if KM.Admissible a then ∑ c : KM.Clock d,
    KM.clockRate E.rates a c *
      (DetStructures.delta (KM.clockMove a c.1 c.2.1 c.2.2) b -
       DetStructures.delta a b)
  else 0

theorem atom_eq_mul_delta {d : ℕ} (x y : KM.State d) (r : ℝ) :
    atom x r y = r * DetStructures.delta x y := by
  classical
  by_cases h : y = x
  · subst y; simp [atom, DetStructures.delta]
  · simp [atom, DetStructures.delta, h, Ne.symm h]

theorem clockGenerator_eq_holding (E : Environment) {d : ℕ} (a b : KM.State d) :
    clockGenerator E a b = clock E d * (holding E a b - DetStructures.delta a b) := by
  classical
  by_cases ha : KM.Admissible a
  · simp only [clockGenerator, holding, ha, ite_true, atom_eq_mul_delta]
    have hs : (∑ c : KM.Clock d, KM.clockRate E.rates a c / clock E d *
        DetStructures.delta (KM.clockMove a c.1 c.2.1 c.2.2) b) =
        (∑ c : KM.Clock d, KM.clockRate E.rates a c *
          DetStructures.delta (KM.clockMove a c.1 c.2.1 c.2.2) b) / clock E d := by
      simp_rw [div_mul_eq_mul_div]
      exact (Finset.sum_div ..).symm
    rw [hs]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, totalRate]
    field_simp [(clock_pos E d).ne']
    ring
  · simp [clockGenerator, holding, ha, atom_eq_mul_delta]

theorem clockGenerator_eq_arrayGenerator (E : Environment) {d : ℕ}
    (a b : KM.State d) : clockGenerator E a b = KM.arrayGenerator E.rates d a b := by
  classical
  by_cases ha : KM.Admissible a
  · by_cases hb : KM.Admissible b
    · by_cases hab : a = b
      · subst b
        simp only [clockGenerator, KM.arrayGenerator, ha, and_self, ite_true,
          DetStructures.delta, ite_true, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro c hc
        by_cases hm : KM.clockMove a c.1 c.2.1 c.2.2 = a <;> simp [hm]
      · simp only [clockGenerator, KM.arrayGenerator, ha, hb, and_self, ite_true,
          hab, ite_false, DetStructures.delta, sub_zero, mul_ite, mul_one, mul_zero]
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      simp only [clockGenerator, KM.arrayGenerator, ha, hb, and_false, ite_false,
        ite_true, DetStructures.delta, hab, sub_zero]
      apply Finset.sum_eq_zero
      intro c hc
      have hm : KM.clockMove a c.1 c.2.1 c.2.2 ≠ b := by
        intro h
        exact hb (h ▸ clockMove_admissible a ha c.1 c.2.1 c.2.2)
      simp [hm]
  · simp [clockGenerator, KM.arrayGenerator, ha]

                                                                          
theorem generator_eq_holding (E : Environment) {d : ℕ} (a b : KM.State d) :
    KM.arrayGenerator E.rates d a b =
      clock E d * (holding E a b - DetStructures.delta a b) := by
  rw [← clockGenerator_eq_arrayGenerator]
  exact clockGenerator_eq_holding E a b

                                                                     
theorem kernel_hasDerivAt_zero (E : Environment) {d : ℕ} (a b : KM.State d) :
    HasDerivAt (fun t => kernel E d t a b) (KM.arrayGenerator E.rates d a b) 0 := by
  rw [generator_eq_holding]
  exact DetStructures.poissonEvolution_hasDerivAt_zero
    (holding_countingProbability E) (clock E d) a b

/-- Both marginals retain the actual clock and stochastic skeleton laws. -/
theorem pathLaw_skeleton (E : Environment) {d : ℕ} (a : KM.State d) :
    (pathLaw E a).map Prod.snd =
      DetStructures.Path.trajectoryMeasure (holding E) (holding_countingProbability E) a := by
  let := DetStructures.Path.Clock.clockMeasure_probability (clock_pos E d)
  simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_snd_prod,
    measure_univ, one_smul]

theorem pathLaw_clock (E : Environment) {d : ℕ} (a : KM.State d) :
    (pathLaw E a).map Prod.fst = DetStructures.Path.Clock.clockMeasure (clock E d) := by
  simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_fst_prod,
    measure_univ, one_smul]

theorem pathLaw_initial (E : Environment) {d : ℕ} (a : KM.State d) :
    (pathLaw E a).map (process 0) = Measure.dirac a := by
  let := DetStructures.Path.Clock.clockMeasure_probability (clock_pos E d)
  have he : process (d := d) 0 = (fun z : ℕ → KM.State d => z 0) ∘ Prod.snd := by
    funext ω
    exact process_zero ω
  rw [he, ← Measure.map_map (measurable_pi_apply 0) measurable_snd]
  simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact DetStructures.Path.trajectoryMeasure_initial _ _ a

theorem pathLaw_ae_start (E : Environment) {d : ℕ} (a : KM.State d) :
    ∀ᵐ ω ∂pathLaw E a, process 0 ω = a := by
  have h : ∀ᵐ b ∂(pathLaw E a).map (process 0), b = a := by
    rw [pathLaw_initial]
    simp
  exact ae_of_ae_map (process_measurable 0).aemeasurable h

theorem transitionKernel_ae_nonzero (E : Environment) {d : ℕ} (a : KM.State d) :
    ∀ᵐ b ∂DetStructures.Path.transitionKernel (holding E)
      (holding_countingProbability E) a, holding E a b ≠ 0 := by
  rw [ae_iff]
  change (DetStructures.Path.rowPMF (holding E)
    (holding_countingProbability E) a).toMeasure {b | ¬ holding E a b ≠ 0} = 0
  rw [PMF.toMeasure_apply _ (Set.to_countable _ |>.measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  change (if ¬ holding E a b ≠ 0 then ENNReal.ofReal (holding E a b) else 0) = 0
  by_cases hb : holding E a b = 0 <;> simp [hb]

theorem trajectory_ae_supported_updates (E : Environment) {d : ℕ} (a : KM.State d) :
    ∀ᵐ Z ∂DetStructures.Path.trajectoryMeasure (holding E)
      (holding_countingProbability E) a, ∀ n,
      holding E (Z n) (Z (n + 1)) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  have hc : ∀ᵐ z ∂(DetStructures.Path.trajectoryMeasure (holding E)
      (holding_countingProbability E) a).map (Preorder.frestrictLe n),
      ∀ᵐ y ∂DetStructures.Path.historyKernel (holding E)
        (holding_countingProbability E) n z,
        holding E (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) y ≠ 0 :=
    Filter.Eventually.of_forall (fun z => transitionKernel_ae_nonzero E _)
  have hj := Measure.ae_compProd_of_ae_ae
    (p := fun z : (Finset.Iic n → KM.State d) × KM.State d =>
      holding E (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) z.2 ≠ 0)
    (Set.to_countable _ |>.measurableSet) hc
  rw [DetStructures.Path.trajectoryMeasure_prefix_next] at hj
  exact ae_of_ae_map
    (f := fun Z : ℕ → KM.State d => (Preorder.frestrictLe n Z, Z (n + 1))) (by fun_prop) hj

theorem pathLaw_ae_supported_updates (E : Environment) {d : ℕ} (a : KM.State d) :
    ∀ᵐ ω ∂pathLaw E a, ∀ n, holding E (ω.2 n) (ω.2 (n + 1)) ≠ 0 := by
  have h : ∀ᵐ Z ∂(pathLaw E a).map Prod.snd, ∀ n,
      holding E (Z n) (Z (n + 1)) ≠ 0 := by
    rw [pathLaw_skeleton]
    exact trajectory_ae_supported_updates E a
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- Every nontrivial embedded update is an enabled active-cell clock move
with strictly positive specified rate. -/
theorem holding_ne_zero_update (E : Environment) {d : ℕ} (a b : KM.State d)
    (h : holding E a b ≠ 0) :
    b = a ∨ ∃ c : KM.Clock d,
      c.2.1.val < KM.rowSize c.1.val ∧
      KM.Enabled a c.1.val c.2.1.val c.2.2 ∧
      KM.clockMove a c.1 c.2.1 c.2.2 = b ∧ 0 < KM.clockRate E.rates a c := by
  classical
  by_cases hba : b = a
  · exact Or.inl hba
  right
  have ha : KM.Admissible a := by
    by_contra hn
    exact h (by simp [holding, hn, atom, hba])
  have hs : (∑ c : KM.Clock d,
      atom (KM.clockMove a c.1 c.2.1 c.2.2)
        (KM.clockRate E.rates a c / clock E d) b) ≠ 0 := by
    simpa only [holding, ha, ite_true, atom, hba, ite_false, add_zero] using h
  obtain ⟨c, hc, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hm : b = KM.clockMove a c.1 c.2.1 c.2.2 := by
    by_contra hn
    exact hterm (by simp [atom, hn])
  have hr : KM.clockRate E.rates a c ≠ 0 := by
    intro hz
    exact hterm (by simp [atom, hz])
  have hi : c.2.1.val < KM.rowSize c.1.val := by
    by_contra hn
    exact hr (by simp [KM.clockRate, hn])
  have he : KM.Enabled a c.1.val c.2.1.val c.2.2 := by
    by_contra hn
    have hm' : KM.clockMove a c.1 c.2.1 c.2.2 = a := by simp [KM.clockMove, hn]
    exact hba (hm.trans hm')
  exact ⟨c, hi, he, hm.symm, lt_of_le_of_ne (clockRate_nonneg E a c) (Ne.symm hr)⟩

theorem pathLaw_ae_clock_updates (E : Environment) {d : ℕ} (a : KM.State d) :
    ∀ᵐ ω ∂pathLaw E a, ∀ n,
      ω.2 (n + 1) = ω.2 n ∨ ∃ c : KM.Clock d,
        c.2.1.val < KM.rowSize c.1.val ∧
        KM.Enabled (ω.2 n) c.1.val c.2.1.val c.2.2 ∧
        KM.clockMove (ω.2 n) c.1 c.2.1 c.2.2 = ω.2 (n + 1) ∧
        0 < KM.clockRate E.rates (ω.2 n) c := by
  filter_upwards [pathLaw_ae_supported_updates E a] with ω hω
  intro n
  exact holding_ne_zero_update E _ _ (hω n)

/-- No positive transition can leave the interlacing arrays. -/
theorem holding_zero_of_not_admissible (E : Environment) {d : ℕ}
    (a b : KM.State d) (ha : KM.Admissible a) (hb : ¬ KM.Admissible b) :
    holding E a b = 0 := by
  classical
  have hne : b ≠ a := fun h => hb (h.symm ▸ ha)
  simp only [holding, ha, ite_true, atom, hne, ite_false, add_zero]
  apply Finset.sum_eq_zero
  intro c hc
  have hm : b ≠ KM.clockMove a c.1 c.2.1 c.2.2 := by
    intro h
    exact hb (h.symm ▸ clockMove_admissible a ha c.1 c.2.1 c.2.2)
  simp [hm]

/-- Admissibility holds simultaneously at all real times, including the wall
and all dummy coordinates. -/
theorem pathLaw_ae_admissible (E : Environment) {d : ℕ}
    (a : KM.State d) (ha : KM.Admissible a) :
    ∀ᵐ ω ∂pathLaw E a, ∀ t : ℝ, KM.Admissible (process t ω) := by
  filter_upwards [pathLaw_ae_supported_updates E a, pathLaw_ae_start E a] with ω hω hstart
  have hZ : ∀ n, KM.Admissible (ω.2 n) := by
    intro n
    induction n with
    | zero =>
      have hs : ω.2 0 = a := by simpa only [process_zero] using hstart
      rw [hs]
      exact ha
    | succ n ih =>
      by_contra hb
      exact hω n (holding_zero_of_not_admissible E _ _ ih hb)
  intro t
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simpa only [process, DetStructures.Path.timeState, ite_eq_left hG] using
      hZ (DetStructures.Path.Clock.count t ω.1)
  · simpa only [process, DetStructures.Path.timeState, ite_eq_right hG] using hZ 0

/-- The constructed clock is locally finite almost surely. -/
theorem pathLaw_ae_goodClock (E : Environment) {d : ℕ} (a : KM.State d) :
    ∀ᵐ ω ∂pathLaw E a, DetStructures.Path.Clock.GoodClock ω.1 := by
  have h : ∀ᵐ z ∂(pathLaw E a).map Prod.fst,
      DetStructures.Path.Clock.GoodClock z := by
    rw [pathLaw_clock]
    exact DetStructures.Path.Clock.ae_goodClock (clock_pos E d)
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem pathLaw_packed_ae_admissible (E : Environment) (d : ℕ) :
    ∀ᵐ ω ∂pathLaw E (KM.packed d), ∀ t : ℝ, KM.Admissible (process t ω) :=
  pathLaw_ae_admissible E (KM.packed d) (packed_admissible d)

/-- Actual killed endpoint laws for any chosen admissible-state domain. -/
theorem pathLaw_survival (E : Environment) {d : ℕ}
    (safe : KM.State d → Prop) (t : ℝ) (ht : 0 ≤ t) (a b : {x // safe x}) :
    (pathLaw E a.val).real (DetStructures.Path.JointEvent safe t b.val) =
      DetStructures.poissonEvolution (clock E d)
        (fun x y : {x // safe x} => holding E x.val y.val) t a b :=
  DetStructures.Path.jointEvent_real_eq_poisson (clock_pos E d) _ _ safe t ht a b

                                                                          
                                                                         
def KernelMatchesMinimalTarget (E : Environment) : Prop :=
  ∀ d (t : ℝ), 0 ≤ t → ∀ a b : KM.State d,
    KM.Admissible a → KM.Admissible b →
    ENNReal.ofReal (kernel E d t a b) = KM.pushBlockMass E.rates t a b

#print axioms clockMove_admissible
#print axioms holding_countingProbability
#print axioms pathLaw_probability
#print axioms process_measurable
#print axioms process_cadlag
#print axioms pathLaw_fdd
#print axioms generator_eq_holding
#print axioms kernel_hasDerivAt_zero
#print axioms pathLaw_ae_admissible
#print axioms pathLaw_ae_clock_updates
#print axioms pathLaw_ae_goodClock

end KM.BoundedAlternating
