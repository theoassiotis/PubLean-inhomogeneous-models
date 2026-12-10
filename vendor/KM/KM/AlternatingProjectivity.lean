module

public import KM.AlternatingBoxComparison
public import DetStructures.Uniformization.Lumping
public import KM.UniformizationClock

                                                                            
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators ENNReal
namespace KM.AlternatingProjectivity
open BoundedAlternating

def restrictState {m n : ℕ} (h : m ≤ n) (a : KM.State n) : KM.State m :=
  fun l i => a (Fin.castLE h l) (Fin.castLE h i)

@[simp] theorem restrict_packed {m n : ℕ} (h : m ≤ n) :
    restrictState h (KM.packed n) = KM.packed m := rfl

theorem entry_restrict {m n : ℕ} (h : m ≤ n) (a : KM.State n)
    (ha : KM.Admissible a) {l : ℕ} (hl : l < m) :
    KM.entry (restrictState h a) l = KM.entry a l := by
  funext i
  have hln : l < n := lt_of_lt_of_le hl h
  by_cases hi : i < m
  · simp [KM.entry, restrictState, hl, hln, hi, lt_of_lt_of_le hi h]
  · have hz : KM.entry a l i = 0 := entry_zero_of_dummy a ha hln
      (by have := rowSize_le_depth hl; omega)
    rw [hz]
    simp [KM.entry, hl, hi]

theorem restrict_admissible {m n : ℕ} (h : m ≤ n) (a : KM.State n)
    (ha : KM.Admissible a) : KM.Admissible (restrictState h a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l i hi
    exact ha.1 (Fin.castLE h l) (Fin.castLE h i) hi
  · intro l i j hij hj
    rw [entry_restrict h a ha l.isLt]
    exact ha.2.1 (Fin.castLE h l) i j hij hj
  · intro l hl hlm
    rw [entry_restrict h a ha hlm,
      entry_restrict h a ha (show l - 1 < m by omega)]
    exact ha.2.2 l hl (lt_of_lt_of_le hlm h)

theorem attemptedRow_restrict {m n : ℕ} (h : m ≤ n) (a : KM.State n)
    (ha : KM.Admissible a) {l : ℕ} (hl : l < m) (i : ℕ) (dir : KM.Direction) :
    KM.attemptedRow (restrictState h a) l i dir = KM.attemptedRow a l i dir := by
  unfold KM.attemptedRow
  rw [entry_restrict h a ha hl]

theorem enabled_restrict {m n : ℕ} (h : m ≤ n) (a : KM.State n)
    (ha : KM.Admissible a) (l i : Fin m) (dir : KM.Direction) :
    KM.Enabled (restrictState h a) l.val i.val dir ↔ KM.Enabled a l.val i.val dir := by
  unfold KM.Enabled
  simp only [l.isLt, lt_of_lt_of_le l.isLt h, true_and,
    entry_restrict h a ha l.isLt, attemptedRow_restrict h a ha l.isLt]
  by_cases hl : 0 < l.val
  · rw [entry_restrict h a ha (show l.val - 1 < m by omega)]
  · simp [hl]

theorem propagatedRows_restrict {m n : ℕ} (h : m ≤ n) (a : KM.State n)
    (ha : KM.Admissible a) (source index : Fin m) (dir : KM.Direction)
    {l : ℕ} (hl : l < m) :
    KM.propagatedRows (restrictState h a) source.val index.val dir l =
      KM.propagatedRows a source.val index.val dir l := by
  induction l with
  | zero => simp [KM.propagatedRows, entry_restrict h a ha hl,
      attemptedRow_restrict h a ha hl]
  | succ l ih =>
    simp only [KM.propagatedRows, entry_restrict h a ha hl,
      attemptedRow_restrict h a ha hl, ih (by omega)]

theorem clockMove_restrict {m n : ℕ} (h : m ≤ n) (a : KM.State n)
    (ha : KM.Admissible a) (l i : Fin m) (dir : KM.Direction) :
    restrictState h (KM.clockMove a (Fin.castLE h l) (Fin.castLE h i) dir) =
      KM.clockMove (restrictState h a) l i dir := by
  have he := enabled_restrict h a ha l i dir
  unfold KM.clockMove
  simp only [Fin.val_castLE, ← he]
  split_ifs with he'
  · funext j k
    simp only [restrictState, Fin.val_castLE]
    rw [propagatedRows_restrict h a ha l i dir j.isLt]
  · rfl

theorem clockMove_restrict_above {m n : ℕ} (h : m ≤ n) (a : KM.State n)
    (ha : KM.Admissible a) (l i : Fin n) (dir : KM.Direction) (hl : m ≤ l.val) :
    restrictState h (KM.clockMove a l i dir) = restrictState h a := by
  unfold KM.clockMove
  split_ifs with he
  · funext j k
    simp only [restrictState, Fin.val_castLE]
    have hj : j.val < l.val := lt_of_lt_of_le j.isLt hl
    rw [propagatedRows_before a l.val i.val dir hj]
    by_cases hk : k.val < KM.rowSize j.val
    · simp [KM.entry, hk, lt_of_lt_of_le j.isLt h, lt_of_lt_of_le k.isLt h]
      rfl
    · simp only [hk, ite_false]
      symm
      exact ha.1 (Fin.castLE h j) (Fin.castLE h k) (by simpa only [Fin.val_castLE] using Nat.le_of_not_gt hk)
  · rfl

def embedClock {m n : ℕ} (h : m ≤ n) (c : KM.Clock m) : KM.Clock n :=
  (Fin.castLE h c.1, Fin.castLE h c.2.1, c.2.2)

theorem embedClock_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (embedClock h) := by
  intro c d he
  apply Prod.ext
  · exact Fin.ext (congrArg (fun z : KM.Clock n => z.1.val) he)
  · apply Prod.ext
    · exact Fin.ext (congrArg (fun z : KM.Clock n => z.2.1.val) he)
    · exact congrArg (fun z : KM.Clock n => z.2.2) he

theorem clockRate_restrict (E : Environment) {m n : ℕ} (h : m ≤ n)
    (a : KM.State n) (c : KM.Clock m) :
    KM.clockRate E.rates a (embedClock h c) =
      KM.clockRate E.rates (restrictState h a) c := by
  rfl

theorem projection_generator (E : Environment) {m n : ℕ} (h : m ≤ n)
    (a : KM.State n) (ha : KM.Admissible a) (b : KM.State m) :
    (∑ c : KM.Clock n, KM.clockRate E.rates a c *
      (DetStructures.delta (restrictState h (KM.clockMove a c.1 c.2.1 c.2.2)) b -
       DetStructures.delta (restrictState h a) b)) =
    ∑ c : KM.Clock m, KM.clockRate E.rates (restrictState h a) c *
      (DetStructures.delta (KM.clockMove (restrictState h a) c.1 c.2.1 c.2.2) b -
       DetStructures.delta (restrictState h a) b) := by
  symm
  apply Fintype.sum_of_injective (embedClock h) (embedClock_injective h)
  · intro c hc
    by_cases hl : m ≤ c.1.val
    · rw [clockMove_restrict_above h a ha c.1 c.2.1 c.2.2 hl, sub_self, mul_zero]
    · have hi : m ≤ c.2.1.val := by
        by_contra hi
        apply hc
        exact ⟨(⟨c.1.val, by omega⟩, ⟨c.2.1.val, by omega⟩, c.2.2), rfl⟩
      have hactive : ¬ c.2.1.val < KM.rowSize c.1.val := by
        have := rowSize_le_depth (show c.1.val < m by omega)
        omega
      simp [KM.clockRate, hactive]
  · intro c
    rw [clockRate_restrict]
    have hm := clockMove_restrict h a ha c.1 c.2.1 c.2.2
    simpa only [embedClock] using congrArg
      (fun z => KM.clockRate E.rates (restrictState h a) c *
        (DetStructures.delta z b - DetStructures.delta (restrictState h a) b)) hm.symm

theorem holding_pushforward {β : Type*} (E : Environment) {n : ℕ}
    (π : KM.State n → β) (a : KM.State n) (ha : KM.Admissible a) (b : β) :
    DetStructures.countingPushforward π (holding E a) b =
      (∑ c : KM.Clock n, KM.clockRate E.rates a c / clock E n *
        DetStructures.delta (π (KM.clockMove a c.1 c.2.1 c.2.2)) b) +
      (1 - totalRate E a / clock E n) * DetStructures.delta (π a) b := by
  have hd (s : KM.State n) (v : ℝ) :
      HasSum (fun a' => atom s v a' * DetStructures.delta (π a') b)
        (v * DetStructures.delta (π s) b) := by
    convert hasSum_single s (fun a' ha' => ?_) using 1
    · simp [atom]
    · simp [atom, ha']
  have hs := (hasSum_sum (s := (Finset.univ : Finset (KM.Clock n)))
    (fun c _ => hd (KM.clockMove a c.1 c.2.1 c.2.2)
      (KM.clockRate E.rates a c / clock E n))).add
    (hd a (1 - totalRate E a / clock E n))
  rw [DetStructures.countingPushforward_eq_delta]
  convert hs.tsum_eq using 1
  congr 1
  funext a'
  simp only [holding, ha, ite_true, add_mul, Finset.sum_mul]

theorem holding_pushforward_generator {β : Type*} (E : Environment) {n : ℕ}
    (π : KM.State n → β) (a : KM.State n) (ha : KM.Admissible a) (b : β) :
    DetStructures.countingPushforward π (holding E a) b =
      DetStructures.delta (π a) b +
      (∑ c : KM.Clock n, KM.clockRate E.rates a c *
        (DetStructures.delta (π (KM.clockMove a c.1 c.2.1 c.2.2)) b -
         DetStructures.delta (π a) b)) / clock E n := by
  rw [holding_pushforward E π a ha b]
  have hsum : (∑ c : KM.Clock n, KM.clockRate E.rates a c / clock E n *
      DetStructures.delta (π (KM.clockMove a c.1 c.2.1 c.2.2)) b) =
      (∑ c : KM.Clock n, KM.clockRate E.rates a c *
        DetStructures.delta (π (KM.clockMove a c.1 c.2.1 c.2.2)) b) / clock E n := by
    simp_rw [div_mul_eq_mul_div]
    exact (Finset.sum_div ..).symm
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, totalRate]
  ring

/-- The exact projected row, at the larger clock, inserts only dummy holds. -/
theorem holding_projection (E : Environment) {m n : ℕ} (h : m ≤ n)
    (a : KM.State n) (ha : KM.Admissible a) (b : KM.State m) :
    DetStructures.countingPushforward (restrictState h) (holding E a) b =
      UniformizationClock.lazify (clock E m / clock E n) (holding E)
        (restrictState h a) b := by
  rw [holding_pushforward_generator E _ a ha b, projection_generator E h a ha b]
  have hg := clockGenerator_eq_holding E (restrictState h a) b
  simp only [clockGenerator, restrict_admissible h a ha, ite_true] at hg
  rw [hg]
  unfold UniformizationClock.lazify
  ring

theorem clock_mono (E : Environment) {m n : ℕ} (h : m ≤ n) :
    clock E m ≤ clock E n := by
  have hd : Fintype.card KM.Direction = 2 := by decide
  have hcard : Fintype.card (KM.Clock m) ≤ Fintype.card (KM.Clock n) := by
    simp only [KM.Clock, Fintype.card_prod, Fintype.card_fin, hd]
    exact Nat.mul_le_mul h (Nat.mul_le_mul_right 2 h)
  unfold clock
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hcard 1)
    E.clock_pos.le

/-- Lumping only needs the one-step identity on an invariant support. -/
theorem matrixPower_lumping_on {α β : Type*} {p : α → α → ℝ} {q : β → β → ℝ}
    (hp : ∀ a, DetStructures.CountingProbability (p a))
    (hq : ∀ b, DetStructures.CountingProbability (q b))
    (A : α → Prop) (hA : ∀ a b, A a → ¬ A b → p a b = 0)
    (π : α → β) (hπ : ∀ a, A a → ∀ b,
      DetStructures.countingPushforward π (p a) b = q (π a) b)
    (k : ℕ) (a : α) (ha : A a) (b : β) :
    DetStructures.countingPushforward π (DetStructures.matrixPower p k a) b =
      DetStructures.matrixPower q k (π a) b := by
  induction k generalizing a b with
  | zero => exact DetStructures.countingPushforward_delta π a b
  | succ k ih =>
    rw [DetStructures.countingPushforward_eq_delta]
    change (∑' c, (∑' d, p a d * DetStructures.matrixPower p k d c) *
      DetStructures.delta (π c) b) = _
    rw [DetStructures.counting_matrix_assoc hp (DetStructures.matrixPower_countingProbability hp k)
      (fun c => DetStructures.delta_countingProbability (π c)) a b]
    simp only [← DetStructures.countingPushforward_eq_delta]
    have he : (∑' d, p a d * DetStructures.countingPushforward π
        (DetStructures.matrixPower p k d) b) =
        ∑' d, p a d * DetStructures.matrixPower q k (π d) b := by
      apply tsum_congr
      intro d
      by_cases hd : A d
      · rw [ih d hd]
      · rw [hA a d ha hd, zero_mul, zero_mul]
    rw [he]
    have h' := DetStructures.counting_matrix_assoc hp
      (fun c => DetStructures.delta_countingProbability (π c))
      (DetStructures.matrixPower_countingProbability hq k) a b
    simp only [← DetStructures.countingPushforward_eq_delta, hπ a ha] at h'
    have hsimp (d : α) : (∑' c, DetStructures.delta (π d) c *
        DetStructures.matrixPower q k c b) = DetStructures.matrixPower q k (π d) b := by
      simp [DetStructures.delta]
    simp only [hsimp] at h'
    exact h'.symm

theorem poissonEvolution_lumping_on {α β : Type*} {p : α → α → ℝ} {q : β → β → ℝ}
    (hp : ∀ a, DetStructures.CountingProbability (p a))
    (hq : ∀ b, DetStructures.CountingProbability (q b))
    (A : α → Prop) (hA : ∀ a b, A a → ¬ A b → p a b = 0)
    (π : α → β) (hπ : ∀ a, A a → ∀ b,
      DetStructures.countingPushforward π (p a) b = q (π a) b)
    (c t : ℝ) (hct : 0 ≤ c * t) (a : α) (ha : A a) (b : β) :
    DetStructures.countingPushforward π (DetStructures.poissonEvolution c p t a) b =
      DetStructures.poissonEvolution c q t (π a) b := by
  rw [DetStructures.countingPushforward_eq_delta]
  simp_rw [DetStructures.poissonEvolution_eq_tsum_weights]
  have h := DetStructures.counting_matrix_assoc
    (p := fun _ : Unit => fun k : ℕ => Real.exp (-(c * t)) *
      ((c * t) ^ k / (k.factorial : ℝ)))
    (q := fun k => DetStructures.matrixPower p k a)
    (r := fun z => DetStructures.delta (π z))
    (fun _ => DetStructures.poissonWeights_countingProbability (c * t) hct)
    (fun k => DetStructures.matrixPower_countingProbability hp k a)
    (fun z => DetStructures.delta_countingProbability (π z)) () b
  rw [h]
  simp_rw [← DetStructures.countingPushforward_eq_delta,
    matrixPower_lumping_on hp hq A hA π hπ _ a ha]

/-- Exact depth projection of the actual Poisson transition kernels from an
admissible initial array. No property-contract projectivity is assumed. -/
theorem kernel_projection (E : Environment) {m n : ℕ} (h : m ≤ n)
    (t : ℝ) (ht : 0 ≤ t) (a : KM.State n) (ha : KM.Admissible a) (b : KM.State m) :
    DetStructures.countingPushforward (restrictState h)
      (BoundedAlternating.kernel E n t a) b =
      BoundedAlternating.kernel E m t (restrictState h a) b := by
  have hC := clock_mono E h
  have hCpos := clock_pos E n
  have hq := UniformizationClock.lazify_countingProbability
    (holding_countingProbability E (d := m)) (div_nonneg (clock_pos E m).le hCpos.le)
    ((div_le_one hCpos).mpr hC)
  have hp := poissonEvolution_lumping_on (holding_countingProbability E) hq
    KM.Admissible (fun x y hx hy => holding_zero_of_not_admissible E x y hx hy)
    (restrictState h) (fun x hx y => holding_projection E h x hx y)
    (clock E n) t (mul_nonneg hCpos.le ht) a ha b
  rw [UniformizationClock.clock_thinning (holding_countingProbability E)
    (clock E m) (clock E n) (clock_pos E m) hC t ht] at hp
  exact hp

theorem kernel_packed_projection (E : Environment) {m n : ℕ} (h : m ≤ n)
    (t : ℝ) (ht : 0 ≤ t) (b : KM.State m) :
    DetStructures.countingPushforward (restrictState h)
      (BoundedAlternating.kernel E n t (KM.packed n)) b =
      BoundedAlternating.kernel E m t (KM.packed m) b := by
  simpa only [restrict_packed] using kernel_projection E h t ht
    (KM.packed n) (packed_admissible n) b

                                                                                
theorem pushBlockMass_projection (E : Environment) {m n : ℕ} (h : m ≤ n)
    (t : ℝ) (ht : 0 ≤ t) (a : KM.State n) (ha : KM.Admissible a) (b : KM.State m) :
    (∑' z : KM.State n, if restrictState h z = b then KM.pushBlockMass E.rates t a z else 0) =
      KM.pushBlockMass E.rates t (restrictState h a) b := by
  simp_rw [← AlternatingBoxComparison.kernel_eq_pushBlockMass E t ht]
  have hp := DetStructures.poissonEvolution_countingProbability
    (holding_countingProbability E) (clock E n) t (mul_nonneg (clock_pos E n).le ht) a
  have hs : Summable (fun z : KM.State n =>
      if restrictState h z = b then BoundedAlternating.kernel E n t a z else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> first | exact hp.1 z | exact le_rfl)
      (fun z => by split_ifs <;> first | exact le_rfl | exact hp.1 z) hp.2.1
  have hn : ∀ z : KM.State n, 0 ≤
      (if restrictState h z = b then BoundedAlternating.kernel E n t a z else 0) := by
    intro z
    split_ifs <;> first | exact hp.1 z | exact le_rfl
  have he : (∑' z : KM.State n,
      if restrictState h z = b then ENNReal.ofReal (BoundedAlternating.kernel E n t a z) else 0) =
      ENNReal.ofReal (DetStructures.countingPushforward (restrictState h)
        (BoundedAlternating.kernel E n t a) b) := by
    unfold DetStructures.countingPushforward
    calc
      _ = ∑' z : KM.State n, ENNReal.ofReal
          (if restrictState h z = b then BoundedAlternating.kernel E n t a z else 0) := by
        apply tsum_congr
        intro z
        split_ifs <;> simp
      _ = _ := by
        convert (ENNReal.ofReal_tsum_of_nonneg hn hs).symm using 1
        congr 1
        apply tsum_congr
        intro z
        split_ifs <;> rfl
  rw [he, kernel_projection E h t ht a ha]

#print axioms clockMove_restrict
#print axioms restrict_admissible
#print axioms holding_projection
#print axioms matrixPower_lumping_on
#print axioms poissonEvolution_lumping_on
#print axioms kernel_projection
#print axioms kernel_packed_projection
#print axioms pushBlockMass_projection

end KM.AlternatingProjectivity
