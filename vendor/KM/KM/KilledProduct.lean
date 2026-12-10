module

public import KM.BoundedNoncolliding
public import KM.RationalSafety
public import KM.FiniteBoxComparison
public import DetStructures.Path.ProductSemigroup
public import Mathlib.MeasureTheory.Constructions.Projective

/-! Product-generator algebra for the actual bounded birth--death rows.
The finite product identities below apply to arbitrary generators, so killing
at an upper box edge and absorption at the cemetery are retained. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator
namespace KM.KilledProduct


/-- Finite coordinate delta products, including the cemetery state. -/
theorem prod_delta {ι α : Type*} [Fintype ι] (x y : ι → α) :
    (∏ i, DetStructures.delta (x i) (y i)) = DetStructures.delta x y := by
  by_cases h : x = y
  · subst y
    simp [DetStructures.delta]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa only [funext_iff, not_forall] using h
    rw [show DetStructures.delta x y = 0 by simp [DetStructures.delta, h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [DetStructures.delta, hi])

theorem prod_delta_update {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → α) (i : ι) (v : α) :
    (∏ k ∈ Finset.univ.erase i, DetStructures.delta (x k) (y k)) *
        DetStructures.delta v (y i) = DetStructures.delta (Function.update x i v) y := by
  rw [← prod_delta, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · simp

/-- The sum of coordinate generators is the actual asynchronous row generator,
including cemetery absorption and both birth and death transitions. -/
theorem coordinate_generator_eq (E : BoundedPaths.Environment) (dual : Bool) {N : ℕ}
    (a b : BoundedNoncolliding.Row N) :
    (∑ i : Fin (N + 1),
      (∏ k ∈ Finset.univ.erase i, DetStructures.delta (a k) (b k)) *
        BoundedPaths.generator E dual (a i) (b i)) =
      BoundedNoncolliding.generator E dual a b := by
  unfold BoundedNoncolliding.generator
  apply Finset.sum_congr rfl
  intro i _
  cases hi : a i with
  | none => simp [BoundedPaths.generator]
  | some n =>
    simp only [BoundedPaths.generator]
    let p := ∏ k ∈ Finset.univ.erase i, DetStructures.delta (a k) (b k)
    have hup := prod_delta_update a b i (some (n + 1))
    have hdown := prod_delta_update a b i (BoundedPaths.down n)
    have hstay := prod_delta_update a b i (a i)
    rw [Function.update_eq_self, hi] at hstay
    change p * (BoundedPaths.birthRate E dual n *
        (DetStructures.delta (some (n + 1)) (b i) - DetStructures.delta (some n) (b i)) +
      BoundedPaths.deathRate E dual n *
        (DetStructures.delta (BoundedPaths.down n) (b i) - DetStructures.delta (some n) (b i))) = _
    dsimp only [BoundedNoncolliding.up, BoundedNoncolliding.downRow, BoundedNoncolliding.replace]
    rw [hi]
    linear_combination BoundedPaths.birthRate E dual n * (hup - hstay) +
      BoundedPaths.deathRate E dual n * (hdown - hstay)

/-- Embedding a finite coordinate alphabet into the actual row state space. -/
def rowEmbed {N B : ℕ} (e : Fin B → BoundedPaths.State)
    (x : Fin (N + 1) → Fin B) : BoundedNoncolliding.Row N := fun i => e (x i)

theorem rowEmbed_injective {N B : ℕ} {e : Fin B → BoundedPaths.State}
    (he : Function.Injective e) : Function.Injective (@rowEmbed N B e) := by
  intro x y h
  funext i
  exact he (congrFun h i)

def finiteOneGenerator (E : BoundedPaths.Environment) (dual : Bool) {B : ℕ}
    (e : Fin B → BoundedPaths.State) : Matrix (Fin B) (Fin B) ℝ :=
  fun i j => BoundedPaths.generator E dual (e i) (e j)

def finiteRowHolding (E : BoundedPaths.Environment) (dual : Bool) (N : ℕ) {B : ℕ}
    (e : Fin B → BoundedPaths.State) :
    Matrix (Fin (N + 1) → Fin B) (Fin (N + 1) → Fin B) ℝ :=
  fun x y => BoundedNoncolliding.holding E dual (rowEmbed e x) (rowEmbed e y)

/-- Product-generator identity on any finite alphabet injected into the actual
one-particle states. The alphabet can contain the absorbing cemetery. -/
theorem finite_product_generator (E : BoundedPaths.Environment) (dual : Bool)
    (N B : ℕ) (e : Fin B → BoundedPaths.State) (he : Function.Injective e) :
    DetStructures.Path.ProductSemigroup.generator (N + 1) (finiteOneGenerator E dual e) =
      BoundedNoncolliding.jointClock E N • (finiteRowHolding E dual N e - 1) := by
  ext x y
  have hd (i : Fin (N + 1)) :
      (if x i = y i then (1 : ℝ) else 0) = DetStructures.delta (e (x i)) (e (y i)) := by
    simp only [DetStructures.delta, he.eq_iff]
  simp only [DetStructures.Path.ProductSemigroup.generator, hd, finiteOneGenerator]
  rw [coordinate_generator_eq, BoundedNoncolliding.generator_eq_holding]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, finiteRowHolding]
  congr 2
  change DetStructures.delta (rowEmbed e x) (rowEmbed e y) = if x = y then 1 else 0
  simp only [DetStructures.delta, (rowEmbed_injective (N := N) he).eq_iff]

/-- The finite killed product evolution factors into the finite killed
one-particle evolutions. This uses the exact arbitrary-generator upstream API,
not its separate pure-birth finite-truncation result. -/
theorem finite_product_exp (E : BoundedPaths.Environment) (dual : Bool)
    (N B : ℕ) (e : Fin B → BoundedPaths.State) (he : Function.Injective e)
    (t : ℝ) (x y : Fin (N + 1) → Fin B) :
    NormedSpace.exp (t • (BoundedNoncolliding.jointClock E N •
      (finiteRowHolding E dual N e - 1))) x y =
      ∏ i, NormedSpace.exp (t • finiteOneGenerator E dual e) (x i) (y i) := by
  rw [← finite_product_generator E dual N B e he,
    ← DetStructures.Path.ProductSemigroup.product_exp]
  rfl

def restrictedMatrix {α ι : Type*} (p : α → α → ℝ) (e : ι → α) : Matrix ι ι ℝ :=
  fun i j => p (e i) (e j)

/-- Any finite safe alphabet has the literal killed matrix-exponential law.
The restriction is of the actual path, not an unrestricted truncation. -/
theorem finite_safe_exp {α ι : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype ι] [DecidableEq ι]
    (c : ℝ) (hc : 0 < c) (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a))
    (e : ι → α) (he : Function.Injective e) (t : ℝ) (ht : 0 ≤ t) (i j : ι) :
    (DetStructures.Path.pathMeasure c p hp (e i)).real
      (DetStructures.Path.JointEvent (fun a => a ∈ Set.range e) t (e j)) =
      NormedSpace.exp (t • (c • (restrictedMatrix p e - 1))) i j := by
  let f := Equiv.ofInjective e he
  have h := DetStructures.Path.jointEvent_real_eq_poisson hc p hp
    (fun a => a ∈ Set.range e) t ht (f i) (f j)
  have hpower (n : ℕ) :
      DetStructures.matrixPower (fun a b : Set.range e => p a.val b.val) n (f i) (f j) =
        DetStructures.matrixPower (fun a b : ι => p (e a) (e b)) n i j :=
    FiniteBoxComparison.matrixPower_equiv _ f n i j
  have hpoisson : DetStructures.poissonEvolution c
      (fun a b : Set.range e => p a.val b.val) t (f i) (f j) =
      DetStructures.poissonEvolution c (fun a b : ι => p (e a) (e b)) t i j := by
    unfold DetStructures.poissonEvolution
    congr 1
    exact tsum_congr (fun n => congrArg (fun z => (c * t) ^ n / (n.factorial : ℝ) * z) (hpower n))
  exact h.trans (hpoisson.trans (FiniteBoxComparison.poissonEvolution_finite c (restrictedMatrix p e) t i j))

theorem finite_one_generator_eq (E : BoundedPaths.Environment) (dual : Bool)
    (B : ℕ) (e : Fin B → BoundedPaths.State) (he : Function.Injective e) :
    E.clock • (restrictedMatrix (BoundedPaths.holding E dual) e - 1) = finiteOneGenerator E dual e := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    finiteOneGenerator, restrictedMatrix]
  rw [BoundedPaths.generator_eq_holding]
  congr 2
  simp only [DetStructures.delta, he.eq_iff]

/-- Actual finite-safe-box independence: the row endpoint/survival probability
is the product of the one-particle endpoint/survival probabilities. Any finite
alphabet is permitted, including alphabets containing the cemetery. Every
survival event tests all real times in the closed interval. -/
theorem finite_product_survival (E : BoundedPaths.Environment) (dual : Bool)
    (N B : ℕ) (e : Fin B → BoundedPaths.State) (he : Function.Injective e)
    (t : ℝ) (ht : 0 ≤ t) (x y : Fin (N + 1) → Fin B) :
    (BoundedNoncolliding.pathLaw E dual (rowEmbed e x)).real
      (DetStructures.Path.JointEvent (fun a => a ∈ Set.range (@rowEmbed N B e))
        t (rowEmbed e y)) =
      ∏ i, (BoundedPaths.pathLaw E dual (e (x i))).real
        (DetStructures.Path.JointEvent (fun a => a ∈ Set.range e) t (e (y i))) := by
  have hrow := finite_safe_exp (BoundedNoncolliding.jointClock E N)
    (BoundedNoncolliding.jointClock_pos E N) (BoundedNoncolliding.holding E dual)
    (BoundedNoncolliding.holding_countingProbability E dual) (@rowEmbed N B e)
    (rowEmbed_injective he) t ht x y
  change (BoundedNoncolliding.pathLaw E dual (rowEmbed e x)).real _ =
    NormedSpace.exp (t • (BoundedNoncolliding.jointClock E N •
      (finiteRowHolding E dual N e - 1))) x y at hrow
  rw [finite_product_exp E dual N B e he] at hrow
  rw [hrow]
  apply Finset.prod_congr rfl
  intro i _
  have hi := finite_safe_exp E.clock E.clock_pos (BoundedPaths.holding E dual)
    (BoundedPaths.holding_countingProbability E dual) e he t ht (x i) (y i)
  rw [finite_one_generator_eq E dual B e he] at hi
  exact hi.symm

/-- Pointwise range membership characterizes the finite product alphabet. -/
theorem range_rowEmbed {N B : ℕ} (e : Fin B → BoundedPaths.State)
    (a : BoundedNoncolliding.Row N) :
    a ∈ Set.range (@rowEmbed N B e) ↔ ∀ i, a i ∈ Set.range e := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

/-- Actual finite-safe-set product law with arbitrary safe endpoints. -/
theorem finite_set_product_survival (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (s : Finset BoundedPaths.State)
    (a b : BoundedNoncolliding.Row N) (ha : ∀ i, a i ∈ s) (hb : ∀ i, b i ∈ s)
    (t : ℝ) (ht : 0 ≤ t) :
    (BoundedNoncolliding.pathLaw E dual a).real
      (DetStructures.Path.JointEvent (fun x => ∀ i, x i ∈ s) t b) =
      ∏ i, (BoundedPaths.pathLaw E dual (a i)).real
        (DetStructures.Path.JointEvent (fun x => x ∈ s) t (b i)) := by
  let f := Fintype.equivFin (↑s : Type)
  let e : Fin (Fintype.card (↑s : Type)) → BoundedPaths.State := fun k => (f.symm k).val
  have he : Function.Injective e := Subtype.val_injective.comp f.symm.injective
  have hrange (x : BoundedPaths.State) : x ∈ Set.range e ↔ x ∈ s := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (f.symm k).property
    · intro hx
      exact ⟨f ⟨x, hx⟩, by simp [e]⟩
  let x := fun i => f ⟨a i, ha i⟩
  let y := fun i => f ⟨b i, hb i⟩
  have hx : rowEmbed e x = a := by funext i; simp [rowEmbed, x, e]
  have hy : rowEmbed e y = b := by funext i; simp [rowEmbed, y, e]
  have h := finite_product_survival E dual N _ e he t ht x y
  have hsafe : (fun x => x ∈ Set.range (@rowEmbed N _ e)) = (fun x => ∀ i, x i ∈ s) := by
    funext x
    apply propext
    simp only [range_rowEmbed, hrange]
  have hsafe' : (fun x => x ∈ Set.range e) = (fun x => x ∈ s) := funext (fun x => propext (hrange x))
  rw [hsafe, hsafe', hx, hy] at h
  simpa only [← congrFun hx, ← congrFun hy, rowEmbed] using h

/-- Finite products commute with monotone exhaustion of nonnegative masses. -/
theorem iSup_prod_monotone {ι : Type*} [Fintype ι] (f : ℕ → ι → ℝ≥0∞)
    (hf : ∀ i, Monotone (fun n => f n i)) :
    (⨆ n, ∏ i, f n i) = ∏ i, ⨆ n, f n i := by
  classical
  have hfinite (s : Finset ι) : (⨆ n, ∏ i ∈ s, f n i) = ∏ i ∈ s, ⨆ n, f n i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      rw [← ih, ENNReal.iSup_mul]
      simp_rw [ENNReal.mul_iSup]
      apply le_antisymm
      · exact iSup_le (fun n => le_iSup_of_le n (le_iSup_of_le n le_rfl))
      · apply iSup_le
        intro n
        apply iSup_le
        intro m
        apply le_iSup_of_le (max n m)
        exact mul_le_mul (hf a (le_max_left n m))
          (Finset.prod_le_prod (fun i _ => hf i (le_max_right n m))) (by positivity) (by positivity)
  exact hfinite Finset.univ

/-- Every fixed compact time interval of the concrete clock path lies in some
finite sublevel of any natural-number state bound. -/
theorem timeState_bounded {α : Type*} (bound : α → ℕ)
    (ω : DetStructures.Path.Sample α) (t : ℝ) :
    ∃ B : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ t → bound (DetStructures.Path.timeState s ω) ≤ B := by
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · let B := (Finset.range (DetStructures.Path.Clock.count t ω.1 + 1)).sup
      (fun k => bound (ω.2 k))
    refine ⟨B, ?_⟩
    intro s hs hst
    have hc := DetStructures.Path.Clock.count_mono hG hs hst
    have hmem : DetStructures.Path.Clock.count s ω.1 ∈
        Finset.range (DetStructures.Path.Clock.count t ω.1 + 1) := by simp; omega
    simpa only [DetStructures.Path.timeState, ite_eq_left hG] using
      (Finset.le_sup (f := fun k => bound (ω.2 k)) hmem)
  · exact ⟨bound (ω.2 0), fun _ _ _ => by
      simp only [DetStructures.Path.timeState, ite_eq_right hG, le_refl]⟩

/-- Sublevel safety events exhaust the actual endpoint event pointwise. -/
theorem jointEvent_sublevel_iUnion {α : Type*} (bound : α → ℕ) (t : ℝ) (y : α) :
    (⋃ B : ℕ, DetStructures.Path.JointEvent (fun a => bound a ≤ B) t y) =
      {ω | DetStructures.Path.timeState t ω = y} := by
  ext ω
  constructor
  · intro h
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp h
    exact hB.1
  · intro hy
    obtain ⟨B, hB⟩ := timeState_bounded bound ω t
    exact Set.mem_iUnion.mpr ⟨B, hy, hB⟩

/-- A convenient cemetery-containing increasing family of finite alphabets. -/
def alphabet (B : ℕ) : Finset BoundedPaths.State :=
  insert none ((Finset.range (B + 1)).image some)

@[simp] theorem mem_alphabet (B : ℕ) (a : BoundedPaths.State) :
    a ∈ alphabet B ↔ a.getD 0 ≤ B := by
  cases a <;> simp [alphabet]

/-- Generic safety exhaustion when every state has a natural-number bound. -/
theorem jointEvent_exhaustion_of_bound {α : Type*} (bound : α → ℕ)
    (safe : ℕ → α → Prop) (hmono : ∀ B C, B ≤ C → ∀ a, safe B a → safe C a)
    (hbound : ∀ a, safe (bound a) a) (t : ℝ) (y : α) :
    (⋃ B : ℕ, DetStructures.Path.JointEvent (safe B) t y) =
      {ω | DetStructures.Path.timeState t ω = y} := by
  ext ω
  constructor
  · intro h
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp h
    exact hB.1
  · intro hy
    obtain ⟨B, hB⟩ := timeState_bounded bound ω t
    exact Set.mem_iUnion.mpr ⟨B, hy, fun s hs hst =>
      hmono _ _ (hB s hs hst) _ (hbound _)⟩

/-- Single-time probability for any of the actual uniformized path measures. -/
theorem pathMeasure_endpoint {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (c : ℝ) (hc : 0 < c) (p : α → α → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a)) (t : ℝ) (ht : 0 ≤ t) (x y : α) :
    DetStructures.Path.pathMeasure c p hp x {ω | DetStructures.Path.timeState t ω = y} =
      ENNReal.ofReal (DetStructures.poissonEvolution c p t x y) := by
  let times : Fin 1 → ℝ≥0 := fun _ => ⟨t, ht⟩
  have hcoe (j : Fin 1) : (times j : ℝ) = t := rfl
  have h := DetStructures.Path.pathMeasure_fdd hc p hp x (n := 0) times
    (fun _ _ _ => le_rfl) (fun _ => y)
  simp only [hcoe, DetStructures.Path.fdd_delta, Fin.prod_univ_zero, mul_one] at h
  simpa [funext_iff] using h

/-- ENNReal form of actual finite-safe-set product independence. -/
theorem finite_set_product_survival_ennreal (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (s : Finset BoundedPaths.State)
    (a b : BoundedNoncolliding.Row N) (ha : ∀ i, a i ∈ s) (hb : ∀ i, b i ∈ s)
    (t : ℝ) (ht : 0 ≤ t) :
    BoundedNoncolliding.pathLaw E dual a
      (DetStructures.Path.JointEvent (fun x => ∀ i, x i ∈ s) t b) =
      ∏ i, BoundedPaths.pathLaw E dual (a i)
        (DetStructures.Path.JointEvent (fun x => x ∈ s) t (b i)) := by
  have h := congrArg ENNReal.ofReal (finite_set_product_survival E dual N s a b ha hb t ht)
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => measureReal_nonneg)] at h
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

/-- Product transition law of the actual asynchronous row process. This is
proved by killing on finite alphabets and exhausting those safety events. -/
theorem kernel_product (E : BoundedPaths.Environment) (dual : Bool) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a b : BoundedNoncolliding.Row N) :
    ENNReal.ofReal (BoundedNoncolliding.kernel E dual t a b) =
      ∏ i, ENNReal.ofReal (BoundedPaths.kernel E dual t (a i) (b i)) := by
  let ends : Finset BoundedPaths.State := Finset.univ.image a ∪ Finset.univ.image b
  let sets (B : ℕ) : Finset BoundedPaths.State := alphabet B ∪ ends
  have hm (B C : ℕ) (hBC : B ≤ C) (x : BoundedPaths.State) : x ∈ sets B → x ∈ sets C := by
    simp only [sets, Finset.mem_union, mem_alphabet]
    exact fun h => h.imp (fun h => h.trans hBC) id
  have ha (B : ℕ) (i : Fin (N + 1)) : a i ∈ sets B :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hb (B : ℕ) (i : Fin (N + 1)) : b i ∈ sets B :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hcover (x : BoundedPaths.State) : x ∈ sets (x.getD 0) := by
    exact Finset.mem_union_left _ ((mem_alphabet _ _).mpr le_rfl)
  let rowBound (x : BoundedNoncolliding.Row N) := Finset.univ.sup (fun i => (x i).getD 0)
  have hrowCover (x : BoundedNoncolliding.Row N) : ∀ i, x i ∈ sets (rowBound x) := by
    intro i
    exact hm _ _ (Finset.le_sup (Finset.mem_univ i)) _ (hcover (x i))
  have hrowUnion := jointEvent_exhaustion_of_bound rowBound
    (fun B x => ∀ i, x i ∈ sets B) (fun B C h x hx i => hm B C h _ (hx i)) hrowCover t b
  have hsingleUnion (i : Fin (N + 1)) := jointEvent_exhaustion_of_bound
    (fun x : BoundedPaths.State => x.getD 0) (fun B x => x ∈ sets B) hm hcover t (b i)
  have hrowMono : Monotone (fun B => DetStructures.Path.JointEvent
      (fun x : BoundedNoncolliding.Row N => ∀ i, x i ∈ sets B) t b) := by
    intro B C h ω hω
    exact ⟨hω.1, fun s hs hst i => hm B C h _ (hω.2 s hs hst i)⟩
  have hsingleMono (i : Fin (N + 1)) : Monotone (fun B => DetStructures.Path.JointEvent
      (fun x : BoundedPaths.State => x ∈ sets B) t (b i)) := by
    intro B C h ω hω
    exact ⟨hω.1, fun s hs hst => hm B C h _ (hω.2 s hs hst)⟩
  have hEndpoint := pathMeasure_endpoint _ (BoundedNoncolliding.jointClock_pos E N) _
    (BoundedNoncolliding.holding_countingProbability E dual) t ht a b
  change BoundedNoncolliding.pathLaw E dual a {ω | DetStructures.Path.timeState t ω = b} =
    ENNReal.ofReal (BoundedNoncolliding.kernel E dual t a b) at hEndpoint
  rw [← hEndpoint, ← hrowUnion, hrowMono.measure_iUnion]
  simp_rw [finite_set_product_survival_ennreal E dual N _ a b (ha _) (hb _) t ht]
  rw [iSup_prod_monotone (fun B i => BoundedPaths.pathLaw E dual (a i)
    (DetStructures.Path.JointEvent (fun x => x ∈ sets B) t (b i)))
    (fun i B C h => measure_mono (hsingleMono i h))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← (hsingleMono i).measure_iUnion, hsingleUnion i]
  exact pathMeasure_endpoint _ E.clock_pos _ (BoundedPaths.holding_countingProbability E dual)
    t ht (a i) (b i)

/-- Real-valued form, with nonnegativity supplied by stochastic uniformization. -/
theorem kernel_product_real (E : BoundedPaths.Environment) (dual : Bool) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a b : BoundedNoncolliding.Row N) :
    BoundedNoncolliding.kernel E dual t a b = ∏ i, BoundedPaths.kernel E dual t (a i) (b i) := by
  have h := kernel_product E dual N t ht a b
  have hp := DetStructures.poissonEvolution_countingProbability
    (BoundedNoncolliding.holding_countingProbability E dual) (BoundedNoncolliding.jointClock E N)
    t (mul_nonneg (BoundedNoncolliding.jointClock_pos E N).le ht) a
  have hq i := (BoundedDuality.kernel_countingProbability E dual t ht (a i)).1 (b i)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hq i)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hp.1 b) (Finset.prod_nonneg (fun i _ => hq i))).mp h

/-- Full ordered FDD factorization, with a possibly positive first observation
time and repeated observation times permitted. -/
theorem fdd_product (E : BoundedPaths.Environment) (dual : Bool) (N : ℕ)
    (a : BoundedNoncolliding.Row N) {m : ℕ} (times : Fin (m + 1) → ℝ≥0)
    (hmono : Monotone times) (z : Fin (m + 1) → BoundedNoncolliding.Row N) :
    DetStructures.fdd (BoundedNoncolliding.kernel E dual) (DetStructures.delta a)
      (fun j => (times j : ℝ)) z =
      ∏ i, DetStructures.fdd (BoundedPaths.kernel E dual) (DetStructures.delta (a i))
        (fun j => (times j : ℝ)) (fun j => z j i) := by
  simp only [DetStructures.Path.fdd_delta]
  rw [kernel_product_real E dual N _ (times 0).coe_nonneg]
  have hj (j : Fin m) := kernel_product_real E dual N
    ((times j.succ : ℝ) - times j.castSucc)
    (sub_nonneg.mpr (hmono j.castSucc_le_succ)) (z j.castSucc) (z j.succ)
  simp_rw [hj]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]

/-- The sampled law is the map of the actual single-particle path measure. -/
def sampledLaw (E : BoundedPaths.Environment) (dual : Bool) (x : BoundedPaths.State)
    {m : ℕ} (times : Fin (m + 1) → ℝ≥0) : Measure (Fin (m + 1) → BoundedPaths.State) :=
  (BoundedPaths.pathLaw E dual x).map (fun ω j => BoundedPaths.process (times j) ω)

theorem measurable_single_sample {m : ℕ} (times : Fin (m + 1) → ℝ≥0) :
    Measurable (fun ω : BoundedPaths.Sample => fun j => BoundedPaths.process (times j) ω) :=
  Measurable.of_eval (fun j => BoundedPaths.process_measurable (times j))

instance sampledLaw_probability (E : BoundedPaths.Environment) (dual : Bool)
    (x : BoundedPaths.State) {m : ℕ} (times : Fin (m + 1) → ℝ≥0) :
    IsProbabilityMeasure (sampledLaw E dual x times) := by
  exact (Measure.isProbabilityMeasure_map_iff (measurable_single_sample times).aemeasurable).mpr inferInstance

theorem sampledLaw_singleton (E : BoundedPaths.Environment) (dual : Bool)
    (x : BoundedPaths.State) {m : ℕ} (times : Fin (m + 1) → ℝ≥0)
    (hmono : Monotone times) (z : Fin (m + 1) → BoundedPaths.State) :
    sampledLaw E dual x times {z} = ENNReal.ofReal
      (DetStructures.fdd (BoundedPaths.kernel E dual) (DetStructures.delta x)
        (fun j => (times j : ℝ)) z) := by
  rw [sampledLaw, Measure.map_apply (measurable_single_sample times) (measurableSet_singleton _)]
  exact BoundedPaths.pathLaw_fdd E dual x times hmono z

theorem measurable_row_sample (N : ℕ) {m : ℕ} (times : Fin (m + 1) → ℝ≥0) :
    Measurable (fun ω : BoundedNoncolliding.Sample N => fun i j =>
      BoundedNoncolliding.process (times j) ω i) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.of_eval (fun j => (measurable_pi_apply i).comp
    (BoundedNoncolliding.process_measurable N _))

/-- The sampled coordinates of the actual row process have exactly the product
of the sampled laws of the actual one-particle processes. -/
theorem ordered_coordinate_law (E : BoundedPaths.Environment) (dual : Bool) (N : ℕ)
    (a : BoundedNoncolliding.Row N) {m : ℕ} (times : Fin (m + 1) → ℝ≥0)
    (hmono : Monotone times) :
    (BoundedNoncolliding.pathLaw E dual a).map (fun ω i j =>
      BoundedNoncolliding.process (times j) ω i) =
      Measure.pi (fun i => sampledLaw E dual (a i) times) := by
  apply Measure.ext_of_singleton
  intro states
  rw [Measure.map_apply (measurable_row_sample N times) (measurableSet_singleton _),
    Measure.pi_singleton]
  have he : (fun ω : BoundedNoncolliding.Sample N => fun i j =>
      BoundedNoncolliding.process (times j) ω i) ⁻¹' {states} =
      {ω | (fun j => BoundedNoncolliding.process (times j) ω) = fun j i => states i j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    exact forall_comm
  rw [he, BoundedNoncolliding.pathLaw_fdd E dual a times hmono,
    fdd_product E dual N a times hmono (fun j i => states i j)]
  simp only [sampledLaw_singleton E dual _ times hmono]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    (DetStructures.MarkovFunctions.fdd_countingProbability (BoundedPaths.kernel E dual)
      (fun t ht x => BoundedDuality.kernel_countingProbability E dual t ht x)
      (DetStructures.delta_countingProbability (a i)) m (fun j => (times j : ℝ))
      (fun j => (times j).coe_nonneg) (fun _ _ h => hmono h)).1 _)

/-- Each sampled coordinate has the law of the constructed single-particle
path sampled at exactly the same observation times. -/
theorem coordinate_fdd_law (E : BoundedPaths.Environment) (dual : Bool) (N : ℕ)
    (a : BoundedNoncolliding.Row N) (i : Fin (N + 1)) {m : ℕ}
    (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times) :
    (BoundedNoncolliding.pathLaw E dual a).map (fun ω j =>
      BoundedNoncolliding.process (times j) ω i) = sampledLaw E dual (a i) times := by
  have h := congrArg (fun μ : Measure (Fin (N + 1) → Fin (m + 1) → BoundedPaths.State) =>
    μ.map (fun states => states i)) (ordered_coordinate_law E dual N a times hmono)
  rw [Measure.map_map (by fun_prop) (measurable_row_sample N times),
    (measurePreserving_eval (fun i => sampledLaw E dual (a i) times) i).map_eq] at h
  exact h

theorem ordered_coordinate_independence (E : BoundedPaths.Environment) (dual : Bool) (N : ℕ)
    (a : BoundedNoncolliding.Row N) {m : ℕ} (times : Fin (m + 1) → ℝ≥0)
    (hmono : Monotone times) :
    iIndepFun (fun i ω j => BoundedNoncolliding.process (times j) ω i)
      (BoundedNoncolliding.pathLaw E dual a) := by
  have hmeas (i : Fin (N + 1)) : Measurable (fun ω : BoundedNoncolliding.Sample N =>
      fun j => BoundedNoncolliding.process (times j) ω i) :=
    (measurable_pi_apply i).comp (measurable_row_sample N times)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).mpr
  rw [ordered_coordinate_law E dual N a times hmono]
  congr 1
  funext i
  exact (coordinate_fdd_law E dual N a i times hmono).symm

/-- Full independence of the actual coordinate functions on nonnegative real
time, proved from the constructed row FDDs. This includes every rational-time
cylinder and retains death and cemetery behavior in each marginal. -/
theorem independent_coordinate_processes (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (a : BoundedNoncolliding.Row N) :
    iIndepFun (fun i ω (t : ℝ≥0) => BoundedNoncolliding.process t ω i)
      (BoundedNoncolliding.pathLaw E dual a) := by
  apply iIndepFun.iIndepFun_process
    (X := fun (i : Fin (N + 1)) (t : ℝ≥0) (ω : BoundedNoncolliding.Sample N) =>
      BoundedNoncolliding.process t ω i)
    (fun i t => (measurable_pi_apply i).comp (BoundedNoncolliding.process_measurable N t))
  intro I J
  let U : Finset ℝ≥0 := (Finset.univ.biUnion J) ∪ {0}
  have hmem (i : I) (t : J i) : (t : ℝ≥0) ∈ U := by
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, t.property⟩)
  have hpos : U.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, by simp [U]⟩)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let e : Fin (m + 1) ≃o U := U.orderIsoOfFin hm
  let times : Fin (m + 1) → ℝ≥0 := fun k => (e k).val
  have hmono : Monotone times := fun _ _ h => e.monotone h
  have hfull := ordered_coordinate_independence E dual N a times hmono
  have hI := hfull.precomp (g := fun i : I => i.val) Subtype.val_injective
  have h := hI.comp
    (fun (i : I) (z : Fin (m + 1) → BoundedPaths.State) (t : J i) =>
      z (e.symm ⟨t.val, hmem i t⟩)) (fun i => by fun_prop)
  simpa only [Function.comp_def, times, OrderIso.apply_symm_apply] using h

/-- Observable law of a constructed single-particle path on nonnegative time. -/
def singleProcessLaw (E : BoundedPaths.Environment) (dual : Bool) (x : BoundedPaths.State) :
    Measure (ℝ≥0 → BoundedPaths.State) :=
  (BoundedPaths.pathLaw E dual x).map (fun ω t => BoundedPaths.process t ω)

instance singleProcessLaw_probability (E : BoundedPaths.Environment) (dual : Bool)
    (x : BoundedPaths.State) : IsProbabilityMeasure (singleProcessLaw E dual x) := by
  unfold singleProcessLaw
  infer_instance

theorem measurable_single_process :
    Measurable (fun ω : BoundedPaths.Sample => fun t : ℝ≥0 => BoundedPaths.process t ω) :=
  Measurable.of_eval (fun t => BoundedPaths.process_measurable t)

theorem measurable_coordinate_process (N : ℕ) (i : Fin (N + 1)) :
    Measurable (fun ω : BoundedNoncolliding.Sample N => fun t : ℝ≥0 =>
      BoundedNoncolliding.process t ω i) :=
  Measurable.of_eval (fun t => (measurable_pi_apply i).comp
    (BoundedNoncolliding.process_measurable N t))

/-- Equality of entire coordinate-path laws with the actual one-particle law.
Finite restrictions are compared through an ordered super-set of times. -/
theorem coordinate_process_law (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (a : BoundedNoncolliding.Row N) (i : Fin (N + 1)) :
    (BoundedNoncolliding.pathLaw E dual a).map (fun ω (t : ℝ≥0) =>
      BoundedNoncolliding.process t ω i) = singleProcessLaw E dual (a i) := by
  let μ := (BoundedNoncolliding.pathLaw E dual a).map (fun ω (t : ℝ≥0) =>
    BoundedNoncolliding.process t ω i)
  let ν := singleProcessLaw E dual (a i)
  have hμ : IsProjectiveLimit μ (fun I : Finset ℝ≥0 => ν.map I.restrict) := by
    intro I
    let U : Finset ℝ≥0 := I ∪ {0}
    have hpos : U.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, by simp [U]⟩)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    let e : Fin (m + 1) ≃o U := U.orderIsoOfFin hm
    let times : Fin (m + 1) → ℝ≥0 := fun k => (e k).val
    have hmono : Monotone times := fun _ _ h => e.monotone h
    have hI (t : I) : (t : ℝ≥0) ∈ U := Finset.mem_union_left _ t.property
    let restrictTimes : (Fin (m + 1) → BoundedPaths.State) → (I → BoundedPaths.State) :=
      fun z t => z (e.symm ⟨t.val, hI t⟩)
    have hr : Measurable restrictTimes := by fun_prop
    have h := congrArg (fun η : Measure (Fin (m + 1) → BoundedPaths.State) =>
      η.map restrictTimes) (coordinate_fdd_law E dual N a i times hmono)
    have hmeas : Measurable (fun ω : BoundedNoncolliding.Sample N => fun j =>
        BoundedNoncolliding.process (times j) ω i) :=
      (measurable_pi_apply i).comp (measurable_row_sample N times)
    rw [sampledLaw, Measure.map_map hr hmeas,
      Measure.map_map hr (measurable_single_sample times)] at h
    change μ.map I.restrict = ν.map I.restrict
    rw [show μ = (BoundedNoncolliding.pathLaw E dual a).map
        (fun ω (t : ℝ≥0) => BoundedNoncolliding.process t ω i) from rfl,
      show ν = (BoundedPaths.pathLaw E dual (a i)).map
        (fun ω (t : ℝ≥0) => BoundedPaths.process t ω) from rfl,
      Measure.map_map (Finset.measurable_restrict I) (measurable_coordinate_process N i),
      Measure.map_map (Finset.measurable_restrict I) measurable_single_process]
    simpa only [Function.comp_def, restrictTimes, times, OrderIso.apply_symm_apply,
      Finset.restrict_def] using h
  have hν : IsProjectiveLimit ν (fun I : Finset ℝ≥0 => ν.map I.restrict) := fun _ => rfl
  exact hμ.unique hν

/-- Joint law of all observable coordinate paths is the product of the actual
single-particle path laws. This determines all real- and rational-time cylinders. -/
theorem coordinate_process_product_law (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (a : BoundedNoncolliding.Row N) :
    (BoundedNoncolliding.pathLaw E dual a).map (fun ω i (t : ℝ≥0) =>
      BoundedNoncolliding.process t ω i) =
      Measure.pi (fun i => singleProcessLaw E dual (a i)) := by
  have h := (independent_coordinate_processes E dual N a).map_fun_eq_pi_map
    (fun i => (measurable_coordinate_process N i).aemeasurable)
  rw [show (fun i => (BoundedNoncolliding.pathLaw E dual a).map
      (fun ω (t : ℝ≥0) => BoundedNoncolliding.process t ω i)) =
      (fun i => singleProcessLaw E dual (a i)) by
        funext i; exact coordinate_process_law E dual N a i] at h
  exact h

/-- The row process has exactly the law obtained by taking independent actual
one-particle samples and evaluating their paths coordinatewise. -/
theorem row_path_law_eq_independent_product (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (a : BoundedNoncolliding.Row N) :
    (BoundedNoncolliding.pathLaw E dual a).map (fun ω i (t : ℝ≥0) =>
      BoundedNoncolliding.process t ω i) =
      (Measure.pi (fun i => BoundedPaths.pathLaw E dual (a i))).map
        (fun ω i (t : ℝ≥0) => BoundedPaths.process t (ω i)) := by
  rw [coordinate_process_product_law, Measure.pi_map_pi (fun i => measurable_single_process.aemeasurable)]
  rfl

def observedKilledEvent (N : ℕ) (t : ℝ) (y : BoundedNoncolliding.Row N) :
    Set (Fin (N + 1) → ℝ≥0 → BoundedPaths.State) :=
  {f | (fun i => f i t.toNNReal) = y ∧ BoundedNoncolliding.Safe y ∧
    ∀ q : ℚ, 0 ≤ q → (q : ℝ) < t →
      BoundedNoncolliding.Safe (fun i => f i (q : ℝ).toNNReal)}

theorem measurableSet_observedKilledEvent (N : ℕ) (t : ℝ) (y : BoundedNoncolliding.Row N) :
    MeasurableSet (observedKilledEvent N t y) := by
  have heval (s : ℝ≥0) : Measurable (fun f : Fin (N + 1) → ℝ≥0 → BoundedPaths.State =>
      fun i => f i s) := Measurable.of_eval (fun i => (measurable_pi_apply s).comp (measurable_pi_apply i))
  have hsafe : Measurable (fun x : BoundedNoncolliding.Row N => BoundedNoncolliding.Safe x) :=
    (Set.to_countable _).measurableSet.mem
  exact ((heval t.toNNReal).eq measurable_const |>.and (measurable_const.and
    (Measurable.forall (fun q : ℚ => measurable_const.imp
      (measurable_const.imp (hsafe.comp (heval (q : ℝ).toNNReal))))))).setOf

/-- The rational observable event agrees with literal all-real-time survival
for every right-continuous row path; the terminal endpoint is tested separately. -/
theorem observedKilledEvent_iff_joint (N : ℕ) (f : ℝ → BoundedNoncolliding.Row N)
    (hf : IsRightContinuous f) (t : ℝ) (ht : 0 ≤ t) (y : BoundedNoncolliding.Row N) :
    (fun i (u : ℝ≥0) => f u i) ∈ observedKilledEvent N t y ↔
      f t = y ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → BoundedNoncolliding.Safe (f s) := by
  have ht' : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  constructor
  · rintro ⟨hend, hsafe, hrat⟩
    have he : f t = y := by simpa only [ht'] using hend
    refine ⟨he, (RationalSafety.safety_iff_rat f hf BoundedNoncolliding.Safe t ht).mpr ?_⟩
    refine ⟨by simpa only [he] using hsafe, ?_⟩
    intro q hq hqt
    have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    simpa only [Real.coe_toNNReal _ hq'] using hrat q hq hqt
  · rintro ⟨hend, hsurv⟩
    have hs := (RationalSafety.safety_iff_rat f hf BoundedNoncolliding.Safe t ht).mp hsurv
    refine ⟨by simpa only [ht'] using hend, by simpa only [hend] using hs.1, ?_⟩
    intro q hq hqt
    have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    simpa only [Real.coe_toNNReal _ hq'] using hs.2 q hq hqt

/-- Literal all-real-time noncollision/absorption survival event for a finite
family of independent actual one-particle samples. -/
def independentKilledEvent (N : ℕ) (t : ℝ) (y : BoundedNoncolliding.Row N) :
    Set (Fin (N + 1) → BoundedPaths.Sample) :=
  {ω | (fun i => BoundedPaths.process t (ω i)) = y ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ t →
      BoundedNoncolliding.Safe (fun i => BoundedPaths.process s (ω i))}

theorem measurable_independent_process (N : ℕ) :
    Measurable (fun ω : Fin (N + 1) → BoundedPaths.Sample => fun i (t : ℝ≥0) =>
      BoundedPaths.process t (ω i)) :=
  Measurable.of_eval (fun i => Measurable.of_eval (fun t =>
    (BoundedPaths.process_measurable t).comp (measurable_pi_apply i)))

theorem independent_process_rightContinuous (N : ℕ) (ω : Fin (N + 1) → BoundedPaths.Sample) :
    IsRightContinuous (fun t : ℝ => fun i => BoundedPaths.process t (ω i)) := by
  intro t
  exact continuousWithinAt_pi.mpr (fun i => (BoundedPaths.process_cadlag (ω i)).isRightContinuous t)

theorem preimage_row_observedKilledEvent (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y : BoundedNoncolliding.Row N) :
    (fun ω : BoundedNoncolliding.Sample N => fun i (u : ℝ≥0) =>
      BoundedNoncolliding.process u ω i) ⁻¹' observedKilledEvent N t y =
      DetStructures.Path.JointEvent BoundedNoncolliding.Safe t y := by
  ext ω
  exact observedKilledEvent_iff_joint N (fun s => BoundedNoncolliding.process s ω)
    (BoundedNoncolliding.process_cadlag ω).isRightContinuous t ht y

theorem preimage_independent_observedKilledEvent (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y : BoundedNoncolliding.Row N) :
    (fun ω : Fin (N + 1) → BoundedPaths.Sample => fun i (u : ℝ≥0) =>
      BoundedPaths.process u (ω i)) ⁻¹' observedKilledEvent N t y = independentKilledEvent N t y := by
  ext ω
  exact observedKilledEvent_iff_joint N (fun s i => BoundedPaths.process s (ω i))
    (independent_process_rightContinuous N ω) t ht y

theorem measurableSet_independentKilledEvent (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y : BoundedNoncolliding.Row N) : MeasurableSet (independentKilledEvent N t y) := by
  rw [← preimage_independent_observedKilledEvent N t ht y]
  exact (measurableSet_observedKilledEvent N t y).preimage (measurable_independent_process N)

/-- The actual killed row event is precisely the same probability as killing
independent one-particle paths at their first collision or absorption.
Both sides test every real time in [0,t], including the terminal endpoint. -/
theorem pathLaw_killed_eq_independent_product (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (a b : BoundedNoncolliding.Row N) :
    BoundedNoncolliding.pathLaw E dual a
      (DetStructures.Path.JointEvent BoundedNoncolliding.Safe t b) =
      (Measure.pi (fun i => BoundedPaths.pathLaw E dual (a i))) (independentKilledEvent N t b) := by
  have h := congrArg (fun μ : Measure (Fin (N + 1) → ℝ≥0 → BoundedPaths.State) =>
    μ (observedKilledEvent N t b)) (row_path_law_eq_independent_product E dual N a)
  rw [Measure.map_apply (Measurable.of_eval (fun i => measurable_coordinate_process N i))
      (measurableSet_observedKilledEvent N t b),
    Measure.map_apply (measurable_independent_process N) (measurableSet_observedKilledEvent N t b),
    preimage_row_observedKilledEvent N t ht b,
    preimage_independent_observedKilledEvent N t ht b] at h
  exact h

/-- The constructed killed kernel is the literal survival/endpoint probability
of the independent actual one-particle paths. -/
theorem killedKernel_eq_independent_product (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : BoundedNoncolliding.Chamber N) :
    BoundedNoncolliding.killedKernel E dual N t x y =
      (Measure.pi (fun i => BoundedPaths.pathLaw E dual (x.val i))).real
        (independentKilledEvent N t y.val) := by
  have h := congrArg ENNReal.toReal (pathLaw_killed_eq_independent_product E dual N t ht x.val y.val)
  exact (BoundedNoncolliding.pathLaw_survival E dual N t ht x y).symm.trans h

end KM.KilledProduct
