module

public import KM.BoundedPaths
public import KM.BoundedDuality
public import KM.Statements
public import DetStructures.Uniformization.BoundsIndependence

/-! Finite killed-box comparison for the actual bounded birth--death paths.
Every safety event tests all real times; exits followed by re-entry are killed.
The generic finite-matrix uniformization identity is reused without the
upstream pure-birth finite-restriction theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators Matrix.Norms.Operator
namespace KM.FiniteBoxComparison

/-- Change of state labels for literal countable matrix powers. -/
theorem matrixPower_equiv {α β : Type*} (p : α → α → ℝ) (e : β ≃ α)
    (n : ℕ) (i j : β) :
    DetStructures.matrixPower p n (e i) (e j) =
      DetStructures.matrixPower (fun a b => p (e a) (e b)) n i j := by
  induction n generalizing i with
  | zero => simp only [DetStructures.matrixPower, DetStructures.delta, e.injective.eq_iff]
  | succ n ih =>
    simp only [DetStructures.matrixPower]
    rw [← e.tsum_eq]
    apply tsum_congr
    intro k
    rw [ih]

/-- On a finite state space the literal matrix powers are finite matrix powers. -/
theorem matrixPower_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    DetStructures.matrixPower q n i j = (q ^ n) i j := by
  induction n generalizing i with
  | zero => simp [DetStructures.matrixPower, DetStructures.delta, Matrix.one_apply]
  | succ n ih => simp [DetStructures.matrixPower, pow_succ', Matrix.mul_apply, ih, tsum_fintype]

/-- Arbitrary finite holding matrices, including substochastic restrictions. -/
theorem poissonEvolution_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (q : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    DetStructures.poissonEvolution c q t i j =
      NormedSpace.exp (t • (c • (q - 1))) i j := by
  have h := DetStructures.poissonEvolution_eq_finitePoissonFlow c q q (fun x => x)
    (fun n i j => matrixPower_finite q n i j) t i j
  rw [DetStructures.finitePoissonFlow_eq_exp_generator] at h
  exact h


open BoundedPaths

/-- Live sites 0,...,B; the cemetery is excluded. -/
def boxSafe (B : ℕ) (a : BoundedPaths.State) : Prop := ∃ n : Fin (B + 1), a = some n.val

def safeSite (B : ℕ) (n : Fin (B + 1)) : {a : BoundedPaths.State // boxSafe B a} :=
  ⟨some n.val, n, rfl⟩

theorem safeSite_bijective (B : ℕ) : Function.Bijective (safeSite B) := by
  constructor
  · intro i j h
    have hv := congrArg Subtype.val h
    simp only [safeSite, Option.some.injEq] at hv
    exact Fin.ext hv
  · intro a
    obtain ⟨n, hn⟩ := a.property
    exact ⟨n, Subtype.ext hn.symm⟩

/-- Equivalence of the literal safe-state subtype and the finite live box. -/
def safeEquiv (B : ℕ) : Fin (B + 1) ≃ {a : BoundedPaths.State // boxSafe B a} :=
  Equiv.ofBijective (safeSite B) (safeSite_bijective B)

def liveHolding (E : Environment) (dual : Bool) (B : ℕ) :
    Matrix (Fin (B + 1)) (Fin (B + 1)) ℝ :=
  fun i j => holding E dual (some i.val) (some j.val)

def liveGenerator (E : Environment) (dual : Bool) (B : ℕ) :
    Matrix (Fin (B + 1)) (Fin (B + 1)) ℝ :=
  fun i j => KM.generator E.rates dual i.val j.val

theorem live_generator_eq (E : Environment) (dual : Bool) (B : ℕ) :
    E.clock • (liveHolding E dual B - 1) = liveGenerator E dual B := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    liveHolding, liveGenerator]
  rw [← generator_live_eq_source, generator_eq_holding]
  congr 2
  simp [DetStructures.delta, Fin.ext_iff]

/-- The actual all-real-times safe-box endpoint event equals the finite
matrix exponential of the killed live-box generator. -/
theorem pathLaw_box_eq_live_exp (E : Environment) (dual : Bool) (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (i j : Fin (B + 1)) :
    (pathLaw E dual (some i.val)).real
      (DetStructures.Path.JointEvent (boxSafe B) t (some j.val)) =
      NormedSpace.exp (t • liveGenerator E dual B) i j := by
  rw [show some i.val = (safeSite B i).val from rfl,
    show some j.val = (safeSite B j).val from rfl,
    pathLaw_survival E dual (boxSafe B) t ht]
  have hp : DetStructures.poissonEvolution E.clock
      (fun a b : {a : BoundedPaths.State // boxSafe B a} => holding E dual a.val b.val)
        t (safeSite B i) (safeSite B j) =
      DetStructures.poissonEvolution E.clock (liveHolding E dual B) t i j := by
    unfold DetStructures.poissonEvolution
    congr 1
    apply tsum_congr
    intro n
    congr 1
    exact matrixPower_equiv _ (safeEquiv B) n i j
  rw [hp, poissonEvolution_finite, live_generator_eq]

/-- Restriction of matrix powers along an injection, when each retained row
has zero entries outside its image. This is an algebraic killing restriction. -/
theorem matrixPower_restrict {α β : Type*} [Fintype β] [DecidableEq β]
    (p : α → α → ℝ) (q : Matrix β β ℝ) (e : β → α)
    (he : Function.Injective e) (hq : ∀ i j, p (e i) (e j) = q i j)
    (hz : ∀ i k, k ∉ Set.range e → p (e i) k = 0)
    (n : ℕ) (i j : β) : DetStructures.matrixPower p n (e i) (e j) = (q ^ n) i j := by
  induction n generalizing i with
  | zero => simp only [DetStructures.matrixPower, DetStructures.delta, pow_zero,
      Matrix.one_apply, he.eq_iff]
  | succ n ih =>
    rw [DetStructures.matrixPower, pow_succ', Matrix.mul_apply]
    have hz' (k : α) (hk : k ∉ Set.range e) :
        p (e i) k * DetStructures.matrixPower p n k (e j) = 0 := by
      rw [hz i k hk, zero_mul]
    have hs := (he.hasSum_iff hz').mp (hasSum_fintype
      (fun k => p (e i) (e k) * DetStructures.matrixPower p n (e k) (e j)))
    change (∑' k, p (e i) k * DetStructures.matrixPower p n k (e j)) =
      ∑ k : β, q i k * (q ^ n) k j
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro k _
    rw [hq, ih]

                                                                  
def boxEmbed (B : ℕ) (i : Fin (B + 1)) : Fin (2 * B + 1) :=
  ⟨i.val + B, by omega⟩

theorem boxEmbed_injective (B : ℕ) : Function.Injective (boxEmbed B) := by
  intro i j h
  have hv := congrArg Fin.val h
  apply Fin.ext
  dsimp [boxEmbed] at hv
  omega

@[simp] theorem boxSite_boxEmbed (B : ℕ) (i : Fin (B + 1)) :
    boxSite B (boxEmbed B i) = i.val := by
  simp [boxSite, boxEmbed]

def boxHolding (E : Environment) (dual : Bool) (B : ℕ) :
    Matrix (Fin (2 * B + 1)) (Fin (2 * B + 1)) ℝ :=
  1 + E.clock⁻¹ • boxGenerator E.rates dual B

                                                                         
                                              
theorem boxHolding_zero_outside (E : Environment) (dual : Bool) (B : ℕ)
    (i : Fin (B + 1)) (k : Fin (2 * B + 1))
    (hk : k ∉ Set.range (boxEmbed B)) : boxHolding E dual B (boxEmbed B i) k = 0 := by
  have hneg : k.val < B := by
    by_contra h
    apply hk
    refine ⟨⟨k.val - B, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp [boxEmbed]
    omega
  have hneq : boxEmbed B i ≠ k := fun h => hk ⟨i, h⟩
  have hbad : ¬ InLattice E.rates.lattice (boxSite B k) := by
    rw [InLattice, E.halfLine]
    rintro (h | h)
    · cases h
    · dsimp [boxSite] at h
      omega
  simp [boxHolding, hneq, boxGenerator, KM.generator, hbad]

/-- The signed-box holding matrix restricts exactly to the live holding
matrix of the constructed birth--death skeleton. -/
theorem boxHolding_live (E : Environment) (dual : Bool) (B : ℕ)
    (i j : Fin (B + 1)) :
    boxHolding E dual B (boxEmbed B i) (boxEmbed B j) = liveHolding E dual B i j := by
  have hg := generator_eq_holding E dual (some i.val) (some j.val)
  rw [generator_live_eq_source] at hg
  have hd : DetStructures.delta (some i.val) (some j.val) =
      if boxEmbed B i = boxEmbed B j then (1 : ℝ) else 0 := by
    simp only [DetStructures.delta, Option.some.injEq, (boxEmbed_injective B).eq_iff,
      Fin.ext_iff]
  simp only [boxHolding, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, boxGenerator, boxSite_boxEmbed, liveHolding]
  rw [hg, hd]
  field_simp [E.clock_pos.ne']
  ring

/-- Powers of the signed holding matrix agree with the killed live-box powers. -/
theorem boxHolding_power_live (E : Environment) (dual : Bool) (B n : ℕ)
    (i j : Fin (B + 1)) :
    (boxHolding E dual B ^ n) (boxEmbed B i) (boxEmbed B j) =
      (liveHolding E dual B ^ n) i j := by
  rw [← matrixPower_finite]
  exact matrixPower_restrict _ _ _ (boxEmbed_injective B)
    (boxHolding_live E dual B) (boxHolding_zero_outside E dual B) n i j

                                                                               
theorem box_generator_eq (E : Environment) (dual : Bool) (B : ℕ) :
    E.clock • (boxHolding E dual B - 1) = boxGenerator E.rates dual B := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, boxHolding,
    smul_eq_mul]
  field_simp [E.clock_pos.ne']
  ring

/-- The isolated negative block has no effect on live matrix-exponential entries. -/
theorem box_exp_live (E : Environment) (dual : Bool) (B : ℕ) (t : ℝ)
    (i j : Fin (B + 1)) :
    NormedSpace.exp (t • boxGenerator E.rates dual B) (boxEmbed B i) (boxEmbed B j) =
      NormedSpace.exp (t • liveGenerator E dual B) i j := by
  have hs := poissonEvolution_finite E.clock (boxHolding E dual B) t
    (boxEmbed B i) (boxEmbed B j)
  rw [box_generator_eq] at hs
  have hl := poissonEvolution_finite E.clock (liveHolding E dual B) t i j
  rw [live_generator_eq] at hl
  rw [← hs, ← hl]
  unfold DetStructures.poissonEvolution
  congr 1
  apply tsum_congr
  intro n
  congr 1
  rw [matrixPower_finite, matrixPower_finite, boxHolding_power_live]

theorem boxSite_injective (B : ℕ) : Function.Injective (boxSite B) := by
  intro i j h
  apply Fin.ext
  dsimp [boxSite] at h
  omega

                                                                        
                                             
theorem finiteTransition_live (E : Environment) (dual : Bool) (B : ℕ) (t : ℝ)
    (i j : Fin (B + 1)) :
    finiteTransition E.rates dual B t i.val j.val =
      NormedSpace.exp (t • boxGenerator E.rates dual B) (boxEmbed B i) (boxEmbed B j) := by
  have hi (a : Fin (2 * B + 1)) : boxSite B a = (i.val : ℤ) ↔ a = boxEmbed B i := by
    rw [← boxSite_boxEmbed B i, (boxSite_injective B).eq_iff]
  have hj (a : Fin (2 * B + 1)) : boxSite B a = (j.val : ℤ) ↔ a = boxEmbed B j := by
    rw [← boxSite_boxEmbed B j, (boxSite_injective B).eq_iff]
  simp [finiteTransition, hi, hj, ite_and]

/-- Exact one-particle finite-box comparison with the actual bounded path.
Leaving and re-entering the box does not satisfy the all-real-times event. -/
theorem finiteTransition_eq_pathLaw_box (E : Environment) (dual : Bool) (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (i j : Fin (B + 1)) :
    finiteTransition E.rates dual B t i.val j.val =
      (pathLaw E dual (some i.val)).real
        (DetStructures.Path.JointEvent (boxSafe B) t (some j.val)) := by
  rw [finiteTransition_live, box_exp_live, pathLaw_box_eq_live_exp E dual B t ht]

/-- Finite restriction rows are substochastic, since they discard nonnegative
mass from the actual stochastic skeleton. -/
theorem liveHolding_substochastic (E : Environment) (dual : Bool) (B : ℕ) :
    (∀ i j, 0 ≤ liveHolding E dual B i j) ∧
      ∀ i, (∑ j, liveHolding E dual B i j) ≤ 1 := by
  refine ⟨fun i j => holding_nonneg E dual _ _, ?_⟩
  intro i
  have hp := holding_countingProbability E dual (some i.val)
  have he : Function.Injective (fun j : Fin (B + 1) => (some j.val : BoundedPaths.State)) := by
    intro j k h
    exact Fin.ext (Option.some.inj h)
  have h := Summable.tsum_le_tsum_of_inj (fun j : Fin (B + 1) => (some j.val : BoundedPaths.State)) he
    (fun a _ => hp.1 a) (fun _ => le_refl _) (hasSum_fintype _).summable hp.2.1
  simpa only [tsum_fintype, hp.2.2, liveHolding] using h

/-- No signed-box index represents a live site above B. -/
theorem finiteTransition_zero_outside (E : Environment) (dual : Bool) (B : ℕ) (t : ℝ)
    (n m : ℕ) (hout : B < n ∨ B < m) :
    finiteTransition E.rates dual B t n m = 0 := by
  unfold finiteTransition
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · obtain ⟨hi, hj⟩ := h
    dsimp [boxSite] at hi hj
    rcases hout with hn | hm <;> omega
  · rfl

/-- ENNReal form of finite-box comparison, including endpoints outside the box. -/
theorem ofReal_finiteTransition_eq_pathLaw_box (E : Environment) (dual : Bool) (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    ENNReal.ofReal (finiteTransition E.rates dual B t n m) =
      pathLaw E dual (some n)
        (DetStructures.Path.JointEvent (boxSafe B) t (some m)) := by
  by_cases hn : n ≤ B
  · by_cases hm : m ≤ B
    · have h := finiteTransition_eq_pathLaw_box E dual B t ht
        ⟨n, by omega⟩ ⟨m, by omega⟩
      rw [h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [finiteTransition_zero_outside E dual B t n m (Or.inr (by omega)), ENNReal.ofReal_zero]
      symm
      trans (pathLaw E dual (some n)) ∅
      · apply measure_congr
        filter_upwards [] with ω
        apply propext
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hω
        obtain ⟨k, hk⟩ := hω.2 t ht (le_refl t)
        have he : m = k.val := Option.some.inj (hω.1.symm.trans hk)
        omega
      · exact measure_empty
  · rw [finiteTransition_zero_outside E dual B t n m (Or.inl (by omega)), ENNReal.ofReal_zero]
    symm
    trans (pathLaw E dual (some n)) ∅
    · apply measure_congr
      filter_upwards [pathLaw_ae_start E dual (some n)] with ω hstart
      apply propext
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      obtain ⟨k, hk⟩ := hω.2 0 (le_refl 0) ht
      have he : n = k.val := Option.some.inj (hstart.symm.trans hk)
      omega
    · exact measure_empty

/-- At a fixed nonnegative time the clock path visits only finitely many
skeleton states, even before imposing any probability-one condition. -/
theorem process_locally_bounded (ω : BoundedPaths.Sample) (t : ℝ) (_ht : 0 ≤ t) :
    ∃ B : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ n : ℕ,
      process s ω = some n → n ≤ B := by
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · let f : ℕ → ℕ := fun k => (ω.2 k).getD 0
    let B := (Finset.range (DetStructures.Path.Clock.count t ω.1 + 1)).sup f
    refine ⟨B, ?_⟩
    intro s hs hst n hn
    have hc := DetStructures.Path.Clock.count_mono hG hs hst
    have hmem : DetStructures.Path.Clock.count s ω.1 ∈
        Finset.range (DetStructures.Path.Clock.count t ω.1 + 1) := by simp; omega
    have hbound := Finset.le_sup (f := f) hmem
    have he : f (DetStructures.Path.Clock.count s ω.1) = n := by
      simp only [process, DetStructures.Path.timeState, ite_eq_left hG] at hn
      dsimp [f]
      rw [hn]
      rfl
    rw [he] at hbound
    exact hbound
  · refine ⟨(ω.2 0).getD 0, ?_⟩
    intro s _ _ n hn
    simp only [process, DetStructures.Path.timeState, ite_eq_right hG] at hn
    simp [hn]

/-- Safe-box endpoint events increase with the box. -/
theorem jointEvent_box_monotone (t : ℝ) (m : ℕ) :
    Monotone (fun B => DetStructures.Path.JointEvent (boxSafe B) t (some m)) := by
  intro B C hBC ω hω
  refine ⟨hω.1, ?_⟩
  intro s hs hst
  obtain ⟨k, hk⟩ := hω.2 s hs hst
  exact ⟨⟨k.val, by omega⟩, hk⟩

/-- With cemetery absorption, a live endpoint belongs to some finite safe-box
endpoint event. Thus finite safety exhaustion does not permit re-entry. -/
theorem jointEvent_box_exhaustion (E : Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    (⋃ B : ℕ, DetStructures.Path.JointEvent (boxSafe B) t (some m)) =ᵐ[
      pathLaw E dual (some n)] {ω | process t ω = some m} := by
  filter_upwards [pathLaw_ae_absorbing E dual (some n)] with ω habs
  apply propext
  constructor
  · intro hω
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hω
    exact hB.1
  · intro hend
    obtain ⟨B, hB⟩ := process_locally_bounded ω t ht
    apply Set.mem_iUnion.mpr
    refine ⟨B, hend, ?_⟩
    intro s hs hst
    cases he : process s ω with
    | none =>
      have hbad := habs s t hs hst he
      rw [hend] at hbad
      contradiction
    | some k => exact ⟨⟨k, by have hk := hB s hs hst k he; omega⟩, he⟩

/-- The one-time law of the constructed process is its concrete Poisson kernel. -/
theorem pathLaw_endpoint (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x y : BoundedPaths.State) : pathLaw E dual x {ω | process t ω = y} =
      ENNReal.ofReal (BoundedPaths.kernel E dual t x y) := by
  have h := pathLaw_fdd E dual x (n := 0) (fun _ => ⟨t, ht⟩)
    (fun _ _ _ => le_refl _) (fun _ => y)
  have he : {ω : BoundedPaths.Sample | (fun _ : Fin 1 => process t ω) = (fun _ => y)} =
      {ω | process t ω = y} := by
    ext ω
    constructor
    · intro he
      exact congrFun he 0
    · intro he
      exact funext (fun _ => he)
  change (pathLaw E dual x) {ω | (fun _ : Fin 1 => process t ω) = (fun _ => y)} =
    ENNReal.ofReal (DetStructures.fdd (BoundedPaths.kernel E dual) (DetStructures.delta x)
      (fun _ : Fin 1 => t) (fun _ => y)) at h
  rw [he] at h
  simpa only [DetStructures.Path.fdd_delta, Fin.prod_univ_zero, mul_one] using h

                                                                          
                                                                      
theorem kernel_matches_minimal (E : Environment) : KernelMatchesMinimalTarget E := by
  intro dual t ht n m
  change ENNReal.ofReal (BoundedPaths.kernel E dual t (some n) (some m)) =
    ⨆ B : ℕ, ENNReal.ofReal (finiteTransition E.rates dual B t n m)
  simp_rw [ofReal_finiteTransition_eq_pathLaw_box E dual _ t ht n m]
  rw [← (jointEvent_box_monotone t m).measure_iUnion,
    measure_congr (jointEvent_box_exhaustion E dual t ht n m), pathLaw_endpoint E dual t ht]

/-- Natural-number coordinates parametrize every source half-line site. -/
theorem liveSite_bijective (E : Environment) : Function.Bijective (liveSite E) := by
  constructor
  · intro n m h
    have he := congrArg Subtype.val h
    simpa only [liveSite, Int.natCast_inj] using he
  · intro x
    have hx : 0 ≤ x.val := by
      rcases x.property with h | h
      · rw [E.halfLine] at h
        cases h
      · exact h
    refine ⟨x.val.toNat, ?_⟩
    apply Subtype.ext
    exact Int.toNat_of_nonneg hx

def liveEquiv (E : Environment) : ℕ ≃ Site E.rates.lattice :=
  Equiv.ofBijective (liveSite E) (liveSite_bijective E)

/-- Finiteness of the source minimal kernel in the bounded half-line case. -/
theorem transition_finite (E : Environment) : TransitionFinite E.rates := by
  intro dual t ht x y
  obtain ⟨n, rfl⟩ := (liveSite_bijective E).2 x
  obtain ⟨m, rfl⟩ := (liveSite_bijective E).2 y
  rw [← kernel_matches_minimal E dual t ht n m]
  exact ENNReal.ofReal_ne_top

/-- The source real transition is exactly the constructed Poisson kernel. -/
theorem transition_eq_kernel (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (n m : ℕ) : transition E.rates dual t (liveSite E n) (liveSite E m) =
      BoundedPaths.kernel E dual t (some n) (some m) := by
  unfold transition
  rw [← kernel_matches_minimal E dual t ht n m,
    ENNReal.toReal_ofReal ((BoundedDuality.kernel_countingProbability E dual t ht _).1 _)]

/-- A live-state endpoint event is the disjoint countable union of its singleton
endpoint events. This is an ENNReal identity, requiring no real tsum convention. -/
theorem pathLaw_live_event (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x : BoundedPaths.State) (P : ℕ → Prop) :
    pathLaw E dual x {ω | ∃ k : ℕ, process t ω = some k ∧ P k} =
      ∑' k : ℕ, if P k then ENNReal.ofReal (BoundedPaths.kernel E dual t x (some k)) else 0 := by
  let A : ℕ → Set BoundedPaths.Sample := fun k =>
    if P k then {ω | process t ω = some k} else ∅
  have he : {ω : BoundedPaths.Sample | ∃ k : ℕ, process t ω = some k ∧ P k} = ⋃ k, A k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, hP⟩
      exact ⟨k, by simpa [A, hP] using hk⟩
    · rintro ⟨k, hk⟩
      by_cases hP : P k
      · exact ⟨k, by simpa [A, hP] using hk, hP⟩
      · simp [A, hP] at hk
  have hdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    by_cases hPi : P i
    · by_cases hPj : P j
      · have hi' : process t ω = some i := by simpa [A, hPi] using hi
        have hj' : process t ω = some j := by simpa [A, hPj] using hj
        exact hij (Option.some.inj (hi'.symm.trans hj'))
      · simp [A, hPj] at hj
    · simp [A, hPi] at hi
  have hmeas (k : ℕ) : MeasurableSet (A k) := by
    by_cases hP : P k
    · simp only [A, ite_eq_left hP]
      exact (process_measurable t) (measurableSet_singleton _)
    · simp [A, hP]
  rw [he, measure_iUnion hdisj hmeas]
  apply tsum_congr
  intro k
  by_cases hP : P k
  · simp only [A, ite_eq_left hP]
    exact pathLaw_endpoint E dual t ht x (some k)
  · simp [A, hP]

                                                                        
                                                                      
theorem siegmund_duality (E : Environment) : SiegmundDuality E.rates := by
  intro t ht x y
  obtain ⟨n, rfl⟩ := (liveSite_bijective E).2 x
  obtain ⟨m, rfl⟩ := (liveSite_bijective E).2 y
  rw [← (liveEquiv E).tsum_eq, ← (liveEquiv E).tsum_eq]
  have hl (k : ℕ) : liveSite E k ≤ liveSite E m ↔ k ≤ m := by
    change (k : ℤ) ≤ (m : ℤ) ↔ k ≤ m
    omega
  have hu (k : ℕ) : liveSite E n ≤ liveSite E k ↔ n ≤ k := by
    change (n : ℤ) ≤ (k : ℤ) ↔ n ≤ k
    omega
  change (∑' k : ℕ, if liveSite E k ≤ liveSite E m then
      transitionMass E.rates false t (liveSite E n) (liveSite E k) else 0) =
    ∑' k : ℕ, if liveSite E n ≤ liveSite E k then
      transitionMass E.rates true t (liveSite E m) (liveSite E k) else 0
  simp_rw [hl, hu, ← kernel_matches_minimal E false t ht n,
    ← kernel_matches_minimal E true t ht m]
  have h := (pathLaw_live_event E false t ht (some n) (fun k => k ≤ m)).symm.trans
    ((BoundedDuality.pathLaw_lower_eq_dual_upper E t ht n m).trans
      (pathLaw_live_event E true t ht (some m) (fun k => n ≤ k)))
  convert h using 1 <;> apply tsum_congr <;> intro k <;> split_ifs <;> rfl


/-- Auxiliary clock bounds do not change the bounded half-line transition
kernel at any nonnegative real time, once the underlying source rates agree. -/
theorem kernel_bounds_independent (E F : Environment) (hR : E.rates = F.rates)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    BoundedPaths.kernel E dual t (some n) (some m) = BoundedPaths.kernel F dual t (some n) (some m) := by
  have hE := kernel_matches_minimal E dual t ht n m
  have hF := kernel_matches_minimal F dual t ht n m
  change ENNReal.ofReal (BoundedPaths.kernel E dual t (some n) (some m)) =
    ⨆ B : ℕ, ENNReal.ofReal (finiteTransition E.rates dual B t n m) at hE
  change ENNReal.ofReal (BoundedPaths.kernel F dual t (some n) (some m)) =
    ⨆ B : ℕ, ENNReal.ofReal (finiteTransition F.rates dual B t n m) at hF
  rw [hR] at hE
  exact (ENNReal.ofReal_eq_ofReal_iff
    ((BoundedDuality.kernel_countingProbability E dual t ht _).1 _)
    ((BoundedDuality.kernel_countingProbability F dual t ht _).1 _)).mp (hE.trans hF.symm)

end KM.FiniteBoxComparison
