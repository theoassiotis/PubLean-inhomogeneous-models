module

public import KM.Semigroups
public import DetStructures.Path.Continuous.FDD
public import DetStructures.Path.Survival
public import DetStructures.Uniformization.Generator

                                                                             
                                                                          
                                                                         
                                 
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators
namespace KM.BoundedPaths

/-- Explicit bounded-rate SPECIAL CASE, with a common original/dual clock.
The bounds are numerical rate hypotheses, not process-law assumptions. -/
structure Environment where
  rates : KM.Rates
  halfLine : rates.lattice = .halfLine
  positive : KM.PositiveRates rates
  clock : ℝ
  clock_pos : 0 < clock
  original_bound : ∀ n : ℕ, rates.birth n + rates.death n ≤ clock
  dual_bound : ∀ n : ℕ, rates.death ((n : ℤ) + 1) + rates.birth n ≤ clock

abbrev State := Option ℕ
abbrev Sample := DetStructures.Path.Sample State

/-- `none` is the cemetery and `some n` is the live half-line site n. -/
def down : ℕ → State
  | 0 => none
  | n + 1 => some n

def birthRate (E : Environment) (dual : Bool) (n : ℕ) : ℝ :=
  if dual then E.rates.death ((n : ℤ) + 1) else E.rates.birth n

def deathRate (E : Environment) (dual : Bool) (n : ℕ) : ℝ :=
  if dual then E.rates.birth n else E.rates.death n

theorem original_birth_pos (E : Environment) (n : ℕ) : 0 < E.rates.birth n :=
  E.positive.1 n (Or.inr (Int.natCast_nonneg n))

theorem original_death_zero (E : Environment) : E.rates.death 0 = 0 :=
  E.positive.2.2 E.halfLine

theorem original_death_succ_pos (E : Environment) (n : ℕ) :
    0 < E.rates.death ((n : ℤ) + 1) :=
  E.positive.2.1 _ (Or.inr (by omega)) (Or.inr (by omega))

theorem original_death_nonneg (E : Environment) (n : ℕ) : 0 ≤ E.rates.death n := by
  cases n with
  | zero => simp [(original_death_zero E)]
  | succ n => simpa using ((original_death_succ_pos E) n).le

theorem birthRate_nonneg (E : Environment) (dual : Bool) (n : ℕ) :
    0 ≤ (birthRate E) dual n := by
  cases dual <;> simp [birthRate, (original_birth_pos E) n |>.le,
    (original_death_succ_pos E) n |>.le]

theorem deathRate_nonneg (E : Environment) (dual : Bool) (n : ℕ) :
    0 ≤ (deathRate E) dual n := by
  cases dual <;> simp [deathRate, (original_birth_pos E) n |>.le,
    (original_death_nonneg E) n]

theorem totalRate_le (E : Environment) (dual : Bool) (n : ℕ) :
    (birthRate E) dual n + (deathRate E) dual n ≤ E.clock := by
  cases dual
  · exact E.original_bound n
  · exact E.dual_bound n

/-- A real-valued finite-support atom. -/
def atom (x : State) (mass : ℝ) (y : State) : ℝ := if y = x then mass else 0

theorem atom_hasSum (x : State) (mass : ℝ) : HasSum (atom x mass) mass :=
  hasSum_ite_eq x mass

theorem atom_nonneg (x : State) {mass : ℝ} (hm : 0 ≤ mass) (y : State) :
    0 ≤ atom x mass y := by
  simp only [atom]
  split_ifs <;> positivity

/-- Uniformized holding matrix. Down from zero reaches the cemetery; the
original process has zero mass on this edge, while the dual has λ(0)/c. -/
def holding (E : Environment) (dual : Bool) : State → State → ℝ
  | none => atom none 1
  | some n => fun y =>
      atom (some (n + 1)) ((birthRate E) dual n / E.clock) y +
      atom (down n) ((deathRate E) dual n / E.clock) y +
      atom (some n) (1 - ((birthRate E) dual n + (deathRate E) dual n) / E.clock) y

theorem holding_nonneg (E : Environment) (dual : Bool) (x y : State) :
    0 ≤ (holding E) dual x y := by
  cases x with
  | none => exact atom_nonneg none zero_le_one y
  | some n =>
    apply add_nonneg
    · exact add_nonneg
        (atom_nonneg _ (div_nonneg ((birthRate_nonneg E) dual n) E.clock_pos.le) y)
        (atom_nonneg _ (div_nonneg ((deathRate_nonneg E) dual n) E.clock_pos.le) y)
    · exact atom_nonneg _ (sub_nonneg.mpr
        ((div_le_one E.clock_pos).mpr ((totalRate_le E) dual n))) y

theorem holding_hasSum (E : Environment) (dual : Bool) (x : State) :
    HasSum ((holding E) dual x) 1 := by
  cases x with
  | none => exact atom_hasSum none 1
  | some n =>
    have h := ((atom_hasSum (some (n + 1)) ((birthRate E) dual n / E.clock)).add
      (atom_hasSum (down n) ((deathRate E) dual n / E.clock))).add
      (atom_hasSum (some n) (1 - ((birthRate E) dual n + (deathRate E) dual n) / E.clock))
    have hm : (birthRate E) dual n / E.clock + (deathRate E) dual n / E.clock +
        (1 - ((birthRate E) dual n + (deathRate E) dual n) / E.clock) = 1 := by ring
    rw [hm] at h
    exact h

theorem holding_countingProbability (E : Environment) (dual : Bool) (x : State) :
    DetStructures.CountingProbability ((holding E) dual x) :=
  ⟨(holding_nonneg E) dual x, ((holding_hasSum E) dual x).summable,
    ((holding_hasSum E) dual x).tsum_eq⟩

@[simp] theorem holding_none (E : Environment) (dual : Bool) (y : State) :
    (holding E) dual none y = if y = none then 1 else 0 := rfl

/-- The discrete topology on the live sites plus cemetery. -/
instance : TopologicalSpace State := ⊥
instance : DiscreteTopology State := ⟨rfl⟩
instance : MeasurableSpace State := ⊤
instance : MeasurableSingletonClass State := ⟨fun _ => trivial⟩

/-- Actual independent exponential renewal clock and stochastic skeleton law. -/
def pathLaw (E : Environment) (dual : Bool) (x : State) : Measure Sample :=
  DetStructures.Path.pathMeasure E.clock (holding E dual)
    (holding_countingProbability E dual) x

/-- Evaluation of the actual right-continuous clock/skeleton path. -/
def process (t : ℝ) (ω : Sample) : State := DetStructures.Path.timeState t ω

                                                                            
                                                                     
def kernel (E : Environment) (dual : Bool) : ℝ → State → State → ℝ :=
  DetStructures.poissonEvolution E.clock (holding E dual)

instance pathLaw_probability (E : Environment) (dual : Bool) (x : State) :
    IsProbabilityMeasure (pathLaw E dual x) :=
  DetStructures.Path.pathMeasure_probability E.clock_pos _ _ x

theorem process_measurable (t : ℝ) : Measurable (process t) :=
  DetStructures.Path.measurable_timeState t

theorem process_cadlag (ω : Sample) : IsCadlag (fun t : ℝ => process t ω) :=
  DetStructures.Path.timeState_isCadlag ω

@[simp] theorem process_zero (ω : Sample) : process 0 ω = ω.2 0 :=
  DetStructures.Path.timeState_zero ω

theorem pathLaw_initial (E : Environment) (dual : Bool) (x : State) :
    (pathLaw E dual x).map (process 0) = Measure.dirac x := by
  let := DetStructures.Path.Clock.clockMeasure_probability E.clock_pos
  have he : process 0 = (fun z : ℕ → State => z 0) ∘ Prod.snd := by
    funext ω
    exact process_zero ω
  rw [he, ← Measure.map_map (measurable_pi_apply 0) measurable_snd]
  simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact DetStructures.Path.trajectoryMeasure_initial _ _ x

theorem kernel_stochasticSemigroup (E : Environment) (dual : Bool) :
    DetStructures.StochasticSemigroup (kernel E dual) :=
  DetStructures.poissonEvolution_stochasticSemigroup
    (holding_countingProbability E dual) E.clock E.clock_pos.le

/-- Full FDDs, allowing positive first times and repeated observation times. -/
theorem pathLaw_fdd (E : Environment) (dual : Bool) (x : State)
    {n : ℕ} (times : Fin (n + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (n + 1) → State) :
    pathLaw E dual x {ω | (fun j => process (times j) ω) = a} =
      ENNReal.ofReal (DetStructures.fdd (kernel E dual)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) :=
  DetStructures.Path.pathMeasure_fdd E.clock_pos _ _ x times hmono a

/-- Every killed endpoint/survival law is computed for this actual path and
all real times, by the Poisson kernel of the restricted holding matrix. -/
theorem pathLaw_survival (E : Environment) (dual : Bool)
    (safe : State → Prop) (t : ℝ) (ht : 0 ≤ t) (x y : {a // safe a}) :
    (pathLaw E dual x.val).real
        (DetStructures.Path.JointEvent safe t y.val) =
      DetStructures.poissonEvolution E.clock
        (fun a b : {a // safe a} => holding E dual a.val b.val) t x y :=
  DetStructures.Path.jointEvent_real_eq_poisson E.clock_pos _ _ safe t ht x y

/-- Source-rate correspondence for both choices, including dual killing at 0. -/
theorem birthRate_eq_active (E : Environment) (dual : Bool) (n : ℕ) :
    birthRate E dual n = (KM.activeRates E.rates dual).birth n := by
  cases dual <;> simp [birthRate, KM.activeRates, KM.dualRates]

theorem deathRate_eq_active (E : Environment) (dual : Bool) (n : ℕ) :
    deathRate E dual n = (KM.activeRates E.rates dual).death n := by
  cases dual <;> simp [deathRate, KM.activeRates, KM.dualRates]

@[simp] theorem holding_up (E : Environment) (dual : Bool) (n : ℕ) :
    holding E dual (some n) (some (n + 1)) = birthRate E dual n / E.clock := by
  cases n <;> simp [holding, atom, down]
  all_goals omega

@[simp] theorem holding_down (E : Environment) (dual : Bool) (n : ℕ) :
    holding E dual (some n) (down n) = deathRate E dual n / E.clock := by
  cases n <;> simp [holding, atom, down]
  all_goals omega

@[simp] theorem holding_stay (E : Environment) (dual : Bool) (n : ℕ) :
    holding E dual (some n) (some n) =
      1 - (birthRate E dual n + deathRate E dual n) / E.clock := by
  cases n <;> simp [holding, atom, down]

@[simp] theorem holding_original_to_cemetery (E : Environment) (n : ℕ) :
    holding E false (some n) none = 0 := by
  cases n <;> simp [holding, atom, down, deathRate, original_death_zero E]

@[simp] theorem holding_dual_zero_to_cemetery (E : Environment) :
    holding E true (some 0) none = E.rates.birth 0 / E.clock := by
  simp [holding, atom, down, deathRate]

/-- The source birth--death generator on live sites, extended by an absorbing
cemetery. The dual's down edge at zero has rate λ(0). -/
def generator (E : Environment) (dual : Bool) : State → State → ℝ
  | none => fun _ => 0
  | some n => fun y =>
      birthRate E dual n *
        (DetStructures.delta (some (n + 1)) y - DetStructures.delta (some n) y) +
      deathRate E dual n *
        (DetStructures.delta (down n) y - DetStructures.delta (some n) y)

theorem atom_eq_mul_delta (x y : State) (mass : ℝ) :
    atom x mass y = mass * DetStructures.delta x y := by
  by_cases h : y = x
  · subst y; simp [atom, DetStructures.delta]
  · simp [atom, DetStructures.delta, h, Ne.symm h]

theorem generator_eq_holding (E : Environment) (dual : Bool) (x y : State) :
    generator E dual x y =
      E.clock * (holding E dual x y - DetStructures.delta x y) := by
  cases x with
  | none =>
    by_cases h : y = none <;> simp [generator, holding, atom, DetStructures.delta, h, eq_comm]
  | some n =>
    simp only [generator, holding, atom_eq_mul_delta]
    field_simp [E.clock_pos.ne']
    ring

/-- The derivative of the constructed Poisson kernel is exactly the specified
birth--death generator, without an assumed generator/process correspondence. -/
theorem kernel_hasDerivAt_zero (E : Environment) (dual : Bool) (x y : State) :
    HasDerivAt (fun t => kernel E dual t x y) (generator E dual x y) 0 := by
  rw [generator_eq_holding]
  exact DetStructures.poissonEvolution_hasDerivAt_zero
    (holding_countingProbability E dual) E.clock x y

/-- The two marginals retain the actual independently constructed clock and
infinite stochastic skeleton measures. -/
theorem pathLaw_skeleton (E : Environment) (dual : Bool) (x : State) :
    (pathLaw E dual x).map Prod.snd =
      DetStructures.Path.trajectoryMeasure (holding E dual)
        (holding_countingProbability E dual) x := by
  let := DetStructures.Path.Clock.clockMeasure_probability E.clock_pos
  simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_snd_prod,
    measure_univ, one_smul]

theorem pathLaw_clock (E : Environment) (dual : Bool) (x : State) :
    (pathLaw E dual x).map Prod.fst =
      DetStructures.Path.Clock.clockMeasure E.clock := by
  simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_fst_prod,
    measure_univ, one_smul]

                                                                        
                                                                            
                                                                             
                                               
theorem transitionKernel_ae_nonzero (E : Environment) (dual : Bool) (a : State) :
    ∀ᵐ b ∂DetStructures.Path.transitionKernel (holding E dual)
      (holding_countingProbability E dual) a, holding E dual a b ≠ 0 := by
  rw [ae_iff]
  change (DetStructures.Path.rowPMF (holding E dual)
    (holding_countingProbability E dual) a).toMeasure {b | ¬ holding E dual a b ≠ 0} = 0
  rw [PMF.toMeasure_apply _ (Set.to_countable _ |>.measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  change (if ¬ holding E dual a b ≠ 0 then ENNReal.ofReal (holding E dual a b) else 0) = 0
  by_cases hb : holding E dual a b = 0 <;> simp [hb]

theorem trajectory_ae_supported_updates (E : Environment) (dual : Bool) (x : State) :
    ∀ᵐ Z ∂DetStructures.Path.trajectoryMeasure (holding E dual)
      (holding_countingProbability E dual) x, ∀ n,
      holding E dual (Z n) (Z (n + 1)) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  have hc : ∀ᵐ z ∂(DetStructures.Path.trajectoryMeasure (holding E dual)
      (holding_countingProbability E dual) x).map (Preorder.frestrictLe n),
      ∀ᵐ y ∂DetStructures.Path.historyKernel (holding E dual)
        (holding_countingProbability E dual) n z,
        holding E dual (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) y ≠ 0 :=
    Filter.Eventually.of_forall (fun z => transitionKernel_ae_nonzero E dual _)
  have hj := Measure.ae_compProd_of_ae_ae
    (p := fun z : (Finset.Iic n → State) × State =>
      holding E dual (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) z.2 ≠ 0)
    (Set.to_countable _ |>.measurableSet) hc
  rw [DetStructures.Path.trajectoryMeasure_prefix_next] at hj
  exact ae_of_ae_map
    (f := fun Z : ℕ → State => (Preorder.frestrictLe n Z, Z (n + 1))) (by fun_prop) hj

/-- All actual embedded updates use a nonzero holding-matrix entry. -/
theorem pathLaw_ae_supported_updates (E : Environment) (dual : Bool) (x : State) :
    ∀ᵐ ω ∂pathLaw E dual x, ∀ n,
      holding E dual (ω.2 n) (ω.2 (n + 1)) ≠ 0 := by
  have h : ∀ᵐ Z ∂(pathLaw E dual x).map Prod.snd, ∀ n,
      holding E dual (Z n) (Z (n + 1)) ≠ 0 := by
    rw [pathLaw_skeleton]
    exact trajectory_ae_supported_updates E dual x
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- In particular the clock's positive holding times have epochs diverging to
infinity. This proves local finiteness for the constructed bounded special case. -/
theorem pathLaw_ae_goodClock (E : Environment) (dual : Bool) (x : State) :
    ∀ᵐ ω ∂pathLaw E dual x, DetStructures.Path.Clock.GoodClock ω.1 := by
  have h : ∀ᵐ z ∂(pathLaw E dual x).map Prod.fst,
      DetStructures.Path.Clock.GoodClock z := by
    rw [pathLaw_clock]
    exact DetStructures.Path.Clock.ae_goodClock E.clock_pos
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem skeleton_absorbing {Z : ℕ → State}
    (hZ : ∀ n, Z n = none → Z (n + 1) = none)
    {n m : ℕ} (hnm : n ≤ m) (hn : Z n = none) : Z m = none := by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih => exact hZ m ih

theorem process_absorbing_of_skeleton (ω : Sample)
    (hZ : ∀ n, ω.2 n = none → ω.2 (n + 1) = none)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h : process s ω = none) :
    process t ω = none := by
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simp only [process, DetStructures.Path.timeState, ite_eq_left hG] at h ⊢
    exact skeleton_absorbing hZ (DetStructures.Path.Clock.count_mono hG hs hst) h
  · simpa only [process, DetStructures.Path.timeState, ite_eq_right hG] using h

/-- Cemetery absorption holds simultaneously for every pair of real times. -/
theorem pathLaw_ae_absorbing (E : Environment) (dual : Bool) (x : State) :
    ∀ᵐ ω ∂pathLaw E dual x, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      process s ω = none → process t ω = none := by
  filter_upwards [pathLaw_ae_supported_updates E dual x] with ω hω
  have hZ : ∀ n, ω.2 n = none → ω.2 (n + 1) = none := by
    intro n hn
    by_contra hnext
    have h := hω n
    rw [hn, holding_none, ite_eq_right hnext] at h
    exact h rfl
  intro s t hs hst h
  exact process_absorbing_of_skeleton ω hZ hs hst h

theorem pathLaw_ae_start (E : Environment) (dual : Bool) (x : State) :
    ∀ᵐ ω ∂pathLaw E dual x, process 0 ω = x := by
  have h : ∀ᵐ y ∂(pathLaw E dual x).map (process 0), y = x := by
    rw [pathLaw_initial]
    simp
  exact ae_of_ae_map (process_measurable 0).aemeasurable h

/-- The original process started at a live site stays live at every real time;
its formally present zero-to-cemetery edge has exactly zero rate. -/
theorem pathLaw_original_ae_live (E : Environment) (n : ℕ) :
    ∀ᵐ ω ∂pathLaw E false (some n), ∀ t : ℝ, process t ω ≠ none := by
  filter_upwards [pathLaw_ae_supported_updates E false (some n),
    pathLaw_ae_start E false (some n)] with ω hω hstart
  have hZ : ∀ k, ω.2 k ≠ none := by
    intro k
    induction k with
    | zero => simpa using (show process 0 ω ≠ none by rw [hstart]; simp)
    | succ k ih =>
      intro hk
      cases hz : ω.2 k with
      | none => exact ih hz
      | some j =>
        have h := hω k
        rw [hz, hk, holding_original_to_cemetery] at h
        exact h rfl
  intro t
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simpa only [process, DetStructures.Path.timeState, ite_eq_left hG] using
      hZ (DetStructures.Path.Clock.count t ω.1)
  · simpa only [process, DetStructures.Path.timeState, ite_eq_right hG] using hZ 0

theorem delta_down_live (n m : ℕ) :
    DetStructures.delta (down n) (some m) =
      if (m : ℤ) = (n : ℤ) - 1 then 1 else 0 := by
  cases n with
  | zero => simp [down, DetStructures.delta, show (m : ℤ) ≠ -1 by omega]
  | succ n =>
    by_cases h : m = n
    · subst m; simp [down, DetStructures.delta]
    · simp [down, DetStructures.delta, h, Ne.symm h]

                                                                            
                                                         
theorem generator_live_eq_source (E : Environment) (dual : Bool) (n m : ℕ) :
    generator E dual (some n) (some m) = KM.generator E.rates dual n m := by
  have hnn : KM.InLattice E.rates.lattice (n : ℤ) := Or.inr (by omega)
  have hmm : KM.InLattice E.rates.lattice (m : ℤ) := Or.inr (by omega)
  simp only [generator, birthRate_eq_active, deathRate_eq_active, delta_down_live,
    KM.generator, hnn, hmm, and_self, ite_eq_left]
  by_cases he : m = n
  · subst m
    simp [DetStructures.delta, show ¬ (n : ℤ) = (n : ℤ) - 1 by omega]
    ring
  by_cases hu : m = n + 1
  · subst m
    simp [DetStructures.delta,
      show (n : ℤ) + 1 ≠ (n : ℤ) by omega,
      show (n : ℤ) + 1 ≠ (n : ℤ) - 1 by omega]
  by_cases hd : (m : ℤ) = (n : ℤ) - 1
  · simp [DetStructures.delta, Ne.symm he, Ne.symm hu, hd,
      show (n : ℤ) - 1 ≠ (n : ℤ) by omega,
      show (n : ℤ) - 1 ≠ (n : ℤ) + 1 by omega]
  · simp [DetStructures.delta, Ne.symm he, Ne.symm hu, hd,
      show (m : ℤ) ≠ (n : ℤ) by omega,
      show (m : ℤ) ≠ (n : ℤ) + 1 by omega]

                                                                      
def liveSite (E : Environment) (n : ℕ) : KM.Site E.rates.lattice :=
  ⟨n, Or.inr (Int.natCast_nonneg n)⟩

                                                                          
                                                                             
                                                                            
                                                                                   
def KernelMatchesMinimalTarget (E : Environment) : Prop :=
  ∀ dual t, 0 ≤ t → ∀ n m : ℕ,
    ENNReal.ofReal (kernel E dual t (some n) (some m)) =
      KM.transitionMass E.rates dual t (liveSite E n) (liveSite E m)

/-- The cemetery extension of the Siegmund order kernel. -/
def siegmund : State → State → ℝ
  | none, _ => 1
  | some _, none => 0
  | some n, some m => if n ≤ m then 1 else 0

theorem siegmund_nonneg (x y : State) : 0 ≤ siegmund x y := by
  cases x <;> cases y <;> simp [siegmund]
  split_ifs <;> norm_num

theorem siegmund_le_one (x y : State) : siegmund x y ≤ 1 := by
  cases x <;> cases y <;> simp [siegmund]
  split_ifs <;> norm_num

/-- Explicit finite action of the holding matrix on an arbitrary function. -/
def holdingAction (E : Environment) (dual : Bool) (x : State) (f : State → ℝ) : ℝ :=
  match x with
  | none => f none
  | some n => f (some n) +
      (birthRate E dual n * (f (some (n + 1)) - f (some n)) +
       deathRate E dual n * (f (down n) - f (some n))) / E.clock

theorem atom_mul (x y : State) (mass : ℝ) (f : State → ℝ) :
    atom x mass y * f y = atom x (mass * f x) y := by
  by_cases h : y = x <;> simp [atom, h]

theorem holdingAction_hasSum (E : Environment) (dual : Bool) (x : State)
    (f : State → ℝ) :
    HasSum (fun y => holding E dual x y * f y) (holdingAction E dual x f) := by
  cases x with
  | none =>
    simpa only [holding, holdingAction, atom_mul, one_mul] using
      atom_hasSum none (f none)
  | some n =>
    simp only [holding, add_mul, atom_mul]
    have h := ((atom_hasSum (some (n + 1))
      (birthRate E dual n / E.clock * f (some (n + 1)))).add
      (atom_hasSum (down n) (deathRate E dual n / E.clock * f (down n)))).add
      (atom_hasSum (some n)
        ((1 - (birthRate E dual n + deathRate E dual n) / E.clock) * f (some n)))
    have hm : birthRate E dual n / E.clock * f (some (n + 1)) +
        deathRate E dual n / E.clock * f (down n) +
        (1 - (birthRate E dual n + deathRate E dual n) / E.clock) * f (some n) =
        holdingAction E dual (some n) f := by
      dsimp only [holdingAction]
      ring
    rw [hm] at h
    exact h

theorem holdingAction_eq_tsum (E : Environment) (dual : Bool) (x : State)
    (f : State → ℝ) :
    (∑' y, holding E dual x y * f y) = holdingAction E dual x f :=
  (holdingAction_hasSum E dual x f).tsum_eq

theorem siegmund_down_left (n m : ℕ) :
    siegmund (down n) (some m) = if (n : ℤ) - 1 ≤ (m : ℤ) then 1 else 0 := by
  cases n with
  | zero => simp [down, siegmund, show (-1 : ℤ) ≤ m by omega]
  | succ n => simp [down, siegmund]

theorem siegmund_down_right (n m : ℕ) :
    siegmund (some n) (down m) = if (n : ℤ) ≤ (m : ℤ) - 1 then 1 else 0 := by
  cases m with
  | zero => simp [down, siegmund, show ¬ (n : ℤ) ≤ -1 by omega]
  | succ m => simp [down, siegmund]

/-- The finite-rate Siegmund calculation for this concrete holding matrix.
No assumed one-step intertwining is packaged into the Environment. -/
theorem holdingAction_siegmund (E : Environment) (x y : State) :
    holdingAction E false x (fun z => siegmund z y) =
      holdingAction E true y (fun z => siegmund x z) := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some m => simp [holdingAction, siegmund]
  | some n =>
    cases y with
    | none =>
      cases n <;> simp [holdingAction, siegmund, down, deathRate, original_death_zero E]
    | some m =>
      simp only [holdingAction, birthRate, deathRate, Bool.false_eq_true,
        ite_eq_left, siegmund_down_left, siegmund_down_right]
      by_cases he : n = m
      · subst n
        simp [siegmund, show ¬ m + 1 ≤ m by omega,
          show (m : ℤ) - 1 ≤ m by omega, show ¬ (m : ℤ) ≤ (m : ℤ) - 1 by omega]
      by_cases hs : n = m + 1
      · subst n
        simp [siegmund, show ¬ m + 1 ≤ m by omega,
          show ¬ m + 1 + 1 ≤ m by omega,
          show ¬ (m : ℤ) + 1 ≤ (m : ℤ) - 1 by omega]
      by_cases hlt : n < m
      · simp [siegmund, show n ≤ m by omega, show n + 1 ≤ m by omega,
          show n ≤ m + 1 by omega, show (n : ℤ) - 1 ≤ m by omega,
          show (n : ℤ) ≤ (m : ℤ) - 1 by omega]
      · simp [siegmund, show ¬ n ≤ m by omega, show ¬ n + 1 ≤ m by omega,
          show ¬ n ≤ m + 1 by omega, show ¬ (n : ℤ) - 1 ≤ m by omega,
          show ¬ (n : ℤ) ≤ (m : ℤ) - 1 by omega]

/-- Checked real one-step Siegmund duality for the original and killed dual
holding matrices on the same actual state space and common clock. -/
theorem holding_siegmund (E : Environment) (x y : State) :
    (∑' z, holding E false x z * siegmund z y) =
      ∑' z, holding E true y z * siegmund x z := by
  rw [holdingAction_eq_tsum, holdingAction_eq_tsum]
  exact holdingAction_siegmund E x y

#print axioms holding_countingProbability
#print axioms pathLaw_probability
#print axioms pathLaw_initial
#print axioms process_cadlag
#print axioms pathLaw_fdd
#print axioms pathLaw_survival
#print axioms kernel_stochasticSemigroup
#print axioms kernel_hasDerivAt_zero
#print axioms pathLaw_ae_absorbing
#print axioms pathLaw_original_ae_live
#print axioms generator_live_eq_source
#print axioms holding_siegmund

end KM.BoundedPaths
