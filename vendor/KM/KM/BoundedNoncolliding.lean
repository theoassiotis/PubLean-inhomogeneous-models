module

public import KM.BoundedPaths
public import DetStructures.Path.Hitting

/-! Bounded-rate independent birth--death rows, killed on leaving the strict
chamber.  The row law below is built from an explicit asynchronous stochastic
matrix and a common Poisson clock.  The parameter `N` describes `N + 1`
particles; the empty row is treated separately at the end of this file. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace KM.BoundedNoncolliding

open BoundedPaths

abbrev Row (N : ℕ) := Fin (N + 1) → State
abbrev Sample (N : ℕ) := DetStructures.Path.Sample (Row N)

/-- One-coordinate replacement, including cemetery updates. -/
def replace {N : ℕ} (x : Row N) (i : Fin (N + 1)) (z : State) : Row N :=
  Function.update x i z

def up {N : ℕ} (x : Row N) (i : Fin (N + 1)) : Row N :=
  match x i with
  | none => x
  | some k => replace x i (some (k + 1))

def downRow {N : ℕ} (x : Row N) (i : Fin (N + 1)) : Row N :=
  match x i with
  | none => x
  | some k => replace x i (down k)

/-- One of the `N + 1` coordinates is selected at each clock ring. -/
def holding (E : Environment) (dual : Bool) {N : ℕ} (x y : Row N) : ℝ :=
  (∑ i : Fin (N + 1),
    match x i with
    | none => DetStructures.delta x y
    | some k =>
        birthRate E dual k / E.clock * DetStructures.delta (up x i) y +
        deathRate E dual k / E.clock * DetStructures.delta (downRow x i) y +
        (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
          DetStructures.delta x y) / (N + 1 : ℕ)

private theorem delta_nonneg {α : Type*} (x y : α) :
    0 ≤ DetStructures.delta x y := by
  unfold DetStructures.delta
  split_ifs <;> norm_num

private theorem delta_hasSum {α : Type*} [Countable α] (x : α) :
    HasSum (DetStructures.delta x) 1 := by
  have he : DetStructures.delta x = fun y => if y = x then (1 : ℝ) else 0 := by
    funext y
    simp [DetStructures.delta, eq_comm]
  rw [he]
  exact hasSum_ite_eq x 1

theorem holding_nonneg (E : Environment) (dual : Bool) {N : ℕ}
    (x y : Row N) : 0 ≤ holding E dual x y := by
  unfold holding
  refine div_nonneg (Finset.sum_nonneg (fun i _ => ?_)) (by positivity)
  cases hi : x i with
  | none => exact delta_nonneg x y
  | some k =>
    apply add_nonneg
    · exact add_nonneg
        (mul_nonneg (div_nonneg (birthRate_nonneg E dual k) E.clock_pos.le)
          (delta_nonneg _ _))
        (mul_nonneg (div_nonneg (deathRate_nonneg E dual k) E.clock_pos.le)
          (delta_nonneg _ _))
    · exact mul_nonneg
        (sub_nonneg.mpr ((div_le_one E.clock_pos).mpr (totalRate_le E dual k)))
        (delta_nonneg _ _)

theorem holding_hasSum (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) : HasSum (holding E dual x) 1 := by
  have hi (i : Fin (N + 1)) : HasSum (fun y : Row N =>
      match x i with
      | none => DetStructures.delta x y
      | some k =>
          birthRate E dual k / E.clock * DetStructures.delta (up x i) y +
          deathRate E dual k / E.clock * DetStructures.delta (downRow x i) y +
          (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
            DetStructures.delta x y) 1 := by
    cases h : x i with
    | none => exact delta_hasSum x
    | some k =>
      have hs := (((delta_hasSum (up x i)).mul_left
          (birthRate E dual k / E.clock)).add
          ((delta_hasSum (downRow x i)).mul_left
            (deathRate E dual k / E.clock))).add
          ((delta_hasSum x).mul_left
            (1 - (birthRate E dual k + deathRate E dual k) / E.clock))
      convert hs using 1; ring
  have hs := (hasSum_sum (s := Finset.univ) (fun i _ => hi i)).div_const (N + 1 : ℕ)
  change HasSum (holding E dual x) 1
  convert hs using 1
  · rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    exact (div_self hn).symm

theorem holding_countingProbability (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) : DetStructures.CountingProbability (holding E dual x) :=
  ⟨holding_nonneg E dual x, (holding_hasSum E dual x).summable,
    (holding_hasSum E dual x).tsum_eq⟩

def jointClock (E : Environment) (N : ℕ) : ℝ := (N + 1 : ℕ) * E.clock

theorem jointClock_pos (E : Environment) (N : ℕ) : 0 < jointClock E N :=
  mul_pos (by positivity) E.clock_pos

/-- Actual clock and stochastic skeleton law for `N + 1` particles. -/
def pathLaw (E : Environment) (dual : Bool) {N : ℕ} (x : Row N) :
    Measure (Sample N) :=
  DetStructures.Path.pathMeasure (jointClock E N) (holding E dual)
    (holding_countingProbability E dual) x

instance pathLaw_probability (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) : IsProbabilityMeasure (pathLaw E dual x) :=
  DetStructures.Path.pathMeasure_probability (jointClock_pos E N) _ _ _

def process {N : ℕ} (t : ℝ) (ω : Sample N) : Row N :=
  DetStructures.Path.timeState t ω

theorem process_measurable (N : ℕ) (t : ℝ) : Measurable (process (N := N) t) :=
  DetStructures.Path.measurable_timeState t

theorem process_cadlag {N : ℕ} (ω : Sample N) :
    IsCadlag (fun t : ℝ => process t ω) :=
  DetStructures.Path.timeState_isCadlag ω

def kernel (E : Environment) (dual : Bool) {N : ℕ} :
    ℝ → Row N → Row N → ℝ :=
  DetStructures.poissonEvolution (jointClock E N) (holding E dual)

/-- Sum of the one-particle birth--death generators, with cemetery absorbing. -/
def generator (E : Environment) (dual : Bool) {N : ℕ} (x y : Row N) : ℝ :=
  ∑ i : Fin (N + 1),
    match x i with
    | none => 0
    | some k =>
        birthRate E dual k *
          (DetStructures.delta (up x i) y - DetStructures.delta x y) +
        deathRate E dual k *
          (DetStructures.delta (downRow x i) y - DetStructures.delta x y)

/-- The `N + 1` particle clock has rate `(N + 1) * c`; its generator is
the sum of the one-coordinate generators, including death to cemetery. -/
theorem generator_eq_holding (E : Environment) (dual : Bool) {N : ℕ}
    (x y : Row N) :
    generator E dual x y =
      jointClock E N * (holding E dual x y - DetStructures.delta x y) := by
  have hc : E.clock ≠ 0 := E.clock_pos.ne'
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlocal (i : Fin (N + 1)) :
      E.clock * ((match x i with
        | none => DetStructures.delta x y
        | some k =>
            birthRate E dual k / E.clock * DetStructures.delta (up x i) y +
            deathRate E dual k / E.clock * DetStructures.delta (downRow x i) y +
            (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
              DetStructures.delta x y) - DetStructures.delta x y) =
        (match x i with
        | none => 0
        | some k =>
            birthRate E dual k *
              (DetStructures.delta (up x i) y - DetStructures.delta x y) +
            deathRate E dual k *
              (DetStructures.delta (downRow x i) y - DetStructures.delta x y)) := by
    cases h : x i with
    | none => simp
    | some k =>
      simp only
      field_simp
      ring
  let q : Fin (N + 1) → ℝ := fun i =>
    match x i with
    | none => DetStructures.delta x y
    | some k =>
        birthRate E dual k / E.clock * DetStructures.delta (up x i) y +
        deathRate E dual k / E.clock * DetStructures.delta (downRow x i) y +
        (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
          DetStructures.delta x y
  have hsum : generator E dual x y =
      E.clock * ((∑ i : Fin (N + 1), q i) -
        (N + 1 : ℕ) * DetStructures.delta x y) := by
    calc
      generator E dual x y =
          ∑ i : Fin (N + 1), E.clock * (q i - DetStructures.delta x y) := by
            unfold generator
            exact Finset.sum_congr rfl (fun i _ => (hlocal i).symm)
      _ = E.clock * ∑ i : Fin (N + 1),
          (q i - DetStructures.delta x y) := by rw [Finset.mul_sum]
      _ = E.clock * ((∑ i : Fin (N + 1), q i) -
          (N + 1 : ℕ) * DetStructures.delta x y) := by
            rw [Finset.sum_sub_distrib]
            simp
  rw [hsum]
  change E.clock * ((∑ i, q i) - (N + 1 : ℕ) * DetStructures.delta x y) =
    ((N + 1 : ℕ) : ℝ) * E.clock *
      ((∑ i, q i) / (N + 1 : ℕ) - DetStructures.delta x y)
  field_simp

theorem kernel_hasDerivAt_zero (E : Environment) (dual : Bool) {N : ℕ}
    (x y : Row N) :
    HasDerivAt (fun t => kernel E dual t x y) (generator E dual x y) 0 := by
  rw [generator_eq_holding]
  exact DetStructures.poissonEvolution_hasDerivAt_zero
    (holding_countingProbability E dual) (jointClock E N) x y

                                                                         
                                                                  
theorem generator_live_eq_source_rates (E : Environment) (dual : Bool)
    {N : ℕ} (a : Fin (N + 1) → ℕ) (y : Row N) :
    generator E dual (fun i : Fin (N + 1) => some (a i)) y =
      ∑ i : Fin (N + 1),
        ((KM.activeRates E.rates dual).birth (a i) *
          (DetStructures.delta
            (Function.update (fun j : Fin (N + 1) => some (a j)) i (some (a i + 1))) y -
            DetStructures.delta (fun j : Fin (N + 1) => some (a j)) y) +
        (KM.activeRates E.rates dual).death (a i) *
          (DetStructures.delta
            (Function.update (fun j : Fin (N + 1) => some (a j)) i
              (BoundedPaths.down (a i))) y -
            DetStructures.delta (fun j : Fin (N + 1) => some (a j)) y)) := by
  simp only [generator, up, downRow, replace, birthRate_eq_active,
    deathRate_eq_active]

theorem pathLaw_fdd (E : Environment) (dual : Bool) {N : ℕ} (x : Row N)
    {m : ℕ} (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m + 1) → Row N) :
    pathLaw E dual x {ω | (fun j => process (times j) ω) = a} =
      ENNReal.ofReal (DetStructures.fdd (kernel E dual)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) :=
  DetStructures.Path.pathMeasure_fdd (jointClock_pos E N) _ _ x times hmono a

/-- Strictly increasing live sites.  Cemetery and collisions are unsafe. -/
def Safe {N : ℕ} (x : Row N) : Prop :=
  ∃ a : Fin (N + 1) → ℕ, StrictMono a ∧ x = fun i => some (a i)

abbrev Chamber (N : ℕ) := {x : Row N // Safe x}

def killedKernel (E : Environment) (dual : Bool) (N : ℕ) :
    ℝ → Chamber N → Chamber N → ℝ :=
  DetStructures.poissonEvolution (jointClock E N)
    (fun x y => holding E dual x.val y.val)

/-- Exact endpoint and survival probability, tested at every real time. -/
theorem pathLaw_survival (E : Environment) (dual : Bool) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber N) :
    (pathLaw E dual x.val).real
      (DetStructures.Path.JointEvent Safe t y.val) =
        killedKernel E dual N t x y :=
  DetStructures.Path.jointEvent_real_eq_poisson (jointClock_pos E N)
    _ _ Safe t ht x y

def exitTime {N : ℕ} (ω : Sample N) : ℝ≥0∞ :=
  DetStructures.Path.exitTime Safe ω

theorem measurable_exitTime (N : ℕ) : Measurable (exitTime (N := N)) :=
  DetStructures.Path.measurable_exitTime Safe

theorem exitTime_le_iff {N : ℕ} (ω : Sample N) (t : ℝ) (ht : 0 ≤ t) :
    exitTime ω ≤ ENNReal.ofReal t ↔
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ ¬ Safe (process s ω) :=
  DetStructures.Path.exitTime_le_iff_exists_unsafe Safe ω t ht

theorem pathLaw_before_exit (E : Environment) (dual : Bool) (N : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber N) :
    (pathLaw E dual x.val).real
      {ω | process t ω = y.val ∧ ENNReal.ofReal t < exitTime ω} =
        killedKernel E dual N t x y := by
  change (pathLaw E dual x.val).real
    {ω | DetStructures.Path.timeState t ω = y.val ∧
      ENNReal.ofReal t < DetStructures.Path.exitTime Safe ω} = _
  rw [← DetStructures.Path.jointEvent_eq_before_exit Safe t ht y.val]
  exact pathLaw_survival E dual N t ht x y

/-- A finite strict chamber used for the killed finite-box generator. -/
abbrev FiniteChamber (N B : ℕ) :=
  {a : Fin (N + 1) → Fin B // StrictMono (fun i => (a i).val)}

def finiteEmbed {N B : ℕ} (x : FiniteChamber N B) : Row N :=
  fun i => some (x.val i).val

theorem finiteEmbed_injective (N B : ℕ) :
    Function.Injective (@finiteEmbed N B) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact Fin.ext (Option.some.inj (congrFun h i))

def finiteKilledStep (E : Environment) (dual : Bool) (N B : ℕ)
    (x y : FiniteChamber N B) : ℝ :=
  holding E dual (finiteEmbed x) (finiteEmbed y)

def finiteKilledGenerator (E : Environment) (dual : Bool) (N B : ℕ)
    (x y : FiniteChamber N B) : ℝ :=
  jointClock E N *
    (finiteKilledStep E dual N B x y - DetStructures.delta x y)

/-- The finite-box killed generator is exactly the unrestricted product
birth--death generator restricted to the finite chamber.  Outgoing mass is
discarded, so this is a sub-Markov generator at collision and box edges. -/
theorem finiteKilledGenerator_eq_row (E : Environment) (dual : Bool)
    (N B : ℕ) (x y : FiniteChamber N B) :
    finiteKilledGenerator E dual N B x y =
      generator E dual (finiteEmbed x) (finiteEmbed y) := by
  have he : (finiteEmbed x = finiteEmbed y) ↔ x = y :=
    ⟨fun h => (finiteEmbed_injective N B) h, fun h => congrArg finiteEmbed h⟩
  have hd : DetStructures.delta (finiteEmbed x) (finiteEmbed y) =
      DetStructures.delta x y := by simp [DetStructures.delta, he]
  rw [generator_eq_holding, hd]
  rfl

theorem finiteKilledGenerator_eq_source_rates (E : Environment) (dual : Bool)
    (N B : ℕ) (x y : FiniteChamber N B) :
    finiteKilledGenerator E dual N B x y =
      ∑ i : Fin (N + 1),
        ((KM.activeRates E.rates dual).birth (x.val i).val *
          (DetStructures.delta
            (Function.update (finiteEmbed x) i (some ((x.val i).val + 1)))
              (finiteEmbed y) - DetStructures.delta x y) +
        (KM.activeRates E.rates dual).death (x.val i).val *
          (DetStructures.delta
            (Function.update (finiteEmbed x) i (down (x.val i).val))
              (finiteEmbed y) - DetStructures.delta x y)) := by
  rw [finiteKilledGenerator_eq_row]
  rw [show finiteEmbed x =
    (fun i : Fin (N + 1) => some ((x.val i).val)) from rfl]
  rw [generator_live_eq_source_rates]
  have hd : DetStructures.delta (finiteEmbed x) (finiteEmbed y) =
      DetStructures.delta x y := by
    simp [DetStructures.delta,
      (finiteEmbed_injective N B).eq_iff]
  have hf : (fun i : Fin (N + 1) => some ((x.val i).val)) = finiteEmbed x := rfl
  rw [hf, hd]

/-- The zero-particle row is a singleton; its holding matrix is the identity.
The clock rate is immaterial because no coordinate can jump. -/
abbrev EmptyRow := Fin 0 → State
abbrev EmptySample := DetStructures.Path.Sample EmptyRow

def emptyHolding (x y : EmptyRow) : ℝ := DetStructures.delta x y

def emptyPathLaw (E : Environment) (x : EmptyRow) : Measure EmptySample :=
  DetStructures.Path.pathMeasure E.clock emptyHolding
    (fun _ => DetStructures.delta_countingProbability _) x

instance emptyPathLaw_probability (E : Environment) (x : EmptyRow) :
    IsProbabilityMeasure (emptyPathLaw E x) :=
  DetStructures.Path.pathMeasure_probability E.clock_pos _ _ _

theorem empty_process_constant (x : EmptyRow) (t : ℝ) (ω : EmptySample) :
    DetStructures.Path.timeState t ω = x := by
  funext i
  exact Fin.elim0 i

theorem empty_survival_probability_one (E : Environment) (x : EmptyRow)
    (t : ℝ) :
    (emptyPathLaw E x).real
      (DetStructures.Path.JointEvent (fun _ : EmptyRow => True) t x) = 1 := by
  have he : DetStructures.Path.JointEvent (fun _ : EmptyRow => True) t x = Set.univ := by
    ext ω
    simp [DetStructures.Path.JointEvent, empty_process_constant x t ω]
  rw [he]
  simp

end KM.BoundedNoncolliding
