module

public import KM.PolynomialEigenfunction
public import KM.DoobSemigroup
public import KM.BoundedKarlinMcGregor
public import DetStructures.Path.Continuous.FDD

/-!
# Actual noncolliding Doob paths in the bounded half-line model

The stochastic skeleton is obtained from the actual restricted asynchronous
holding matrix and the proved finite-generator harmonicity. Both absorption
at the dual wall and collision exits are discarded before the h transform.
The path law is constructed from that stochastic skeleton and a Poisson
clock; its finite-dimensional law is identified below with the actual Doob
semigroup. No desired path law is assumed.

The construction uses the bundled DetStructures declarations
`Path.pathMeasure`, `Path.pathMeasure_probability`,
`Path.timeState_isCadlag`, and `Path.pathMeasure_fdd`. The stochastic-row
hypothesis is supplied by `step_countingProbability`, and the positive clock
hypothesis by `BoundedNoncolliding.jointClock_pos`. Countability and measurable
singletons come from the concrete finite natural/integer chamber carriers.
The raw killed kernel is identified using the project
`BoundedKarlinMcGregor.pathLaw_survival_eq_kmDet`, which tests survival at
all real times. No spectral input is used.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace KM.DoobPaths
open BoundedPaths PolynomialEigenfunction HalfLineChambers

private theorem delta_nonneg {α : Type*} (x y : α) : 0 ≤ DetStructures.delta x y := by
  simp only [DetStructures.delta]
  split_ifs <;> norm_num

/-- A row Dirac mass restricted to the strict natural chamber. Its finite
weighted sum is exactly the zero extension of the chamber function. -/
theorem rowDelta_hasSum {k : ℕ} (a : Fin k → ℕ) (f : LinkIntertwining.NatOrdered k → ℝ) :
    HasSum (fun y : LinkIntertwining.NatOrdered k => DetStructures.delta a y.val * f y)
      (chamberExtension f a) := by
  by_cases ha : StrictMono a
  · let x : LinkIntertwining.NatOrdered k := ⟨a, ha⟩
    have he : (fun y : LinkIntertwining.NatOrdered k => DetStructures.delta a y.val * f y) =
        (fun y => if y = x then f x else 0) := by
      funext y
      by_cases hy : y = x
      · subst y
        simp [DetStructures.delta, x]
      · have hy' : a ≠ y.val := by
          intro h
          exact hy (Subtype.ext h.symm)
        simp [DetStructures.delta, hy', hy]
    rw [he]
    simpa only [chamberExtension, dite_eq_left ha] using hasSum_ite_eq x (f x)
  · have he : ∀ y : LinkIntertwining.NatOrdered k, a ≠ y.val := by
      intro y h
      exact ha (h ▸ y.property)
    simp only [DetStructures.delta, he, ite_false, zero_mul,
      chamberExtension, dite_eq_right ha]
    exact hasSum_zero

/-- Restriction of the asynchronous nearest-neighbor holding matrix to
strict natural rows; unsafe and cemetery destinations receive no mass. -/
def natRawStep (E : Environment) (dual : Bool) (n : ℕ)
    (x y : LinkIntertwining.NatOrdered (n + 1)) : ℝ :=
  (∑ i : Fin (n + 1),
    (((activeRates E.rates dual).birth (x.val i) / E.clock) *
        DetStructures.delta (upRow x.val i) y.val +
      ((activeRates E.rates dual).death (x.val i) / E.clock) *
        (if x.val i = 0 then 0 else DetStructures.delta (downRow x.val i) y.val) +
      (1 - ((activeRates E.rates dual).birth (x.val i) +
        (activeRates E.rates dual).death (x.val i)) / E.clock) *
          DetStructures.delta x.val y.val)) / (n + 1 : ℕ)

theorem natRawStep_nonneg (E : Environment) (dual : Bool) (n : ℕ)
    (x y : LinkIntertwining.NatOrdered (n + 1)) : 0 ≤ natRawStep E dual n x y := by
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i _
    have hb : 0 ≤ (activeRates E.rates dual).birth (x.val i) := by
      simpa only [birthRate_eq_active] using birthRate_nonneg E dual (x.val i)
    have hd : 0 ≤ (activeRates E.rates dual).death (x.val i) := by
      simpa only [deathRate_eq_active] using deathRate_nonneg E dual (x.val i)
    have hs : 0 ≤ 1 - ((activeRates E.rates dual).birth (x.val i) +
        (activeRates E.rates dual).death (x.val i)) / E.clock := by
      apply sub_nonneg.mpr
      apply (div_le_one E.clock_pos).mpr
      simpa only [birthRate_eq_active, deathRate_eq_active] using totalRate_le E dual (x.val i)
    have hy : 0 ≤ (if x.val i = 0 then 0 else DetStructures.delta (downRow x.val i) y.val) := by
      split_ifs
      · exact le_rfl
      · exact delta_nonneg _ _
    exact add_nonneg
      (add_nonneg (mul_nonneg (div_nonneg hb E.clock_pos.le) (delta_nonneg _ _))
        (mul_nonneg (div_nonneg hd E.clock_pos.le) hy))
      (mul_nonneg hs (delta_nonneg _ _))
  · positivity

/-- Both actual recursive normalizations are strictly positive on their chamber. -/
theorem actualHarmonic_pos (E : Environment) (dual : Bool) (n : ℕ)
    (x : LinkIntertwining.NatOrdered (n + 1)) :
    0 < actualHarmonic E.rates E.halfLine dual n x := by
  cases dual
  · exact (RecursiveHarmonic.positive E.positive E.halfLine n).1
      (sourceOrdered E.rates E.halfLine x)
  · exact (RecursiveHarmonic.positive E.positive E.halfLine n).2
      (sourceOrdered E.rates E.halfLine x)

/-- The discrete h identity is proved from the finite generator identity and
finite Dirac support, before constructing a transformed path. -/
theorem natRawStep_h_hasSum (E : Environment) (dual : Bool) (n : ℕ)
    (x : LinkIntertwining.NatOrdered (n + 1)) :
    HasSum (fun y => natRawStep E dual n x y * actualHarmonic E.rates E.halfLine dual n y)
      (actualHarmonic E.rates E.halfLine dual n x) := by
  let h := actualHarmonic E.rates E.halfLine dual n
  let b := fun i : Fin (n + 1) => (activeRates E.rates dual).birth (x.val i)
  let d := fun i : Fin (n + 1) => (activeRates E.rates dual).death (x.val i)
  let H := chamberExtension h
  let D := fun i : Fin (n + 1) => if x.val i = 0 then 0 else H (downRow x.val i)
  let g := fun i : Fin (n + 1) =>
    b i * (H (upRow x.val i) - h x) + d i * (D i - h x)
  have hg : ∑ i : Fin (n + 1), g i = 0 := by
    simpa only [PolynomialEigenfunction.killedGenerator, PolynomialEigenfunction.generator,
      chamberExtension_apply, h, b, d, H, D, g] using
      actualHarmonic_killedGenerator_zero E.positive E.halfLine dual n x
  have hi (i : Fin (n + 1)) :
      HasSum (fun y : LinkIntertwining.NatOrdered (n + 1) =>
        ((b i / E.clock) * DetStructures.delta (upRow x.val i) y.val +
          (d i / E.clock) * (if x.val i = 0 then 0 else DetStructures.delta (downRow x.val i) y.val) +
          (1 - (b i + d i) / E.clock) * DetStructures.delta x.val y.val) * h y)
        ((b i / E.clock) * H (upRow x.val i) + (d i / E.clock) * D i +
          (1 - (b i + d i) / E.clock) * h x) := by
    have hd : HasSum (fun y : LinkIntertwining.NatOrdered (n + 1) =>
        (if x.val i = 0 then 0 else DetStructures.delta (downRow x.val i) y.val) * h y) (D i) := by
      by_cases hx : x.val i = 0
      · simp only [hx, ite_true, zero_mul, D]
        exact hasSum_zero
      · simpa only [hx, ite_false, D] using rowDelta_hasSum (downRow x.val i) h
    have hx : HasSum (fun y : LinkIntertwining.NatOrdered (n + 1) =>
        DetStructures.delta x.val y.val * h y) (h x) := by
      simpa only [chamberExtension_apply] using rowDelta_hasSum x.val h
    have hu := rowDelta_hasSum (upRow x.val i) h
    convert (((hu.mul_left (b i / E.clock)).add (hd.mul_left (d i / E.clock))).add
      (hx.mul_left (1 - (b i + d i) / E.clock))) using 1
    funext y
    ring
  have hs := (hasSum_sum (s := Finset.univ) (fun i _ => hi i)).div_const (n + 1 : ℕ)
  have hm : (∑ i : Fin (n + 1),
      ((b i / E.clock) * H (upRow x.val i) + (d i / E.clock) * D i +
        (1 - (b i + d i) / E.clock) * h x)) / (n + 1 : ℕ) = h x := by
    have hl (i : Fin (n + 1)) :
        (b i / E.clock) * H (upRow x.val i) + (d i / E.clock) * D i +
          (1 - (b i + d i) / E.clock) * h x = h x + g i / E.clock := by
      dsimp [g]
      field_simp [E.clock_pos.ne']
      ring
    simp_rw [hl]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hg]
    simp only [zero_div, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ (h x) (by positivity)
  rw [hm] at hs
  convert hs using 1
  funext y
  dsimp [natRawStep, b, d, h]
  rw [div_mul_eq_mul_div, Finset.sum_mul]

/-- The actual h-transformed restricted asynchronous skeleton. -/
def natStep (E : Environment) (dual : Bool) (n : ℕ)
    (x y : LinkIntertwining.NatOrdered (n + 1)) : ℝ :=
  natRawStep E dual n x y * actualHarmonic E.rates E.halfLine dual n y /
    actualHarmonic E.rates E.halfLine dual n x

theorem natStep_countingProbability (E : Environment) (dual : Bool) (n : ℕ)
    (x : LinkIntertwining.NatOrdered (n + 1)) : DetStructures.CountingProbability (natStep E dual n x) := by
  have hs := (natRawStep_h_hasSum E dual n x).div_const
    (actualHarmonic E.rates E.halfLine dual n x)
  rw [div_self (actualHarmonic_pos E dual n x).ne'] at hs
  refine ⟨?_, hs.summable, hs.tsum_eq⟩
  intro y
  exact div_nonneg (mul_nonneg (natRawStep_nonneg E dual n x y)
    (actualHarmonic_pos E dual n y).le) (actualHarmonic_pos E dual n x).le

/-- Live optional-coordinate embedding of a natural row. -/
def liveRow {k : ℕ} (a : Fin k → ℕ) : Fin k → BoundedPaths.State := fun i => some (a i)

theorem liveRow_injective (k : ℕ) : Function.Injective (@liveRow k) := by
  intro a b h
  funext i
  exact Option.some.inj (congrFun h i)

theorem delta_liveRow {k : ℕ} (a b : Fin k → ℕ) :
    DetStructures.delta (liveRow a) (liveRow b) = DetStructures.delta a b := by
  simp only [DetStructures.delta, (liveRow_injective k).eq_iff]
  by_cases h : a = b <;> simp [h]

theorem up_liveRow {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    BoundedNoncolliding.up (liveRow a) i = liveRow (upRow a i) := by
  funext j
  by_cases hj : j = i <;> simp [BoundedNoncolliding.up, BoundedNoncolliding.replace,
    liveRow, upRow, hj]

theorem down_liveRow_delta {n : ℕ} (a b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    DetStructures.delta (BoundedNoncolliding.downRow (liveRow a) i) (liveRow b) =
      if a i = 0 then 0 else DetStructures.delta (downRow a i) b := by
  cases hi : a i with
  | zero =>
    have hn : BoundedNoncolliding.downRow (liveRow a) i ≠ liveRow b := by
      intro he
      have h := congrFun he i
      simp [BoundedNoncolliding.downRow, BoundedNoncolliding.replace, liveRow, hi, down] at h
    simp [DetStructures.delta, hn]
  | succ m =>
    have he : BoundedNoncolliding.downRow (liveRow a) i = liveRow (downRow a i) := by
      funext j
      by_cases hj : j = i <;> simp [BoundedNoncolliding.downRow, BoundedNoncolliding.replace,
        liveRow, hi, down, downRow, hj]
    rw [he, delta_liveRow, ite_eq_right (by omega)]

/-- The finite row formula is exactly the existing asynchronous holding matrix
restricted to live strict endpoints. -/
theorem natRawStep_eq_holding (E : Environment) (dual : Bool) (n : ℕ)
    (x y : LinkIntertwining.NatOrdered (n + 1)) :
    natRawStep E dual n x y = BoundedNoncolliding.holding E dual (liveRow x.val) (liveRow y.val) := by
  unfold natRawStep BoundedNoncolliding.holding
  simp only [liveRow, birthRate_eq_active, deathRate_eq_active]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [up_liveRow, delta_liveRow, down_liveRow_delta, delta_liveRow]

/-- Natural strict rows and the actual safe optional-coordinate rows are equivalent. -/
def safeOfNat {n : ℕ} (x : LinkIntertwining.NatOrdered (n + 1)) : BoundedNoncolliding.Chamber n :=
  ⟨liveRow x.val, ⟨x.val, x.property, rfl⟩⟩

theorem safeOfNat_bijective (n : ℕ) : Function.Bijective (@safeOfNat n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact liveRow_injective (n + 1) (congrArg Subtype.val h)
  · intro y
    obtain ⟨a, ha, he⟩ := y.property
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    exact he.symm

def safeNatEquiv (n : ℕ) : LinkIntertwining.NatOrdered (n + 1) ≃ BoundedNoncolliding.Chamber n :=
  Equiv.ofBijective safeOfNat (safeOfNat_bijective n)

/-- The source chamber is the same state carrier as the existing safe row. -/
def sourceSafeEquiv (E : Environment) (n : ℕ) :
    KM.Chamber E.rates.lattice (n + 1) ≃ BoundedNoncolliding.Chamber n :=
  (sourceOrderedEquiv E.rates E.halfLine (n + 1)).symm.trans (safeNatEquiv n)

@[simp] theorem sourceSafeEquiv_val (E : Environment) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) :
    (sourceSafeEquiv E n x).val = BoundedKarlinMcGregor.sourceRow E x := rfl

/-- Literal restriction of the existing asynchronous holding matrix. -/
def rawStep (E : Environment) (dual : Bool) (n : ℕ)
    (x y : KM.Chamber E.rates.lattice (n + 1)) : ℝ :=
  BoundedNoncolliding.holding E dual (BoundedKarlinMcGregor.sourceRow E x)
    (BoundedKarlinMcGregor.sourceRow E y)

/-- Actual recursive normalization on the source chamber. -/
def harmonic (E : Environment) (dual : Bool) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) : ℝ :=
  actualHarmonic E.rates E.halfLine dual n (toNatOrdered E.rates E.halfLine x)

theorem harmonic_eq_recursive (E : Environment) (dual : Bool) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) :
    harmonic E dual n x = if dual then RecursiveHarmonic.dual E.rates E.halfLine n x
      else RecursiveHarmonic.original E.rates E.halfLine n x := by
  cases dual <;> simp [harmonic, actualHarmonic]

theorem harmonic_pos (E : Environment) (dual : Bool) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) : 0 < harmonic E dual n x :=
  actualHarmonic_pos E dual n (toNatOrdered E.rates E.halfLine x)

/-- Stochastic h-transform of the literal restricted holding matrix. -/
def step (E : Environment) (dual : Bool) (n : ℕ) :
    KM.Chamber E.rates.lattice (n + 1) → KM.Chamber E.rates.lattice (n + 1) → ℝ :=
  DoobTransform.scale (rawStep E dual n) (harmonic E dual n) (harmonic E dual n)

theorem step_sourceOrdered (E : Environment) (dual : Bool) (n : ℕ)
    (x y : LinkIntertwining.NatOrdered (n + 1)) :
    step E dual n (sourceOrdered E.rates E.halfLine x) (sourceOrdered E.rates E.halfLine y) =
      natStep E dual n x y := by
  change BoundedNoncolliding.holding E dual (liveRow x.val) (liveRow y.val) *
    harmonic E dual n (sourceOrdered E.rates E.halfLine y) /
      harmonic E dual n (sourceOrdered E.rates E.halfLine x) = _
  rw [← natRawStep_eq_holding E dual n x y]
  simp only [harmonic, toNatOrdered_sourceOrdered, natStep]

theorem step_countingProbability (E : Environment) (dual : Bool) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) : DetStructures.CountingProbability (step E dual n x) := by
  have hs : HasSum (step E dual n x) 1 := by
    apply (sourceOrderedEquiv E.rates E.halfLine (n + 1)).hasSum_iff.mp
    have hn := natStep_countingProbability E dual n (toNatOrdered E.rates E.halfLine x)
    have hh : HasSum (natStep E dual n (toNatOrdered E.rates E.halfLine x)) 1 :=
      hn.2.2 ▸ hn.2.1.hasSum
    convert hh using 1
    funext y
    change step E dual n x (sourceOrdered E.rates E.halfLine y) = _
    have hz := step_sourceOrdered E dual n (toNatOrdered E.rates E.halfLine x) y
    simpa only [sourceOrdered_toNatOrdered] using hz
  refine ⟨?_, hs.summable, hs.tsum_eq⟩
  intro y
  exact DoobTransform.scale_nonneg _ _ _
    (fun a b => BoundedNoncolliding.holding_nonneg E dual _ _)
    (harmonic_pos E dual n) (harmonic_pos E dual n) x y


/-- Literal countable powers are invariant under the source/safe-row labeling. -/
theorem raw_matrixPower_eq_safe (E : Environment) (dual : Bool) (n m : ℕ)
    (x y : KM.Chamber E.rates.lattice (n + 1)) :
    DetStructures.matrixPower (rawStep E dual n) m x y =
      DetStructures.matrixPower
        (fun a b : BoundedNoncolliding.Chamber n => BoundedNoncolliding.holding E dual a.val b.val)
        m (sourceSafeEquiv E n x) (sourceSafeEquiv E n y) := by
  exact (FiniteBoxComparison.matrixPower_equiv
    (fun a b : BoundedNoncolliding.Chamber n => BoundedNoncolliding.holding E dual a.val b.val)
    (sourceSafeEquiv E n) m x y).symm

theorem rawPoisson_eq_killedKernel (E : Environment) (dual : Bool) (n : ℕ) (t : ℝ)
    (x y : KM.Chamber E.rates.lattice (n + 1)) :
    DetStructures.poissonEvolution (BoundedNoncolliding.jointClock E n) (rawStep E dual n) t x y =
      BoundedNoncolliding.killedKernel E dual n t (sourceSafeEquiv E n x) (sourceSafeEquiv E n y) := by
  unfold DetStructures.poissonEvolution BoundedNoncolliding.killedKernel
  congr 1
  apply tsum_congr
  intro m
  rw [raw_matrixPower_eq_safe]

/-- The restricted Poisson kernel is the actual KM determinant, using the
already proved all-real-times survival identity. -/
theorem rawPoisson_eq_kmDet (E : Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (n + 1)) :
    DetStructures.poissonEvolution (BoundedNoncolliding.jointClock E n) (rawStep E dual n) t x y =
      kmDet E.rates dual t x y := by
  rw [rawPoisson_eq_killedKernel,
    ← BoundedNoncolliding.pathLaw_survival E dual n t ht]
  change (BoundedNoncolliding.pathLaw E dual (BoundedKarlinMcGregor.sourceRow E x)
    (DetStructures.Path.JointEvent BoundedNoncolliding.Safe t
      (BoundedKarlinMcGregor.sourceRow E y))).toReal = _
  rw [BoundedKarlinMcGregor.pathLaw_survival_eq_kmDet E dual n t ht,
    ENNReal.toReal_ofReal (LinkIntertwining.bounded_kmDet_nonneg E dual (n + 1) t ht x y)]

/-- Positive diagonal conjugation telescopes in every literal countable power. -/
theorem matrixPower_scale {α : Type*} (p : α → α → ℝ) (h : α → ℝ)
    (hh : ∀ x, h x ≠ 0) (m : ℕ) (x y : α) :
    DetStructures.matrixPower (DoobTransform.scale p h h) m x y =
      DoobTransform.scale (DetStructures.matrixPower p m) h h x y := by
  induction m generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst y
      simp [DetStructures.matrixPower, DoobTransform.scale, DetStructures.delta, hh x]
    · simp [DetStructures.matrixPower, DoobTransform.scale, DetStructures.delta, hxy]
  | succ m ih =>
    simp only [DetStructures.matrixPower, ih]
    simp_rw [DoobTransform.scale_product p (DetStructures.matrixPower p m) h h h hh hh]
    rw [tsum_mul_right]
    simp only [DoobTransform.scale, mul_div_assoc]

/-- The same telescoping identity holds for the actual Poisson series. -/
theorem poisson_scale {α : Type*} (p : α → α → ℝ) (h : α → ℝ)
    (hh : ∀ x, h x ≠ 0) (c t : ℝ) (x y : α) :
    DetStructures.poissonEvolution c (DoobTransform.scale p h h) t x y =
      DoobTransform.scale (DetStructures.poissonEvolution c p t) h h x y := by
  unfold DetStructures.poissonEvolution
  simp only [matrixPower_scale p h hh, DoobTransform.scale]
  have he (m : ℕ) : (c * t) ^ m / (m.factorial : ℝ) *
      (DetStructures.matrixPower p m x y * h y / h x) =
      ((c * t) ^ m / (m.factorial : ℝ) * DetStructures.matrixPower p m x y) * (h y / h x) := by ring
  simp_rw [he]
  rw [tsum_mul_right]
  ring

/-- The already constructed actual Doob semigroup in either parity. -/
def doobKernel (E : Environment) (dual : Bool) (n : ℕ) :
    ℝ → KM.Chamber E.rates.lattice (n + 1) → KM.Chamber E.rates.lattice (n + 1) → ℝ :=
  if dual then DoobTransform.dual E.rates E.halfLine n
  else DoobTransform.original E.rates E.halfLine n

/-- The stochastic skeleton's Poisson kernel equals the actual Doob kernel. -/
theorem poisson_eq_doobKernel (E : Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : KM.Chamber E.rates.lattice (n + 1)) :
    DetStructures.poissonEvolution (BoundedNoncolliding.jointClock E n) (step E dual n) t x y =
      doobKernel E dual n t x y := by
  rw [step, poisson_scale _ _ (fun z => (harmonic_pos E dual n z).ne'),
    DoobTransform.scale, rawPoisson_eq_kmDet E dual n t ht,
    harmonic_eq_recursive, harmonic_eq_recursive]
  cases dual <;> rfl


/-- Samples consist of an actual exponential renewal clock and an infinite
trajectory in the source strict chamber. -/
abbrev Sample (E : Environment) (n : ℕ) :=
  DetStructures.Path.Sample (KM.Chamber E.rates.lattice (n + 1))

/-- Actual h-transformed noncolliding path law. Its stochastic holding rows
were proved from finite-generator harmonicity above. -/
def pathLaw (E : Environment) (dual : Bool) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) : Measure (Sample E n) :=
  DetStructures.Path.pathMeasure (BoundedNoncolliding.jointClock E n) (step E dual n)
    (step_countingProbability E dual n) x

instance pathLaw_probability (E : Environment) (dual : Bool) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) : IsProbabilityMeasure (pathLaw E dual n x) :=
  DetStructures.Path.pathMeasure_probability (BoundedNoncolliding.jointClock_pos E n) _ _ _

/-- The actual real-time source chamber-valued process. -/
def process {E : Environment} {n : ℕ} (t : ℝ) (ω : Sample E n) :
    KM.Chamber E.rates.lattice (n + 1) := DetStructures.Path.timeState t ω

theorem process_measurable (E : Environment) (n : ℕ) (t : ℝ) :
    Measurable (process (E := E) (n := n) t) :=
  DetStructures.Path.measurable_timeState t

theorem process_cadlag {E : Environment} {n : ℕ} (ω : Sample E n) :
    IsCadlag (fun t : ℝ => process t ω) := DetStructures.Path.timeState_isCadlag ω

/-- Collisions are absent at every real time by the actual chamber-valued
construction, including exceptional clock samples. -/
theorem process_strictMono {E : Environment} {n : ℕ} (ω : Sample E n) (t : ℝ) :
    StrictMono (process t ω).val := (process t ω).property

theorem process_nonneg {E : Environment} {n : ℕ} (ω : Sample E n) (t : ℝ)
    (i : Fin (n + 1)) : 0 ≤ ((process t ω).val i).val :=
  HalfLineChambers.site_nonneg E.rates E.halfLine _

/-- Full finite-dimensional distributions of the actual constructed paths,
identified with the already proved Doob semigroup at every observation edge. -/
theorem pathLaw_fdd (E : Environment) (dual : Bool) (n : ℕ)
    (x : KM.Chamber E.rates.lattice (n + 1)) {m : ℕ}
    (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m + 1) → KM.Chamber E.rates.lattice (n + 1)) :
    pathLaw E dual n x {ω | (fun j => process (times j) ω) = a} =
      ENNReal.ofReal (DetStructures.fdd (doobKernel E dual n) (DetStructures.delta x)
        (fun j => (times j : ℝ)) a) := by
  have h := DetStructures.Path.pathMeasure_fdd (BoundedNoncolliding.jointClock_pos E n)
    (step E dual n) (step_countingProbability E dual n) x times hmono a
  change pathLaw E dual n x {ω | (fun j => process (times j) ω) = a} = _ at h
  rw [h]
  congr 1
  rw [DetStructures.Path.fdd_delta, DetStructures.Path.fdd_delta,
    poisson_eq_doobKernel E dual n (times 0) (times 0).coe_nonneg]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact poisson_eq_doobKernel E dual n _ (sub_nonneg.mpr (hmono j.castSucc_le_succ)) _ _

/-- The one-time law is the actual Doob transition row. -/
theorem pathLaw_endpoint (E : Environment) (dual : Bool) (n : ℕ)
    (x y : KM.Chamber E.rates.lattice (n + 1)) (t : ℝ≥0) :
    pathLaw E dual n x {ω | process t ω = y} = ENNReal.ofReal (doobKernel E dual n t x y) := by
  have h := pathLaw_fdd E dual n x (fun _ : Fin 1 => t) monotone_const (fun _ => y)
  simpa only [funext_iff, Nat.zero_add, Fin.forall_fin_one, DetStructures.Path.fdd_delta,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h


end KM.DoobPaths
