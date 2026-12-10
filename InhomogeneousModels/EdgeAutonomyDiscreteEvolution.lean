module

public import InhomogeneousModels.EdgeAutonomyDiscrete
public import InhomogeneousModels.MixedPackedLawFinite

/-! Honest arbitrary-start edge kernels and their exact mixed-schedule
projections. These results precede, and do not assume, determinant links. -/
@[expose] public section
open Set
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels

def reverseBoundary {N : ℕ} (x : Fin N → ℕ) (i : Fin N) : ℕ :=
  x ⟨N-1-i.val,by have := i.isLt; omega⟩

@[simp] theorem reverseBoundary_reverse {N : ℕ} (x : Fin N → ℕ) :
    reverseBoundary (reverseBoundary x) = x := by
  funext i
  unfold reverseBoundary
  congr 1
  apply Fin.ext
  change N-1-(N-1-i.val) = i.val
  have := i.isLt
  omega

@[simp] theorem rawBoundary_right {N : ℕ} (x : Array N) :
    rawBoundary .right x.val = rightEdge x := rfl

@[simp] theorem reverseBoundary_left {N : ℕ} (x : Array N) :
    reverseBoundary (rawBoundary .left x.val) = leftEdge x := rfl

theorem rawBoundary_left {N : ℕ} (x : Array N) :
    rawBoundary .left x.val = reverseBoundary (leftEdge x) := by
  rw [← reverseBoundary_left,reverseBoundary_reverse]

/-- The literal sequential right-edge one-step law. -/
def rightEdgeStep (a : Rates) (step : DiscreteStep) {N : ℕ} (x y : W N) : ℝ :=
  boundaryTransition a step .right N x.val y.val
/-- The literal left-edge one-step law, in source longest-row-first order. -/
def leftEdgeStep (a : Rates) (step : DiscreteStep) {N : ℕ} (x y : WeakW N) : ℝ :=
  boundaryTransition a step .left N (reverseBoundary x.val) (reverseBoundary y.val)

/-- Exact right-edge fibre identity for the original one-step array mass. -/
theorem arrayMass_right_lumping (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x : Array N) (y : W N) :
    DetStructures.countingPushforward rightEdgeState (step.arrayMass a x) y =
      rightEdgeStep a step (rightEdgeState x) y := by
  have hs := arrayMass_boundary_hasSum a step hstep .right x y.val
  have he : DetStructures.countingPushforward rightEdgeState (step.arrayMass a x) y =
      ∑' z : Array N, if rawBoundary .right z.val = y.val then step.arrayMass a x z else 0 := by
    unfold DetStructures.countingPushforward
    apply tsum_congr
    intro z
    have hi : rightEdgeState z = y ↔ rawBoundary .right z.val = y.val := Subtype.ext_iff
    by_cases hz : rawBoundary .right z.val = y.val <;> simp [hi,hz]
  exact he.trans hs.tsum_eq

/-- Exact reversed left-edge fibre identity, retaining the old geometric cap. -/
theorem arrayMass_left_lumping (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x : Array N) (y : WeakW N) :
    DetStructures.countingPushforward leftEdgeState (step.arrayMass a x) y =
      leftEdgeStep a step (leftEdgeState x) y := by
  have hs := arrayMass_boundary_hasSum a step hstep .left x (reverseBoundary y.val)
  have he : DetStructures.countingPushforward leftEdgeState (step.arrayMass a x) y =
      ∑' z : Array N, if rawBoundary .left z.val = reverseBoundary y.val then step.arrayMass a x z else 0 := by
    unfold DetStructures.countingPushforward
    apply tsum_congr
    intro z
    have hi : leftEdgeState z = y ↔ rawBoundary .left z.val = reverseBoundary y.val := by
      rw [Subtype.ext_iff,rawBoundary_left]
      constructor
      · intro h
        change leftEdge z = y.val at h
        rw [h]
      · intro h
        have he := congrArg reverseBoundary h
        change leftEdge z = y.val
        simpa only [reverseBoundary_reverse] using he
    by_cases hz : rawBoundary .left z.val = reverseBoundary y.val <;> simp [hi,hz]
  exact he.trans (by simpa only [rawBoundary_left,leftEdgeStep,leftEdgeState] using hs.tsum_eq)

/-- The actual array step is a nonnegative normalized counting law. -/
theorem edgeAutonomy_arrayMass_countingProbability (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x : Array N) :
    DetStructures.CountingProbability (step.arrayMass a x) :=
  ⟨fun y => step.arrayMass_nonneg a hstep x y,
    (step.arrayMass_hasSum a hstep x).summable,(step.arrayMass_hasSum a hstep x).tsum_eq⟩

theorem rightEdgeStep_countingProbability (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x : W N) :
    DetStructures.CountingProbability (rightEdgeStep a step x) := by
  have hp := DetStructures.countingPushforward_countingProbability rightEdgeState
    (edgeAutonomy_arrayMass_countingProbability a step hstep (rightEdgeLift x))
  have he : DetStructures.countingPushforward rightEdgeState
      (step.arrayMass a (rightEdgeLift x)) = rightEdgeStep a step x := by
    funext y
    simpa only [rightEdgeState_lift] using arrayMass_right_lumping a step hstep (rightEdgeLift x) y
  rw [he] at hp
  exact hp

theorem leftEdgeStep_countingProbability (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x : WeakW N) :
    DetStructures.CountingProbability (leftEdgeStep a step x) := by
  have hp := DetStructures.countingPushforward_countingProbability leftEdgeState
    (edgeAutonomy_arrayMass_countingProbability a step hstep (leftEdgeLift x))
  have he : DetStructures.countingPushforward leftEdgeState
      (step.arrayMass a (leftEdgeLift x)) = leftEdgeStep a step x := by
    funext y
    simpa only [leftEdgeState_lift] using arrayMass_left_lumping a step hstep (leftEdgeLift x) y
  rw [he] at hp
  exact hp

/-- Chronological composition of the autonomous right-edge steps. -/
def rightEdgeAdvance (a : Rates) (steps : ℕ → DiscreteStep) {N : ℕ} (s : ℕ) :
    ℕ → W N → W N → ℝ
  | 0 => delta
  | k+1 => compose (rightEdgeAdvance a steps s k) (rightEdgeStep a (steps (s+k)))
/-- Chronological composition of the autonomous left-edge steps. -/
def leftEdgeAdvance (a : Rates) (steps : ℕ → DiscreteStep) {N : ℕ} (s : ℕ) :
    ℕ → WeakW N → WeakW N → ℝ
  | 0 => delta
  | k+1 => compose (leftEdgeAdvance a steps s k) (leftEdgeStep a (steps (s+k)))

def rightEdgeDiscrete (a : Rates) (steps : ℕ → DiscreteStep) {N : ℕ} (s t : ℕ) : W N → W N → ℝ :=
  rightEdgeAdvance a steps s (t-s)
def leftEdgeDiscrete (a : Rates) (steps : ℕ → DiscreteStep) {N : ℕ} (s t : ℕ) : WeakW N → WeakW N → ℝ :=
  leftEdgeAdvance a steps s (t-s)

private theorem compose_countingProbability {S : Type*} (p q : S → S → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (hq : ∀ x, DetStructures.CountingProbability (q x)) (x : S) :
    DetStructures.CountingProbability (compose p q x) :=
  DetStructures.countingProbability_mixture (hp x) hq

theorem edgeAutonomy_arrayAdvance_countingProbability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s k : ℕ) (x : Array N) :
    DetStructures.CountingProbability (arrayAdvance a steps s k x) := by
  induction k generalizing x with
  | zero =>
    simpa only [arrayAdvance,MixedPackedLaw.receiving_delta_eq] using DetStructures.delta_countingProbability x
  | succ k ih =>
    exact compose_countingProbability _ _ ih
      (edgeAutonomy_arrayMass_countingProbability a _ (hsteps _)) x

theorem rightEdgeAdvance_countingProbability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s k : ℕ) (x : W N) :
    DetStructures.CountingProbability (rightEdgeAdvance a steps s k x) := by
  induction k generalizing x with
  | zero =>
    simpa only [rightEdgeAdvance,MixedPackedLaw.receiving_delta_eq] using DetStructures.delta_countingProbability x
  | succ k ih =>
    exact compose_countingProbability _ _ ih
      (rightEdgeStep_countingProbability a _ (hsteps _)) x

theorem leftEdgeAdvance_countingProbability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s k : ℕ) (x : WeakW N) :
    DetStructures.CountingProbability (leftEdgeAdvance a steps s k x) := by
  induction k generalizing x with
  | zero =>
    simpa only [leftEdgeAdvance,MixedPackedLaw.receiving_delta_eq] using DetStructures.delta_countingProbability x
  | succ k ih =>
    exact compose_countingProbability _ _ ih
      (leftEdgeStep_countingProbability a _ (hsteps _)) x

/-- Every finite mixed schedule projects to its literal right-edge schedule. -/
theorem arrayAdvance_right_lumping (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s k : ℕ) (x : Array N) (y : W N) :
    DetStructures.countingPushforward rightEdgeState (arrayAdvance a steps s k x) y =
      rightEdgeAdvance a steps s k (rightEdgeState x) y := by
  induction k generalizing x y with
  | zero =>
    simpa only [arrayAdvance,rightEdgeAdvance,MixedPackedLaw.receiving_delta_eq] using
      DetStructures.countingPushforward_delta rightEdgeState x y
  | succ k ih =>
    exact MixedPackedLaw.compose_lumping rightEdgeState _ _ _ _
      (edgeAutonomy_arrayAdvance_countingProbability a steps hsteps s k)
      (edgeAutonomy_arrayMass_countingProbability a _ (hsteps _))
      (rightEdgeStep_countingProbability a _ (hsteps _)) ih
      (arrayMass_right_lumping a _ (hsteps _)) x y

/-- Every finite mixed schedule projects to its literal left-edge schedule. -/
theorem arrayAdvance_left_lumping (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s k : ℕ) (x : Array N) (y : WeakW N) :
    DetStructures.countingPushforward leftEdgeState (arrayAdvance a steps s k x) y =
      leftEdgeAdvance a steps s k (leftEdgeState x) y := by
  induction k generalizing x y with
  | zero =>
    simpa only [arrayAdvance,leftEdgeAdvance,MixedPackedLaw.receiving_delta_eq] using
      DetStructures.countingPushforward_delta leftEdgeState x y
  | succ k ih =>
    exact MixedPackedLaw.compose_lumping leftEdgeState _ _ _ _
      (edgeAutonomy_arrayAdvance_countingProbability a steps hsteps s k)
      (edgeAutonomy_arrayMass_countingProbability a _ (hsteps _))
      (leftEdgeStep_countingProbability a _ (hsteps _)) ih
      (arrayMass_left_lumping a _ (hsteps _)) x y

theorem arrayDiscrete_right_lumping (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x : Array N) (y : W N) :
    DetStructures.countingPushforward rightEdgeState (arrayDiscrete a steps s t x) y =
      rightEdgeDiscrete a steps s t (rightEdgeState x) y :=
  arrayAdvance_right_lumping a steps hsteps s (t-s) x y

theorem arrayDiscrete_left_lumping (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x : Array N) (y : WeakW N) :
    DetStructures.countingPushforward leftEdgeState (arrayDiscrete a steps s t x) y =
      leftEdgeDiscrete a steps s t (leftEdgeState x) y :=
  arrayAdvance_left_lumping a steps hsteps s (t-s) x y

/-- The typed right-edge pushforward is the original source edge fibre. -/
theorem edgeMarginal_rightState {N : ℕ} (w : Array N → ℝ) (y : W N) :
    edgeMarginal rightEdge w y.val = DetStructures.countingPushforward rightEdgeState w y := by
  unfold edgeMarginal DetStructures.countingPushforward
  apply tsum_congr
  intro z
  have hi : rightEdgeState z = y ↔ rightEdge z = y.val := Subtype.ext_iff
  simp only [hi]

/-- The typed left-edge pushforward retains longest-row-first order. -/
theorem edgeMarginal_leftState {N : ℕ} (w : Array N → ℝ) (y : WeakW N) :
    edgeMarginal leftEdge w y.val = DetStructures.countingPushforward leftEdgeState w y := by
  unfold edgeMarginal DetStructures.countingPushforward
  apply tsum_congr
  intro z
  have hi : leftEdgeState z = y ↔ leftEdge z = y.val := Subtype.ext_iff
  simp only [hi]

theorem arrayMass_right_edgeMarginal (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x : Array N) (y : W N) :
    edgeMarginal rightEdge (step.arrayMass a x) y.val = rightEdgeStep a step (rightEdgeState x) y :=
  (edgeMarginal_rightState _ y).trans (arrayMass_right_lumping a step hstep x y)

theorem arrayMass_left_edgeMarginal (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x : Array N) (y : WeakW N) :
    edgeMarginal leftEdge (step.arrayMass a x) y.val = leftEdgeStep a step (leftEdgeState x) y :=
  (edgeMarginal_leftState _ y).trans (arrayMass_left_lumping a step hstep x y)

/-- Arbitrary-start one-step right-edge autonomy for either literal update. -/
theorem arrayMass_right_autonomous (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x x' : Array N)
    (he : rightEdge x = rightEdge x') (y : W N) :
    edgeMarginal rightEdge (step.arrayMass a x) y.val =
      edgeMarginal rightEdge (step.arrayMass a x') y.val := by
  rw [arrayMass_right_edgeMarginal a step hstep,arrayMass_right_edgeMarginal a step hstep]
  exact congrArg (fun z => rightEdgeStep a step z y) (Subtype.ext he)

/-- Arbitrary-start one-step left-edge autonomy for either literal update. -/
theorem arrayMass_left_autonomous (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) {N : ℕ} (x x' : Array N)
    (he : leftEdge x = leftEdge x') (y : WeakW N) :
    edgeMarginal leftEdge (step.arrayMass a x) y.val =
      edgeMarginal leftEdge (step.arrayMass a x') y.val := by
  rw [arrayMass_left_edgeMarginal a step hstep,arrayMass_left_edgeMarginal a step hstep]
  exact congrArg (fun z => leftEdgeStep a step z y) (Subtype.ext he)

theorem rightEdgeDiscrete_countingProbability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x : W N) :
    DetStructures.CountingProbability (rightEdgeDiscrete a steps s t x) :=
  rightEdgeAdvance_countingProbability a steps hsteps s (t-s) x

theorem leftEdgeDiscrete_countingProbability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x : WeakW N) :
    DetStructures.CountingProbability (leftEdgeDiscrete a steps s t x) :=
  leftEdgeAdvance_countingProbability a steps hsteps s (t-s) x

/-- The original mixed-discrete array marginal on any time interval. -/
theorem arrayDiscrete_right_edgeMarginal (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x : Array N) (y : W N) :
    edgeMarginal rightEdge (arrayDiscrete a steps s t x) y.val =
      rightEdgeDiscrete a steps s t (rightEdgeState x) y :=
  (edgeMarginal_rightState _ y).trans (arrayDiscrete_right_lumping a steps hsteps s t x y)

theorem arrayDiscrete_left_edgeMarginal (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x : Array N) (y : WeakW N) :
    edgeMarginal leftEdge (arrayDiscrete a steps s t x) y.val =
      leftEdgeDiscrete a steps s t (leftEdgeState x) y :=
  (edgeMarginal_leftState _ y).trans (arrayDiscrete_left_lumping a steps hsteps s t x y)

/-- The actual mixed-discrete right-edge marginal depends only on the
original right edge, for arbitrary legal starts and arbitrary intervals. -/
theorem arrayDiscrete_right_autonomous (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x x' : Array N)
    (he : rightEdge x = rightEdge x') (y : W N) :
    edgeMarginal rightEdge (arrayDiscrete a steps s t x) y.val =
      edgeMarginal rightEdge (arrayDiscrete a steps s t x') y.val := by
  rw [arrayDiscrete_right_edgeMarginal a steps hsteps,arrayDiscrete_right_edgeMarginal a steps hsteps]
  exact congrArg (fun z => rightEdgeDiscrete a steps s t z y) (Subtype.ext he)

/-- The analogous arbitrary-start left-edge autonomy in the source's order. -/
theorem arrayDiscrete_left_autonomous (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ i, (steps i).admissible a) {N : ℕ} (s t : ℕ) (x x' : Array N)
    (he : leftEdge x = leftEdge x') (y : WeakW N) :
    edgeMarginal leftEdge (arrayDiscrete a steps s t x) y.val =
      edgeMarginal leftEdge (arrayDiscrete a steps s t x') y.val := by
  rw [arrayDiscrete_left_edgeMarginal a steps hsteps,arrayDiscrete_left_edgeMarginal a steps hsteps]
  exact congrArg (fun z => leftEdgeDiscrete a steps s t z y) (Subtype.ext he)

end InhomogeneousModels
