module

public import InhomogeneousModels.EdgeAutonomyContinuousGeometry
public import InhomogeneousModels.MixedPackedLawFinite
public import DetStructures.Uniformization.Lumping

/-! Arbitrary-start autonomy of the literal continuous push-block array law.
The boundary kernels are honest pushforwards, without determinant formulas. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels

                                                                        
theorem arrayClock_pos (a : Rates) (N : ℕ) : 0 < arrayClock a N :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem arrayHolding_attempts (a : Rates) {N : ℕ} (x y : Array N) :
    arrayHolding a x y =
      (1 - ∑ q : Slot N, a.atSite (x.val q.1 q.2) / arrayClock a N) * delta x y +
      ∑ q : Slot N, a.atSite (x.val q.1 q.2) / arrayClock a N * delta (birthArray x q) y := by
  unfold arrayHolding
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  simp only [delta,birthArray,Subtype.ext_iff]

private theorem projected_delta_hasSum {S T : Type*}
    (π : S → T) (x : S) (y : T) :
    HasSum (fun z : S => if π z = y then (delta x z : ℝ) else 0) (delta (π x) y) := by
  have hs := hasSum_ite_eq x (delta (π x) y : ℝ)
  apply hs.congr_fun
  intro z
  by_cases hz : z = x
  · subst z; simp [delta]
  · simp [delta,hz,Ne.symm hz]

/-- A genuine finite-support projected row, expressed as clock increments.
Interior attempts cancel against their corresponding null moves. -/
theorem arrayHolding_projection_hasSum {T : Type*}
    (a : Rates) {N : ℕ} (π : Array N → T) (x : Array N) (y : T) :
    HasSum (fun z : Array N => if π z = y then arrayHolding a x z else 0)
      ((delta (π x) y : ℝ) + ∑ q : Slot N,
        a.atSite (x.val q.1 q.2) / arrayClock a N *
          (delta (π (birthArray x q)) y - delta (π x) y)) := by
  have hs := ((projected_delta_hasSum π x y).mul_left
    (1 - ∑ q : Slot N, a.atSite (x.val q.1 q.2) / arrayClock a N)).add
      (hasSum_sum (s := Finset.univ) (fun q _ =>
        (projected_delta_hasSum π (birthArray x q) y).mul_left
          (a.atSite (x.val q.1 q.2) / arrayClock a N)))
  convert hs using 1
  · funext z
    by_cases hz : π z = y <;> simp [hz,arrayHolding_attempts,MixedPackedLaw.receiving_delta_eq]
  · simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring

/-- Nonnegative, normalized one-attempt rows of the actual array clock. -/
theorem arrayHolding_countingProbability (a : Rates) {N : ℕ} (x : Array N) :
    DetStructures.CountingProbability (arrayHolding a x) := by
  have hc := arrayClock_pos a N
  have hr (q : Slot N) : 0 ≤ a.atSite (x.val q.1 q.2) / arrayClock a N :=
    div_nonneg (a.atSite_pos _).le hc.le
  have hle : (∑ q : Slot N, a.atSite (x.val q.1 q.2) / arrayClock a N) ≤ 1 := by
    rw [← Finset.sum_div]
    apply (div_le_one hc).2
    calc
      (∑ q : Slot N, a.atSite (x.val q.1 q.2)) ≤ ∑ _q : Slot N, a.upper :=
        Finset.sum_le_sum (fun q _ => a.le_upper _)
      _ = (Fintype.card (Slot N) : ℝ) * a.upper := by simp
      _ ≤ arrayClock a N := le_max_right _ _
  have hd (z : Array N) : HasSum (fun y : Array N => (delta z y : ℝ)) 1 := by
    simpa only [delta,eq_comm] using hasSum_ite_eq z (1 : ℝ)
  have hs := ((hd x).mul_left
    (1 - ∑ q : Slot N, a.atSite (x.val q.1 q.2) / arrayClock a N)).add
      (hasSum_sum (s := Finset.univ) (fun q _ =>
        (hd (birthArray x q)).mul_left (a.atSite (x.val q.1 q.2) / arrayClock a N)))
  have hs' : HasSum (arrayHolding a x) 1 := by
    convert hs using 1
    · funext y; exact arrayHolding_attempts a x y
    · simp
  refine ⟨?_,hs'.summable,hs'.tsum_eq⟩
  intro y
  rw [arrayHolding_attempts]
  apply add_nonneg
  · exact mul_nonneg (sub_nonneg.mpr hle) (by unfold delta; split_ifs <;> norm_num)
  · exact Finset.sum_nonneg (fun q _ => mul_nonneg (hr q) (by unfold delta; split_ifs <;> norm_num))

/-- The projected one-attempt law depends only on the original right edge. -/
theorem arrayHolding_right_autonomous (a : Rates) {N : ℕ} (x x' : Array N)
    (he : rightEdgeState x = rightEdgeState x') (y : W N) :
    DetStructures.countingPushforward rightEdgeState (arrayHolding a x) y =
      DetStructures.countingPushforward rightEdgeState (arrayHolding a x') y := by
  unfold DetStructures.countingPushforward
  rw [(arrayHolding_projection_hasSum a rightEdgeState x y).tsum_eq,
    (arrayHolding_projection_hasSum a rightEdgeState x' y).tsum_eq,he]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q.2.val = q.1.val
  · have hq' : q.2 = Fin.last q.1.val := Fin.ext hq
    have hv := congrFun (congrArg Subtype.val he) q.1
    change x.val q.1 (Fin.last q.1.val) = x'.val q.1 (Fin.last q.1.val) at hv
    rw [hq',hv,birthArray_right_congr x x' he]
  · rw [birthArray_right_interior x q hq,birthArray_right_interior x' q hq,he]
    simp

/-- The projected one-attempt law depends only on the original left edge. -/
theorem arrayHolding_left_autonomous (a : Rates) {N : ℕ} (x x' : Array N)
    (he : leftEdgeState x = leftEdgeState x') (y : WeakW N) :
    DetStructures.countingPushforward leftEdgeState (arrayHolding a x) y =
      DetStructures.countingPushforward leftEdgeState (arrayHolding a x') y := by
  unfold DetStructures.countingPushforward
  rw [(arrayHolding_projection_hasSum a leftEdgeState x y).tsum_eq,
    (arrayHolding_projection_hasSum a leftEdgeState x' y).tsum_eq,he]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q.2.val = 0
  · have hq' : q.2 = 0 := Fin.ext hq
    rw [hq',leftEdgeState_column_eq x x' he,birthArray_left_congr x x' he]
  · rw [birthArray_left_interior x q hq,birthArray_left_interior x' q hq,he]
    simp

/-- Canonical right-edge holding kernel, realized by a legal lift. -/
def rightEdgeHolding (a : Rates) {N : ℕ} (x y : W N) : ℝ :=
  DetStructures.countingPushforward rightEdgeState (arrayHolding a (rightEdgeLift x)) y
/-- Canonical left-edge holding kernel, realized by a legal lift. -/
def leftEdgeHolding (a : Rates) {N : ℕ} (x y : WeakW N) : ℝ :=
  DetStructures.countingPushforward leftEdgeState (arrayHolding a (leftEdgeLift x)) y

theorem rightEdgeHolding_countingProbability (a : Rates) {N : ℕ} (x : W N) :
    DetStructures.CountingProbability (rightEdgeHolding a x) :=
  DetStructures.countingPushforward_countingProbability rightEdgeState (arrayHolding_countingProbability a _)
theorem leftEdgeHolding_countingProbability (a : Rates) {N : ℕ} (x : WeakW N) :
    DetStructures.CountingProbability (leftEdgeHolding a x) :=
  DetStructures.countingPushforward_countingProbability leftEdgeState (arrayHolding_countingProbability a _)

theorem arrayHolding_right_lumping (a : Rates) {N : ℕ} (x : Array N) (y : W N) :
    DetStructures.countingPushforward rightEdgeState (arrayHolding a x) y =
      rightEdgeHolding a (rightEdgeState x) y := by
  exact arrayHolding_right_autonomous a x (rightEdgeLift (rightEdgeState x))
    (rightEdgeState_lift _).symm y

theorem arrayHolding_left_lumping (a : Rates) {N : ℕ} (x : Array N) (y : WeakW N) :
    DetStructures.countingPushforward leftEdgeState (arrayHolding a x) y =
      leftEdgeHolding a (leftEdgeState x) y := by
  exact arrayHolding_left_autonomous a x (leftEdgeLift (leftEdgeState x))
    (leftEdgeState_lift _).symm y

                                                                   
                                                                      
theorem uniformized_eq_countingPoisson {S : Type*} [DecidableEq S]
    (p : S → S → ℝ) (c t : ℝ) :
    uniformized p c t = DetStructures.poissonEvolution c p t := by
  funext x y
  have hp (n : ℕ) (u v : S) :
      kernelPower p n u v = DetStructures.matrixPower p n u v := by
    induction n generalizing u with
    | zero =>
      by_cases h : u = v <;> simp [kernelPower,DetStructures.matrixPower,delta,DetStructures.delta,h]
    | succ n ih => simp only [kernelPower,compose,DetStructures.matrixPower,ih]
  rw [DetStructures.poissonEvolution_eq_tsum_weights]
  unfold uniformized
  apply tsum_congr
  intro n
  rw [hp]
  ring

/-- The autonomous right-edge pure-birth semigroup, with the same harmless
auxiliary clock as the full depth-N array. -/
def rightEdgeBirth (a : Rates) {N : ℕ} (t : ℝ) (x y : W N) : ℝ :=
  uniformized (rightEdgeHolding a) (arrayClock a N) t x y
/-- The autonomous left-edge pure-birth semigroup. -/
def leftEdgeBirth (a : Rates) {N : ℕ} (t : ℝ) (x y : WeakW N) : ℝ :=
  uniformized (leftEdgeHolding a) (arrayClock a N) t x y

theorem rightEdgeBirth_countingProbability (a : Rates) {N : ℕ} (t : ℝ)
    (ht : 0 ≤ t) (x : W N) : DetStructures.CountingProbability (rightEdgeBirth a t x) := by
  have hp := DetStructures.poissonEvolution_countingProbability
    (rightEdgeHolding_countingProbability a) (arrayClock a N) t
    (mul_nonneg (arrayClock_pos a N).le ht) x
  change DetStructures.CountingProbability (uniformized (rightEdgeHolding a) (arrayClock a N) t x)
  rw [uniformized_eq_countingPoisson]
  exact hp

theorem leftEdgeBirth_countingProbability (a : Rates) {N : ℕ} (t : ℝ)
    (ht : 0 ≤ t) (x : WeakW N) : DetStructures.CountingProbability (leftEdgeBirth a t x) := by
  have hp := DetStructures.poissonEvolution_countingProbability
    (leftEdgeHolding_countingProbability a) (arrayClock a N) t
    (mul_nonneg (arrayClock_pos a N).le ht) x
  change DetStructures.CountingProbability (uniformized (leftEdgeHolding a) (arrayClock a N) t x)
  rw [uniformized_eq_countingPoisson]
  exact hp

/-- Arbitrary-start right-edge autonomy of the actual continuous array law. -/
theorem arrayBirth_right_lumping (a : Rates) {N : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x : Array N) (y : W N) :
    DetStructures.countingPushforward rightEdgeState (arrayBirth a t x) y =
      rightEdgeBirth a t (rightEdgeState x) y := by
  have hp := DetStructures.poissonEvolution_lumping
    (arrayHolding_countingProbability a) (rightEdgeHolding_countingProbability a)
    rightEdgeState (arrayHolding_right_lumping a) (arrayClock a N) t
    (mul_nonneg (arrayClock_pos a N).le ht) x y
  change DetStructures.countingPushforward rightEdgeState
    (uniformized (arrayHolding a) (arrayClock a N) t x) y =
      uniformized (rightEdgeHolding a) (arrayClock a N) t (rightEdgeState x) y
  rw [uniformized_eq_countingPoisson,uniformized_eq_countingPoisson]
  exact hp

/-- Arbitrary-start left-edge autonomy of the actual continuous array law. -/
theorem arrayBirth_left_lumping (a : Rates) {N : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x : Array N) (y : WeakW N) :
    DetStructures.countingPushforward leftEdgeState (arrayBirth a t x) y =
      leftEdgeBirth a t (leftEdgeState x) y := by
  have hp := DetStructures.poissonEvolution_lumping
    (arrayHolding_countingProbability a) (leftEdgeHolding_countingProbability a)
    leftEdgeState (arrayHolding_left_lumping a) (arrayClock a N) t
    (mul_nonneg (arrayClock_pos a N).le ht) x y
  change DetStructures.countingPushforward leftEdgeState
    (uniformized (arrayHolding a) (arrayClock a N) t x) y =
      uniformized (leftEdgeHolding a) (arrayClock a N) t (leftEdgeState x) y
  rw [uniformized_eq_countingPoisson,uniformized_eq_countingPoisson]
  exact hp

/-- The source's literal right-edge marginal, in its original raw-coordinate notation. -/
theorem arrayBirth_right_edgeMarginal (a : Rates) {N : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x : Array N) (y : W N) :
    edgeMarginal rightEdge (arrayBirth a t x) y.val = rightEdgeBirth a t (rightEdgeState x) y := by
  rw [← arrayBirth_right_lumping a t ht x y]
  unfold edgeMarginal DetStructures.countingPushforward
  apply tsum_congr
  intro z
  have hi : rightEdgeState z = y ↔ rightEdge z = y.val := Subtype.ext_iff
  simp only [hi]

/-- The source's literal reversed left-edge marginal. -/
theorem arrayBirth_left_edgeMarginal (a : Rates) {N : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x : Array N) (y : WeakW N) :
    edgeMarginal leftEdge (arrayBirth a t x) y.val = leftEdgeBirth a t (leftEdgeState x) y := by
  rw [← arrayBirth_left_lumping a t ht x y]
  unfold edgeMarginal DetStructures.countingPushforward
  apply tsum_congr
  intro z
  have hi : leftEdgeState z = y ↔ leftEdge z = y.val := Subtype.ext_iff
  simp only [hi]

/-- Positive normalized continuous-time right-edge transition semigroup. -/
theorem rightEdgeBirth_stochasticSemigroup (a : Rates) (N : ℕ) :
    DetStructures.StochasticSemigroup (rightEdgeBirth a (N := N)) := by
  have h := DetStructures.poissonEvolution_stochasticSemigroup
    (rightEdgeHolding_countingProbability a (N := N)) (arrayClock a N) (arrayClock_pos a N).le
  have he : rightEdgeBirth a (N := N) =
      DetStructures.poissonEvolution (arrayClock a N) (rightEdgeHolding a) := by
    funext t
    exact uniformized_eq_countingPoisson _ _ _
  rw [he]
  exact h

/-- Positive normalized continuous-time left-edge transition semigroup. -/
theorem leftEdgeBirth_stochasticSemigroup (a : Rates) (N : ℕ) :
    DetStructures.StochasticSemigroup (leftEdgeBirth a (N := N)) := by
  have h := DetStructures.poissonEvolution_stochasticSemigroup
    (leftEdgeHolding_countingProbability a (N := N)) (arrayClock a N) (arrayClock_pos a N).le
  have he : leftEdgeBirth a (N := N) =
      DetStructures.poissonEvolution (arrayClock a N) (leftEdgeHolding a) := by
    funext t
    exact uniformized_eq_countingPoisson _ _ _
  rw [he]
  exact h

/-- Two arbitrary starts with identical right edges have identical actual
continuous edge marginals. No special initial law is imposed. -/
theorem arrayBirth_right_autonomous (a : Rates) {N : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x x' : Array N) (he : rightEdge x = rightEdge x') (y : W N) :
    edgeMarginal rightEdge (arrayBirth a t x) y.val =
      edgeMarginal rightEdge (arrayBirth a t x') y.val := by
  rw [arrayBirth_right_edgeMarginal a t ht,arrayBirth_right_edgeMarginal a t ht]
  exact congrArg (fun z => rightEdgeBirth a t z y) (Subtype.ext he)

/-- Two arbitrary starts with identical reversed left edges have identical
actual continuous edge marginals. -/
theorem arrayBirth_left_autonomous (a : Rates) {N : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x x' : Array N) (he : leftEdge x = leftEdge x') (y : WeakW N) :
    edgeMarginal leftEdge (arrayBirth a t x) y.val =
      edgeMarginal leftEdge (arrayBirth a t x') y.val := by
  rw [arrayBirth_left_edgeMarginal a t ht,arrayBirth_left_edgeMarginal a t ht]
  exact congrArg (fun z => leftEdgeBirth a t z y) (Subtype.ext he)

end InhomogeneousModels
