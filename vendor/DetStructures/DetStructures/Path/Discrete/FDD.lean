module

public import DetStructures.Path.Discrete

/-! Finite-dimensional distributions of the actual discrete trajectory probability. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal BigOperators
namespace DetStructures.Path

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The extended-real powers of a stochastic matrix still have total mass one. -/
theorem ennPower_row_sum (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (n : ℕ) (x : α) :
    ∑' y, ennPower (fun a b => ENNReal.ofReal (p a b)) n x y = 1 := by
  induction n generalizing x with
  | zero => simp [ennPower]
  | succ n ih =>
    change (∑' y, ∑' z, ENNReal.ofReal (p x z) *
      ennPower (fun a b => ENNReal.ofReal (p a b)) n z y) = 1
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, ih, mul_one]
    exact (rowPMF p hp x).tsum_coe

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem ennPower_ne_top (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (n : ℕ) (x y : α) :
    ennPower (fun a b => ENNReal.ofReal (p a b)) n x y ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  rw [← ennPower_row_sum p hp n x]
  exact ENNReal.le_tsum y

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem ennPower_toReal (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (n : ℕ) (x y : α) :
    (ennPower (fun a b => ENNReal.ofReal (p a b)) n x y).toReal = matrixPower p n x y := by
  induction n generalizing x with
  | zero => by_cases h : x = y <;> simp [ennPower, matrixPower, delta, h]
  | succ n ih =>
    rw [ennPower, matrixPower, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro z
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((hp x).1 z), ih]
    · intro z
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ennPower_ne_top p hp n z y)

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem ennPower_eq_ofReal_matrixPower (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (n : ℕ) (x y : α) :
    ennPower (fun a b => ENNReal.ofReal (p a b)) n x y =
      ENNReal.ofReal (matrixPower p n x y) := by
  rw [← ennPower_toReal p hp n x y, ENNReal.ofReal_toReal (ennPower_ne_top p hp n x y)]

                                                                               
theorem trajectoryMeasure_prefix_next_pinned (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x z y : α) (m : ℕ)
    (S : Set (Finset.Iic m → α))
    (hz : ∀ a ∈ S, a ⟨m, Finset.mem_Iic.mpr le_rfl⟩ = z) :
    trajectoryMeasure p hp x {ω | frestrictLe m ω ∈ S ∧ ω (m+1) = y} =
      trajectoryMeasure p hp x (frestrictLe m ⁻¹' S) * ENNReal.ofReal (p z y) := by
  have hS : MeasurableSet S := Set.to_countable _ |>.measurableSet
  have hfac := trajectoryMeasure_prefix_next_apply p hp x m S {y}
  simp only [Set.mem_singleton_iff] at hfac
  rw [hfac]
  trans ∫⁻ _ in S, ENNReal.ofReal (p z y) ∂(trajectoryMeasure p hp x).map (frestrictLe m)
  · apply setLIntegral_congr_fun hS
    intro a ha
    change transitionKernel p hp (a ⟨m, Finset.mem_Iic.mpr le_rfl⟩) {y} = _
    rw [transitionKernel_singleton, hz a ha]
  · rw [lintegral_const, Measure.restrict_apply_univ,
      Measure.map_apply (measurable_frestrictLe m) hS, mul_comm]

/-- An arbitrary earlier prefix and the state after a further `d` updates. -/
def SegmentEvent (m : ℕ) (S : Set (Finset.Iic m → α)) (d : ℕ) (y : α) : Set (ℕ → α) :=
  {ω | frestrictLe m ω ∈ S ∧ ω (m+d) = y}

theorem measurableSet_segmentEvent (m : ℕ) (S : Set (Finset.Iic m → α)) (d : ℕ) (y : α) :
    MeasurableSet (SegmentEvent m S d y) := by
  have h₁ := (measurable_frestrictLe (X := fun _ => α) m)
    (Set.to_countable S |>.measurableSet)
  have h₂ := (measurable_pi_apply (m+d) : Measurable (fun ω : ℕ → α => ω (m+d)))
    (measurableSet_singleton y)
  convert h₁.inter h₂ using 1
  ext ω
  simp [SegmentEvent]

/-- The unconditioned measure form of the segment update identity. -/
theorem trajectoryMeasure_segmentEvent_succ (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) (m : ℕ)
    (S : Set (Finset.Iic m → α)) (d : ℕ) (y : α) :
    trajectoryMeasure p hp x (SegmentEvent m S (d+1) y) =
      ∑' z, trajectoryMeasure p hp x (SegmentEvent m S d z) * ENNReal.ofReal (p z y) := by
  let T : α → Set (Finset.Iic (m+d) → α) := fun z =>
    {a | frestrictLe₂ (π := fun _ => α) (Nat.le_add_right m d) a ∈ S ∧
      a ⟨m+d, Finset.mem_Iic.mpr le_rfl⟩ = z}
  let E : α → Set (ℕ → α) := fun z =>
    {ω | frestrictLe (m+d) ω ∈ T z ∧ ω (m+d+1) = y}
  have hT (z : α) : frestrictLe (m+d) ⁻¹' T z = SegmentEvent m S d z := by
    ext ω
    rfl
  have he : SegmentEvent m S (d+1) y = ⋃ z, E z := by
    ext ω
    constructor
    · rintro ⟨hS, hy⟩
      exact Set.mem_iUnion.mpr ⟨ω (m+d), ⟨⟨hS, rfl⟩, by simpa [Nat.add_assoc] using hy⟩⟩
    · intro h
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp h
      exact ⟨hz.1.1, by simpa [Nat.add_assoc] using hz.2⟩
  have hm (z : α) : MeasurableSet (E z) := by
    have h₁ := (measurable_frestrictLe (X := fun _ => α) (m+d))
      (Set.to_countable (T z) |>.measurableSet)
    have h₂ := (measurable_pi_apply (m+d+1) : Measurable (fun ω : ℕ → α => ω (m+d+1)))
      (measurableSet_singleton y)
    convert h₁.inter h₂ using 1
    ext ω
    simp [E]
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro ω hz hw
    exact hzw (hz.1.2.symm.trans hw.1.2)
  rw [he, measure_iUnion hd hm]
  apply tsum_congr
  intro z
  change trajectoryMeasure p hp x
    {ω : ℕ → α | frestrictLe (m+d) ω ∈ T z ∧ ω (m+d+1) = y} = _
  rw [trajectoryMeasure_prefix_next_pinned p hp x z y (m+d) (T z) (fun a ha => ha.2), hT]

/-- Full segment Markov factorisation, for every finite-prefix event with a fixed last state. -/
theorem trajectoryMeasure_segmentEvent (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x z y : α) (m : ℕ)
    (S : Set (Finset.Iic m → α))
    (hz : ∀ a ∈ S, a ⟨m, Finset.mem_Iic.mpr le_rfl⟩ = z) (d : ℕ) :
    trajectoryMeasure p hp x (SegmentEvent m S d y) =
      trajectoryMeasure p hp x (frestrictLe m ⁻¹' S) *
        ennPower (fun a b => ENNReal.ofReal (p a b)) d z y := by
  induction d generalizing y with
  | zero =>
    by_cases hzy : z = y
    · have he : SegmentEvent m S 0 y = frestrictLe m ⁻¹' S := by
        ext ω
        exact ⟨fun h => h.1, fun h => ⟨h, (hz _ h).trans hzy⟩⟩
      simp [he, ennPower, hzy]
    · have he : SegmentEvent m S 0 y = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω h
        exact hzy ((hz _ h.1).symm.trans h.2)
      simp [he, ennPower, hzy]
  | succ d ih =>
    rw [trajectoryMeasure_segmentEvent_succ, ennPower_succ_right]
    simp_rw [ih, mul_assoc]
    exact ENNReal.tsum_mul_left

theorem trajectoryMeasure_initial_ae (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) :
    ∀ᵐ ω ∂trajectoryMeasure p hp x, ω 0 = x := by
  have h : ∀ᵐ z ∂(trajectoryMeasure p hp x).map (fun ω => ω 0), z = x := by
    rw [trajectoryMeasure_initial]
    exact (ae_dirac_iff (Set.to_countable {z : α | z = x} |>.measurableSet)).2 rfl
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

/-- Every one-time marginal is the corresponding matrix power, including time zero. -/
theorem trajectoryMeasure_marginal (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x y : α) (n : ℕ) :
    trajectoryMeasure p hp x {ω | ω n = y} =
      ennPower (fun a b => ENNReal.ofReal (p a b)) n x y := by
  let S : Set (Finset.Iic 0 → α) := {a | a ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = x}
  have hseg := trajectoryMeasure_segmentEvent p hp x x y 0 S (fun a ha => ha) n
  have hmass : trajectoryMeasure p hp x (frestrictLe 0 ⁻¹' S) = 1 := by
    rw [← Measure.map_apply (measurable_frestrictLe 0) (Set.to_countable S |>.measurableSet),
      trajectoryMeasure_prefix_zero]
    simp [S]
  have he : SegmentEvent 0 S n y = {ω : ℕ → α | ω 0 = x} ∩ {ω | ω n = y} := by
    ext ω
    simp [SegmentEvent, S]
  have hae : ∀ᵐ ω ∂trajectoryMeasure p hp x, ω ∈ {ω : ℕ → α | ω 0 = x} :=
    trajectoryMeasure_initial_ae p hp x
  have hinter := Measure.measure_inter_eq_of_ae (s := {ω : ℕ → α | ω n = y}) hae
  rw [he, hinter, hmass, one_mul] at hseg
  exact hseg

/-- The event prescribing observations at an arbitrary finite list of update indices. -/
def FDDEvent {n : ℕ} (k : Fin (n+1) → ℕ) (a : Fin (n+1) → α) : Set (ℕ → α) :=
  {ω | ∀ j, ω (k j) = a j}

theorem measurableSet_fddEvent {n : ℕ} (k : Fin (n+1) → ℕ) (a : Fin (n+1) → α) :
    MeasurableSet (FDDEvent k a) := by
  simp only [FDDEvent, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  simpa only [Set.preimage_ofPred_eq] using
    (measurable_pi_apply (k j) : Measurable (fun ω : ℕ → α => ω (k j)))
      (Set.to_countable {b : α | b = a j} |>.measurableSet)

/-- The observations through their last index, as a set of finite prefixes. -/
def FDDSlice {n : ℕ} (k : Fin (n+1) → ℕ) (hk : Monotone k) (a : Fin (n+1) → α) :
    Set (Finset.Iic (k (Fin.last n)) → α) :=
  {z | ∀ j, z ⟨k j, Finset.mem_Iic.mpr (hk (Fin.le_last j))⟩ = a j}

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem fddSlice_preimage {n : ℕ} (k : Fin (n+1) → ℕ) (hk : Monotone k)
    (a : Fin (n+1) → α) :
    frestrictLe (k (Fin.last n)) ⁻¹' FDDSlice k hk a = FDDEvent k a := by
  ext ω
  rfl

/-- Finite-dimensional distributions at nondecreasing update indices. The first
index may be positive, and repeated indices are allowed. -/
theorem trajectoryMeasure_fdd (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) {n : ℕ}
    (k : Fin (n+1) → ℕ) (hk : Monotone k) (a : Fin (n+1) → α) :
    trajectoryMeasure p hp x (FDDEvent k a) =
      ennPower (fun u v => ENNReal.ofReal (p u v)) (k 0) x (a 0) *
        ∏ j : Fin n, ennPower (fun u v => ENNReal.ofReal (p u v))
          (k j.succ - k j.castSucc) (a j.castSucc) (a j.succ) := by
  induction n with
  | zero =>
    have he : FDDEvent k a = {ω : ℕ → α | ω (k 0) = a 0} := by
      ext ω
      simp [FDDEvent, Fin.forall_fin_one]
    rw [he, trajectoryMeasure_marginal]
    simp
  | succ n ih =>
    let k' : Fin (n+1) → ℕ := fun j => k j.castSucc
    let a' : Fin (n+1) → α := fun j => a j.castSucc
    have hk' : Monotone k' := fun i j hij => hk (Fin.castSucc_le_castSucc_iff.mpr hij)
    let m := k' (Fin.last n)
    let l := k (Fin.last (n+1))
    have hml : m ≤ l := hk (Fin.le_last _)
    have hs : ∀ z ∈ FDDSlice k' hk' a',
        z ⟨m, Finset.mem_Iic.mpr le_rfl⟩ = a' (Fin.last n) := fun z hz => hz (Fin.last n)
    have hseg := trajectoryMeasure_segmentEvent p hp x (a' (Fin.last n))
      (a (Fin.last (n+1))) m (FDDSlice k' hk' a') hs (l-m)
    have he : SegmentEvent m (FDDSlice k' hk' a') (l-m) (a (Fin.last (n+1))) =
        FDDEvent k a := by
      ext ω
      simp only [SegmentEvent, Set.mem_ofPred_eq, Nat.add_sub_of_le hml]
      change ((∀ j : Fin (n+1), ω (k j.castSucc) = a j.castSucc) ∧
        ω (k (Fin.last (n+1))) = a (Fin.last (n+1))) ↔ ∀ j, ω (k j) = a j
      conv_rhs => rw [Fin.forall_iff_castSucc]
      exact and_comm
    rw [he, fddSlice_preimage k' hk' a', ih k' hk' a'] at hseg
    rw [hseg, Fin.prod_univ_castSucc, mul_assoc]
    rfl

/-- The matrix-power form of the actual trajectory's finite-dimensional distribution. -/
theorem trajectoryMeasure_fdd_ofReal (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) {n : ℕ}
    (k : Fin (n+1) → ℕ) (hk : Monotone k) (a : Fin (n+1) → α) :
    trajectoryMeasure p hp x (FDDEvent k a) =
      ENNReal.ofReal (matrixPower p (k 0) x (a 0)) *
        ∏ j : Fin n, ENNReal.ofReal (matrixPower p
          (k j.succ - k j.castSucc) (a j.castSucc) (a j.succ)) := by
  rw [trajectoryMeasure_fdd p hp x k hk a]
  simp_rw [ennPower_eq_ofReal_matrixPower p hp]

/-- Real-valued finite-dimensional probabilities, with the same first-gap and
repeated-time conventions as the extended-real formula. -/
theorem trajectoryMeasure_fdd_real (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) {n : ℕ}
    (k : Fin (n+1) → ℕ) (hk : Monotone k) (a : Fin (n+1) → α) :
    (trajectoryMeasure p hp x).real (FDDEvent k a) =
      matrixPower p (k 0) x (a 0) *
        ∏ j : Fin n, matrixPower p
          (k j.succ - k j.castSucc) (a j.castSucc) (a j.succ) := by
  rw [measureReal_def, trajectoryMeasure_fdd p hp x k hk a, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ennPower_toReal p hp]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact ennPower_toReal p hp _ _ _

end DetStructures.Path
