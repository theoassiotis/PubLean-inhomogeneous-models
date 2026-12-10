module

public import DetStructures.MarkovFunctions.Path
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

                                                                                      
                                                                             
                                                                      
                                                              
                                                                  
                                          
                                                         
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal BigOperators
namespace DetStructures.Path

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A stochastic row, as an actual probability mass function. -/
def rowPMF (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a)) (a : α) : PMF α :=
  ⟨fun b => ENNReal.ofReal (p a b), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (hp a).1 (hp a).2.1,
      (hp a).2.2, ENNReal.ofReal_one]⟩

/-- The probability kernel whose singleton masses are the given transition matrix. -/
def transitionKernel (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a)) : Kernel α α :=
  ⟨fun a => (rowPMF p hp a).toMeasure, measurable_of_countable _⟩

instance transitionKernel_isMarkovKernel (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) : IsMarkovKernel (transitionKernel p hp) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (rowPMF p hp _).toMeasure)⟩

@[simp] theorem transitionKernel_singleton (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (a b : α) :
    transitionKernel p hp a {b} = ENNReal.ofReal (p a b) :=
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)

/-- At each update only the most recent coordinate determines the next law. -/
def historyKernel (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a)) (n : ℕ) :
    Kernel (Finset.Iic n → α) α :=
  (transitionKernel p hp).comap (fun z => z ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance historyKernel_isMarkovKernel (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (n : ℕ) : IsMarkovKernel (historyKernel p hp n) := by
  unfold historyKernel
  infer_instance

/-- The Ionescu--Tulcea probability on actual infinite state trajectories, started at `x`. -/
def trajectoryMeasure (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a)) (x : α) :
    Measure (ℕ → α) :=
  Kernel.trajMeasure (Measure.dirac x) (historyKernel p hp)

instance trajectoryMeasure_isProbabilityMeasure (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) :
    IsProbabilityMeasure (trajectoryMeasure p hp x) := by
  unfold trajectoryMeasure
  infer_instance

/-- The literal joint law of the prefix and its next state. -/
theorem trajectoryMeasure_prefix_next (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) (n : ℕ) :
    (trajectoryMeasure p hp x).map (frestrictLe n) ⊗ₘ historyKernel p hp n =
      (trajectoryMeasure p hp x).map (fun ω => (frestrictLe n ω, ω (n+1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

/-- A rectangle version of the Markov factorisation, with no conditioning on null events. -/
theorem trajectoryMeasure_prefix_next_apply (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) (n : ℕ)
    (S : Set (Finset.Iic n → α)) (T : Set α) :
    trajectoryMeasure p hp x {ω | frestrictLe n ω ∈ S ∧ ω (n+1) ∈ T} =
      ∫⁻ z in S, transitionKernel p hp (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) T
        ∂(trajectoryMeasure p hp x).map (frestrictLe n) := by
  have hS : MeasurableSet S := Set.to_countable S |>.measurableSet
  have hT : MeasurableSet T := Set.to_countable T |>.measurableSet
  change _ = ∫⁻ z in S, historyKernel p hp n z T
    ∂(trajectoryMeasure p hp x).map (frestrictLe n)
  rw [← Measure.compProd_apply_prod hS hT, trajectoryMeasure_prefix_next,
    Measure.map_apply (by fun_prop) (hS.prod hT)]
  rfl

/-- Safety includes the initial state and every state after updates `1, …, n`. -/
def PrefixSafe (safe : α → Prop) (n : ℕ) : Set (ℕ → α) :=
  {ω | ∀ k ≤ n, safe (ω k)}

theorem measurableSet_prefixSafe (safe : α → Prop) (n : ℕ) :
    MeasurableSet (PrefixSafe safe n) := by
  simp only [PrefixSafe, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro _
  exact (measurable_pi_apply k) (Set.to_countable {a | safe a} |>.measurableSet)

/-- Endpoint together with survival at every update, including time zero. -/
def PrefixEvent (safe : α → Prop) (n : ℕ) (y : α) : Set (ℕ → α) :=
  {ω | ω n = y ∧ ∀ k ≤ n, safe (ω k)}

theorem measurableSet_prefixEvent (safe : α → Prop) (n : ℕ) (y : α) :
    MeasurableSet (PrefixEvent safe n y) :=
  show MeasurableSet ((fun ω : ℕ → α => ω n) ⁻¹' {y} ∩ PrefixSafe safe n) from
    ((measurable_pi_apply n) (measurableSet_singleton y)).inter
      (measurableSet_prefixSafe safe n)

theorem trajectoryMeasure_prefix_zero (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) :
    (trajectoryMeasure p hp x).map (frestrictLe 0) =
      Measure.dirac (fun _ : Finset.Iic 0 => x) := by
  rw [trajectoryMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  simp only [Measure.id_comp, Measure.map_dirac]
  rfl

theorem trajectoryMeasure_initial (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) :
    (trajectoryMeasure p hp x).map (fun ω => ω 0) = Measure.dirac x := by
  have h := congrArg (fun μ : Measure (Finset.Iic 0 → α) =>
    μ.map (fun z => z ⟨0, Finset.mem_Iic.mpr le_rfl⟩))
    (trajectoryMeasure_prefix_zero p hp x)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_dirac] at h
  exact h

@[simp] theorem trajectoryMeasure_prefixEvent_zero (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (safe : α → Prop) (x y : {a // safe a}) :
    trajectoryMeasure p hp x.val (PrefixEvent safe 0 y.val) = if x = y then 1 else 0 := by
  have he : PrefixEvent safe 0 y.val = {ω : ℕ → α | ω 0 = y.val} := by
    ext ω
    simp only [PrefixEvent, Set.mem_ofPred_eq, Nat.le_zero, forall_eq, and_iff_left_iff_imp]
    intro h
    rw [h]
    exact y.property
  rw [he]
  change trajectoryMeasure p hp x.val ((fun ω : ℕ → α => ω 0) ⁻¹' {y.val}) = _
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton y.val),
    trajectoryMeasure_initial]
  simp [Subtype.ext_iff, Pi.single_apply]

/-- The corresponding endpoint and safety event in a finite prefix. -/
def PrefixSlice (safe : α → Prop) (n : ℕ) (z : α) : Set (Finset.Iic n → α) :=
  {a | a ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = z ∧ ∀ k, safe (a k)}

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem prefixSlice_preimage (safe : α → Prop) (n : ℕ) (z : α) :
    frestrictLe n ⁻¹' PrefixSlice safe n z = PrefixEvent safe n z := by
  ext ω
  simp only [Set.mem_preimage, PrefixSlice, PrefixEvent, Set.mem_ofPred_eq, frestrictLe_apply]
  constructor
  · rintro ⟨he, hs⟩
    exact ⟨he, fun k hk => hs ⟨k, Finset.mem_Iic.mpr hk⟩⟩
  · rintro ⟨he, hs⟩
    exact ⟨he, fun k => hs k.val (Finset.mem_Iic.mp k.property)⟩

/-- Appending one prescribed state factors by its transition probability. -/
theorem trajectoryMeasure_prefixSlice_next (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x z y : α) (safe : α → Prop) (n : ℕ) :
    trajectoryMeasure p hp x
        {ω | frestrictLe n ω ∈ PrefixSlice safe n z ∧ ω (n+1) = y} =
      ENNReal.ofReal (p z y) * trajectoryMeasure p hp x (PrefixEvent safe n z) := by
  have hS : MeasurableSet (PrefixSlice safe n z) := Set.to_countable _ |>.measurableSet
  have hfac := trajectoryMeasure_prefix_next_apply p hp x n (PrefixSlice safe n z) {y}
  simp only [Set.mem_singleton_iff] at hfac
  rw [hfac]
  trans ∫⁻ _ in PrefixSlice safe n z, ENNReal.ofReal (p z y)
    ∂(trajectoryMeasure p hp x).map (frestrictLe n)
  · apply setLIntegral_congr_fun hS
    intro a ha
    change transitionKernel p hp (a ⟨n, Finset.mem_Iic.mpr le_rfl⟩) {y} = _
    rw [transitionKernel_singleton, ha.1]
  · rw [lintegral_const, Measure.restrict_apply_univ,
      Measure.map_apply (measurable_frestrictLe n) hS, prefixSlice_preimage]

/-- The honest endpoint-and-survival probability satisfies the killed update recursion. -/
theorem trajectoryMeasure_prefixEvent_succ (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (safe : α → Prop) (x : α)
    (y : {a // safe a}) (n : ℕ) :
    trajectoryMeasure p hp x (PrefixEvent safe (n+1) y.val) =
      ∑' z : {a // safe a}, trajectoryMeasure p hp x (PrefixEvent safe n z.val) *
        ENNReal.ofReal (p z.val y.val) := by
  let E : {a // safe a} → Set (ℕ → α) := fun z =>
    {ω | frestrictLe n ω ∈ PrefixSlice safe n z.val ∧ ω (n+1) = y.val}
  have he : PrefixEvent safe (n+1) y.val = ⋃ z, E z := by
    ext ω
    constructor
    · rintro ⟨hy, hs⟩
      apply Set.mem_iUnion.mpr
      refine ⟨⟨ω n, hs n (by omega)⟩, ?_⟩
      exact ⟨⟨rfl, fun k => hs k.val (by have := Finset.mem_Iic.mp k.property; omega)⟩, hy⟩
    · intro h
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp h
      refine ⟨hz.2, fun k hk => ?_⟩
      by_cases hkn : k ≤ n
      · exact hz.1.2 ⟨k, Finset.mem_Iic.mpr hkn⟩
      · have hk' : k = n+1 := by omega
        rw [hk', hz.2]
        exact y.property
  have hm (z : {a // safe a}) : MeasurableSet (E z) := by
    have h₁ := (measurable_frestrictLe (X := fun _ => α) n)
      (Set.to_countable (PrefixSlice safe n z.val) |>.measurableSet)
    have h₂ := (measurable_pi_apply (n+1) : Measurable (fun ω : ℕ → α => ω (n+1)))
      (measurableSet_singleton y.val)
    convert h₁.inter h₂ using 1
    ext ω
    simp [E]
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro ω hz hw
    apply hzw
    exact Subtype.ext (hz.1.1.symm.trans hw.1.1)
  rw [he, measure_iUnion hd hm]
  apply tsum_congr
  intro z
  change trajectoryMeasure p hp x
    {ω : ℕ → α | frestrictLe n ω ∈ PrefixSlice safe n z.val ∧ ω (n+1) = y.val} = _
  rw [trajectoryMeasure_prefixSlice_next, mul_comm]

/-- Nonnegative extended-real matrix powers. These allow all rearrangements before
finiteness has been obtained from the genuine probability measure. -/
def ennPower {β : Type*} (q : β → β → ℝ≥0∞) : ℕ → β → β → ℝ≥0∞
  | 0 => fun a b => if a = b then 1 else 0
  | n+1 => fun a b => ∑' c, q a c * ennPower q n c b

theorem ennPower_succ_right {β : Type*} (q : β → β → ℝ≥0∞)
    (n : ℕ) (a b : β) :
    ennPower q (n+1) a b = ∑' c, ennPower q n a c * q c b := by
  induction n generalizing a b with
  | zero => simp [ennPower]
  | succ n ih =>
    calc
      ennPower q (n+1+1) a b = ∑' c, q a c * ∑' d, ennPower q n c d * q d b := by
        change (∑' c, q a c * ennPower q (n+1) c b) = _
        apply tsum_congr
        intro c
        rw [ih]
      _ = ∑' d, ∑' c, (q a c * ennPower q n c d) * q d b := by
        simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
        exact ENNReal.tsum_comm
      _ = ∑' d, ennPower q (n+1) a d * q d b := by
        simp only [ennPower, ← ENNReal.tsum_mul_right]

/-- The killed prefix event has exactly the restricted matrix's extended-real power mass. -/
theorem trajectoryMeasure_prefixEvent_eq_ennPower (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (safe : α → Prop)
    (n : ℕ) (x y : {a // safe a}) :
    trajectoryMeasure p hp x.val (PrefixEvent safe n y.val) =
      ennPower (fun a b : {a // safe a} => ENNReal.ofReal (p a.val b.val)) n x y := by
  induction n generalizing y with
  | zero =>
    rw [trajectoryMeasure_prefixEvent_zero]
    by_cases h : x = y <;> simp [ennPower, h]
  | succ n ih =>
    rw [trajectoryMeasure_prefixEvent_succ, ennPower_succ_right]
    apply tsum_congr
    intro z
    rw [ih]

theorem killed_ennPower_ne_top (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (safe : α → Prop)
    (n : ℕ) (x y : {a // safe a}) :
    ennPower (fun a b : {a // safe a} => ENNReal.ofReal (p a.val b.val)) n x y ≠ ∞ := by
  rw [← trajectoryMeasure_prefixEvent_eq_ennPower p hp safe]
  exact measure_ne_top _ _

/-- Conversion to the literal real-valued restricted matrix power. -/
theorem killed_ennPower_toReal (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (safe : α → Prop)
    (n : ℕ) (x y : {a // safe a}) :
    (ennPower (fun a b : {a // safe a} => ENNReal.ofReal (p a.val b.val)) n x y).toReal =
      matrixPower (fun a b : {a // safe a} => p a.val b.val) n x y := by
  induction n generalizing x with
  | zero => by_cases h : x = y <;> simp [ennPower, matrixPower, delta, h]
  | succ n ih =>
    rw [ennPower, matrixPower, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro z
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((hp x.val).1 z.val), ih]
    · intro z
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (killed_ennPower_ne_top p hp safe n z y)

/-- Endpoint and survival through every update `0, …, n`, under the actual infinite
trajectory probability, give precisely the power of the matrix restricted to safe states. -/
theorem trajectoryMeasure_prefixEvent_real (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (safe : α → Prop)
    (n : ℕ) (x y : {a // safe a}) :
    (trajectoryMeasure p hp x.val).real (PrefixEvent safe n y.val) =
      matrixPower (fun a b : {a // safe a} => p a.val b.val) n x y := by
  rw [measureReal_def, trajectoryMeasure_prefixEvent_eq_ennPower p hp safe n x y,
    killed_ennPower_toReal p hp safe n x y]

/-- The ordinary cylinder fixing all states from `0` through `n`. -/
def Cylinder (n : ℕ) (a : ℕ → α) : Set (ℕ → α) :=
  frestrictLe n ⁻¹' {frestrictLe n a}

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
@[simp] theorem mem_cylinder (n : ℕ) (a ω : ℕ → α) :
    ω ∈ Cylinder n a ↔ ∀ k ≤ n, ω k = a k := by
  simp only [Cylinder, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h k hk
    exact congrFun h ⟨k, Finset.mem_Iic.mpr hk⟩
  · intro h
    funext k
    exact h k.val (Finset.mem_Iic.mp k.property)

omit [Countable α] in
theorem measurableSet_cylinder (n : ℕ) (a : ℕ → α) : MeasurableSet (Cylinder n a) :=
  (measurable_frestrictLe n) (measurableSet_singleton _)

/-- A finite cylinder extended by one state factors by the actual transition mass. -/
theorem trajectoryMeasure_cylinder_succ (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) (a : ℕ → α) (n : ℕ) :
    trajectoryMeasure p hp x (Cylinder (n+1) a) =
      trajectoryMeasure p hp x (Cylinder n a) * ENNReal.ofReal (p (a n) (a (n+1))) := by
  have he : Cylinder (n+1) a =
      {ω : ℕ → α | frestrictLe n ω ∈ ({frestrictLe n a} : Set (Finset.Iic n → α)) ∧ ω (n+1) ∈ ({a (n+1)} : Set α)} := by
    ext ω
    simp only [mem_cylinder, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨?_, h (n+1) le_rfl⟩
      funext k
      exact h k.val (by have := Finset.mem_Iic.mp k.property; omega)
    · rintro ⟨h, he⟩ k hk
      by_cases hkn : k ≤ n
      · exact congrFun h ⟨k, Finset.mem_Iic.mpr hkn⟩
      · have hk' : k = n+1 := by omega
        simpa only [hk'] using he
  rw [he, trajectoryMeasure_prefix_next_apply, lintegral_singleton]
  rw [transitionKernel_singleton, Measure.map_apply (measurable_frestrictLe n)
    (measurableSet_singleton _)]
  exact mul_comm _ _

/-- Finite path cylinder masses are the usual product of transition probabilities. -/
theorem trajectoryMeasure_cylinder (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) (a : ℕ → α) (n : ℕ) :
    trajectoryMeasure p hp x (Cylinder n a) =
      (if x = a 0 then 1 else 0) *
        ∏ k ∈ Finset.range n, ENNReal.ofReal (p (a k) (a (k+1))) := by
  induction n with
  | zero =>
    have he : Cylinder 0 a = (fun ω : ℕ → α => ω 0) ⁻¹' {a 0} := by
      ext ω
      simp [mem_cylinder]
    rw [he, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      trajectoryMeasure_initial]
    simp [Pi.single_apply]
  | succ n ih =>
    rw [trajectoryMeasure_cylinder_succ, ih, Finset.prod_range_succ, mul_assoc]

/-- The same cylinder identity in real-valued probability notation. -/
theorem trajectoryMeasure_cylinder_real (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) (a : ℕ → α) (n : ℕ) :
    (trajectoryMeasure p hp x).real (Cylinder n a) =
      delta x (a 0) * ∏ k ∈ Finset.range n, p (a k) (a (k+1)) := by
  rw [measureReal_def, trajectoryMeasure_cylinder, ENNReal.toReal_mul,
    ENNReal.toReal_prod]
  by_cases hx : x = a 0
  · simp only [hx, ite_true, ENNReal.toReal_one, one_mul, delta]
    apply Finset.prod_congr rfl
    intro k _
    exact ENNReal.toReal_ofReal ((hp (a k)).1 (a (k+1)))
  · simp [hx, delta]

end DetStructures.Path
