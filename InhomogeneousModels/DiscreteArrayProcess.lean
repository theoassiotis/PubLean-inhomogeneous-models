module

public import InhomogeneousModels.DiscreteArrayNormalization
public import DetStructures.Path.Discrete.FDD
public import InhomogeneousModels.Correlations
public import DetStructures.Uniformization.Lumping
public import DetStructures.MarkovFunctions.Lumping
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.CondDistrib

/-! Source: arXiv:2310.18055v2, updates (4)/(5) and the packed array
process assertions in Section 2. The model-specific proof first normalizes
each legal bottom-to-top update and checks depth consistency in
`DiscreteArraySupport` and `DiscreteArrayNormalization`. This module
constructs finite trajectories, projects their full finite-history weights,
and extends their consistent depth laws to one infinite-array trajectory.
The generic measure extension follows Ionescu–Tulcea and disintegration;
no correlation or intertwining statement is assumed here. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

namespace DiscreteArrayProcess

/-- Adjoin the absolute discrete time, giving an ordinary countable
Markov matrix for a schedule with arbitrary time-dependent parameters. -/
def timedStep {N : ℕ} (a : Rates) (steps : ℕ → DiscreteStep) :
    (ℕ × Array N) → (ℕ × Array N) → ℝ :=
  fun x y => if y.1 = x.1 + 1 then (steps x.1).arrayMass a x.2 y.2 else 0

theorem timedStep_countingProbability {N : ℕ} (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (x : ℕ × Array N) :
    DetStructures.CountingProbability (timedStep a steps x) := by
  have hs : HasSum (timedStep a steps x) 1 := by
    apply (Function.Injective.hasSum_iff (g := fun y : Array N => (x.1 + 1, y))
      (by intro y z h; exact congrArg Prod.snd h) ?_).mp
    · simpa [Function.comp_def, timedStep] using
        (steps x.1).arrayMass_hasSum a (hsteps x.1) x.2
    · intro y hy
      have ht : y.1 ≠ x.1 + 1 := by
        intro he
        exact hy ⟨y.2, Prod.ext he.symm rfl⟩
      simp [timedStep, ht]
  exact ⟨fun y => by
    unfold timedStep
    split_ifs
    · exact (steps x.1).arrayMass_nonneg a (hsteps x.1) x.2 y.2
    · exact le_rfl, hs.summable, hs.tsum_eq⟩

private theorem timedStep_matrixPower_one {N : ℕ} (a : Rates) (steps : ℕ → DiscreteStep)
    (x y : ℕ × Array N) :
    DetStructures.matrixPower (timedStep a steps) 1 x y = timedStep a steps x y := by
  change (∑' z, timedStep a steps x z * DetStructures.matrixPower (timedStep a steps) 0 z y) = _
  rw [tsum_eq_single y]
  · simp [DetStructures.matrixPower, DetStructures.delta]
  · intro z hz
    simp [DetStructures.matrixPower, DetStructures.delta, hz]

                                                                    
                                        
theorem timedStep_matrixPower {N : ℕ} (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (n r s : ℕ) (x y : Array N) :
    DetStructures.matrixPower (timedStep a steps) n (r, x) (s, y) =
      if s = r + n then arrayAdvance a steps r n x y else 0 := by
  induction n generalizing s y with
  | zero =>
    simp only [DetStructures.matrixPower, arrayAdvance, Nat.add_zero, DetStructures.delta, delta,
      Prod.mk.injEq]
    by_cases h : s = r
    · subst s; simp
    · have h' : r ≠ s := Ne.symm h
      simp [h, h']
  | succ n ih =>
    rw [DetStructures.matrixPower_add (timedStep_countingProbability a steps hsteps) n 1]
    simp_rw [timedStep_matrixPower_one]
    let f : (ℕ × Array N) → ℝ := fun z =>
      DetStructures.matrixPower (timedStep a steps) n (r, x) z * timedStep a steps z (s, y)
    have hs : Function.support f ⊆ Set.range (fun z : Array N => (r + n, z)) := by
      intro z hz
      have ht : z.1 = r + n := by
        by_contra ht
        exact hz (by simp [f, ih, ht])
      exact ⟨z.2, Prod.ext ht.symm rfl⟩
    rw [← (Function.Injective.tsum_eq (g := fun z : Array N => (r + n, z))
      (by intro u v h; exact congrArg Prod.snd h) hs)]
    dsimp [f]
    simp only [ih, timedStep, ite_true]
    by_cases ht : s = r + (n + 1)
    · have ht' : s = r + n + 1 := by omega
      simp [ht, Nat.add_assoc, arrayAdvance, compose]
    · have ht' : s ≠ r + n + 1 := by omega
      simp [ht, ht']

def finiteTimedMeasure (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    Measure (ℕ → ℕ × Array N) :=
  DetStructures.Path.trajectoryMeasure (timedStep a steps)
    (timedStep_countingProbability a steps hsteps) (0, packed N)

instance finiteTimedMeasure_probability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    IsProbabilityMeasure (finiteTimedMeasure a steps hsteps N) := by
  unfold finiteTimedMeasure
  infer_instance

/-- The finite-depth discrete path is an actual infinite trajectory,
with the auxiliary absolute-time coordinate forgotten. -/
def finitePathMeasure (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) : Measure (ℕ → Array N) :=
  (finiteTimedMeasure a steps hsteps N).map (fun ω t => (ω t).2)

instance finitePathMeasure_probability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    IsProbabilityMeasure (finitePathMeasure a steps hsteps N) := by
  constructor
  rw [finitePathMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]


theorem finiteTimedMeasure_clock (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    ∀ᵐ ω ∂finiteTimedMeasure a steps hsteps N, ∀ t, (ω t).1 = t := by
  rw [ae_all_iff]
  intro t
  have hz : ∀ z : ℕ × Array N,
      ∀ᵐ ω ∂finiteTimedMeasure a steps hsteps N, ω t = z → z.1 = t := by
    intro z
    by_cases ht : z.1 = t
    · exact Filter.Eventually.of_forall (fun _ _ => ht)
    · have hzero : finiteTimedMeasure a steps hsteps N {ω | ω t = z} = 0 := by
        apply (ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right (measure_ne_top _ _)
        change (DetStructures.Path.trajectoryMeasure (timedStep a steps)
          (timedStep_countingProbability a steps hsteps) (0, packed N)
          {ω | ω t = z}).toReal = 0
        rw [DetStructures.Path.trajectoryMeasure_marginal,
          DetStructures.Path.ennPower_toReal _ (timedStep_countingProbability a steps hsteps)]
        simp [timedStep_matrixPower a steps hsteps, ht]
      rw [ae_iff]
      simpa [ht] using hzero
  filter_upwards [ae_all_iff.mpr hz] with ω h
  exact h (ω t) rfl

/-- Exact finite-depth finite-dimensional laws for (4)/(5), including mixed
Bernoulli/geometric schedules and arbitrary admissible parameters. -/
theorem finitePathMeasure_fdd (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N m : ℕ)
    (times : Fin (m + 1) → ℕ) (states : Fin (m + 1) → Array N)
    (htimes : Monotone times) :
    (finitePathMeasure a steps hsteps N {z | ∀ i, z (times i) = states i}).toReal =
      finiteHistoryWeight (arrayDiscrete a steps) (packed N) times states := by
  rw [finitePathMeasure, Measure.map_apply (by fun_prop) (by measurability)]
  have he : (fun ω : ℕ → ℕ × Array N => fun t => (ω t).2) ⁻¹'
      {z | ∀ i, z (times i) = states i} =ᵐ[finiteTimedMeasure a steps hsteps N]
      DetStructures.Path.FDDEvent times (fun i => (times i, states i)) := by
    filter_upwards [finiteTimedMeasure_clock a steps hsteps N] with ω hω
    simp only [mem_preimage, mem_ofPred_eq, DetStructures.Path.FDDEvent]
    apply propext
    apply forall_congr'
    intro i
    exact ⟨fun h => Prod.ext (hω _) h, fun h => congrArg Prod.snd h⟩
  rw [measure_congr he]
  change (DetStructures.Path.trajectoryMeasure (timedStep a steps)
    (timedStep_countingProbability a steps hsteps) (0, packed N)).real _ = _
  rw [DetStructures.Path.trajectoryMeasure_fdd_real _ _ _ times htimes]
  simp only [timedStep_matrixPower a steps hsteps, zero_add, ite_true,
    finiteHistoryWeight, arrayDiscrete]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hle := htimes (show i.castSucc ≤ i.succ from Fin.castSucc_le_succ i)
  rw [ite_eq_left (by omega)]


/-- One-step depth consistency retains the absolute update index. -/
theorem timedStep_lumping (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ)
    (x : ℕ × Array (N + 1)) (y : ℕ × Array N) :
    DetStructures.countingPushforward (fun z : ℕ × Array (N + 1) =>
      (z.1, arrayPrefix z.2)) (timedStep a steps x) y =
      timedStep a steps (x.1, arrayPrefix x.2) y := by
  unfold DetStructures.countingPushforward
  let f : (ℕ × Array (N + 1)) → ℝ := fun z =>
    @ite ℝ ((z.1, arrayPrefix z.2) = y) (Classical.propDecidable _) (timedStep a steps x z) 0
  have hs : Function.support f ⊆ Set.range (fun z : Array (N + 1) => (x.1 + 1, z)) := by
    intro z hz
    have ht : z.1 = x.1 + 1 := by
      by_contra ht
      exact hz (by simp [f, timedStep, ht])
    exact ⟨z.2, Prod.ext ht.symm rfl⟩
  have hsum := (Function.Injective.tsum_eq (g := fun z : Array (N + 1) => (x.1 + 1, z))
    (by intro u v h; exact congrArg Prod.snd h) hs).symm
  simp only [f] at hsum
  rw [hsum]
  by_cases ht : y.1 = x.1 + 1
  · have he (z : Array (N + 1)) : (x.1 + 1, arrayPrefix z) = y ↔ arrayPrefix z = y.2 := by
      constructor
      · exact fun h => congrArg Prod.snd h
      · intro h; exact Prod.ext ht.symm h
    simp only [he, timedStep, ite_true, ht]
    exact (steps x.1).arrayMass_prefix_tsum a (hsteps x.1) x.2 y.2
  · have he (z : Array (N + 1)) : (x.1 + 1, arrayPrefix z) ≠ y := by
      intro h; exact ht (congrArg Prod.fst h).symm
    simp [he, timedStep, ht]

/-- Projectivity holds after any finite mixed schedule, rather than only
for a single update. -/
theorem arrayAdvance_prefix_tsum (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N s n : ℕ)
    (x : Array (N + 1)) (y : Array N) :
    (∑' z : Array (N + 1), if arrayPrefix z = y then arrayAdvance a steps s n x z else 0) =
      arrayAdvance a steps s n (arrayPrefix x) y := by
  have h := DetStructures.matrixPower_lumping
    (timedStep_countingProbability a steps hsteps)
    (timedStep_countingProbability a steps hsteps)
    (fun z : ℕ × Array (N + 1) => (z.1, arrayPrefix z.2))
    (timedStep_lumping a steps hsteps N) n (s,x) (s+n,y)
  unfold DetStructures.countingPushforward at h
  let f : (ℕ × Array (N + 1)) → ℝ := fun z =>
    @ite ℝ ((z.1, arrayPrefix z.2) = (s+n,y)) (Classical.propDecidable _)
      (DetStructures.matrixPower (timedStep a steps) n (s,x) z) 0
  have hs : Function.support f ⊆ Set.range (fun z : Array (N + 1) => (s+n,z)) := by
    intro z hz
    have ht : z.1 = s+n := by
      by_contra ht
      exact hz (by simp [f, ht])
    exact ⟨z.2, Prod.ext ht.symm rfl⟩
  have hsum := (Function.Injective.tsum_eq (g := fun z : Array (N + 1) => (s+n,z))
    (by intro u v h; exact congrArg Prod.snd h) hs).symm
  simp only [f] at hsum
  rw [hsum] at h
  simpa [f, timedStep_matrixPower a steps hsteps] using h

/-- Every schedule segment is a probability mass on legal arrays. -/
theorem arrayAdvance_countingProbability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N s n : ℕ) (x : Array N) :
    DetStructures.CountingProbability (arrayAdvance a steps s n x) := by
  have hp := DetStructures.matrixPower_countingProbability
    (timedStep_countingProbability a steps hsteps) n (s,x)
  have he : (fun y : Array N =>
      DetStructures.matrixPower (timedStep a steps) n (s,x) (s+n,y)) =
      arrayAdvance a steps s n x := by
    funext y
    simp [timedStep_matrixPower a steps hsteps]
  have hs : HasSum (arrayAdvance a steps s n x) 1 := by
    rw [← he]
    apply (Function.Injective.hasSum_iff (g := fun y : Array N => (s+n,y))
      (by intro u v h; exact congrArg Prod.snd h) ?_).mpr
    · exact hp.2.1.hasSum_iff.mpr hp.2.2
    · intro z hz
      have ht : z.1 ≠ s+n := by
        intro ht; exact hz ⟨z.2, Prod.ext ht.symm rfl⟩
      simp [timedStep_matrixPower a steps hsteps, ht]
  exact ⟨fun y => by rw [← he]; exact hp.1 _, hs.summable, hs.tsum_eq⟩

theorem pathMeasure_ext {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ ν : Measure (ℕ → S)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (times : Fin (n+1) → ℕ), Monotone times →
      ∀ a : Fin (n+1) → S,
        μ {v | (fun j => v (times j)) = a} = ν {v | (fun j => v (times j)) = a}) :
    μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℕ => ν.map I.restrict) ?_
    (fun _ => rfl)
  intro I
  by_cases hI : I.Nonempty
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
    let e : Fin (n+1) ≃o I := I.orderIsoOfFin hn
    let times : Fin (n+1) → ℕ := fun j => (e j).val
    have hmono : Monotone times := fun _ _ hij => e.monotone hij
    let obs : (ℕ → S) → (Fin (n+1) → S) := fun v j => v (times j)
    have hobs : Measurable obs := Measurable.of_eval fun j => measurable_pi_apply _
    have hm : μ.map obs = ν.map obs := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hobs (measurableSet_singleton a),
        Measure.map_apply hobs (measurableSet_singleton a)]
      exact h n times hmono a
    let inv : (Fin (n+1) → S) → (I → S) := fun a q => a (e.symm q)
    have hinv : Measurable inv := Measurable.of_eval fun q => measurable_pi_apply _
    have hi : inv ∘ obs = I.restrict := by
      funext v q
      simp [inv, obs, times]
    change μ.map I.restrict = ν.map I.restrict
    rw [← hi, ← Measure.map_map hinv hobs, ← Measure.map_map hinv hobs, hm]
  · have : IsEmpty I := ⟨fun q => hI ⟨q.val, q.property⟩⟩
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (I → S)) = Set.univ := Set.eq_univ_of_forall fun b =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim b a)
    simp [he]


/-- Countable Markov trajectories respect a genuine one-step lumping.
The proof projects the entire finite path density, not merely one-time marginals. -/
theorem trajectoryMeasure_lumping {A B : Type*} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (p : A → A → ℝ) (q : B → B → ℝ)
    (hp : ∀ a, DetStructures.CountingProbability (p a))
    (hq : ∀ b, DetStructures.CountingProbability (q b))
    (π : A → B) (hlump : ∀ a b, DetStructures.countingPushforward π (p a) b = q (π a) b)
    (x : A) :
    (DetStructures.Path.trajectoryMeasure p hp x).map (fun ω t => π (ω t)) =
      DetStructures.Path.trajectoryMeasure q hq (π x) := by
  have hmap : Measurable (fun ω : ℕ → A => fun t => π (ω t)) := by
    exact Measurable.of_eval fun t => (measurable_of_countable π).comp (measurable_pi_apply t)
  have : IsProbabilityMeasure ((DetStructures.Path.trajectoryMeasure p hp x).map
      (fun ω t => π (ω t))) := inferInstance
  apply pathMeasure_ext
  intro m k hk b
  rw [Measure.map_apply hmap (by measurability)]
  let obs : (ℕ → A) → (Fin (m+1) → A) := fun ω j => ω (k j)
  have hobs : Measurable obs := Measurable.of_eval fun _ => measurable_pi_apply _
  let proj : (Fin (m+1) → A) → (Fin (m+1) → B) := fun a j => π (a j)
  let S : Set (Fin (m+1) → A) := proj ⁻¹' {b}
  have hS : MeasurableSet S := (measurable_of_countable proj) (measurableSet_singleton b)
  let P : Fin m → A → A → ℝ := fun j => DetStructures.matrixPower p (k j.succ-k j.castSucc)
  let Q : Fin m → B → B → ℝ := fun j => DetStructures.matrixPower q (k j.succ-k j.castSucc)
  let ν : A → ℝ := DetStructures.matrixPower p (k 0) x
  have hν : DetStructures.CountingProbability ν := DetStructures.matrixPower_countingProbability hp _ _
  have hP : ∀ j a, DetStructures.CountingProbability (P j a) := fun _ =>
    DetStructures.matrixPower_countingProbability hp _
  have hpower (n : ℕ) (a : A) (b : B) :
      HasSum (fun a' => if π a' = b then DetStructures.matrixPower p n a a' else 0)
        (DetStructures.matrixPower q n (π a) b) := by
    have hc := DetStructures.matrixPower_countingProbability hp n a
    have hs : Summable (fun a' => if π a' = b then DetStructures.matrixPower p n a a' else 0) :=
      Summable.of_nonneg_of_le (fun a' => by split_ifs <;> first | exact hc.1 _ | exact le_rfl)
        (fun a' => by split_ifs <;> first | exact le_rfl | exact hc.1 _) hc.2.1
    convert hs.hasSum using 1
    exact (DetStructures.matrixPower_lumping hp hq π hlump n a b).symm
  have hsum := DetStructures.MarkovFunctions.path_projection_lumping π P Q hP
    (fun j a b => hpower _ a b) hν b
  have hw := DetStructures.MarkovFunctions.pathWeight_countingProbability hν P hP
  have hsfiltered : Summable (fun a => if proj a = b then
      DetStructures.MarkovFunctions.pathWeight ν P a else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> first | exact hw.1 _ | exact le_rfl)
      (fun a => by split_ifs <;> first | exact le_rfl | exact hw.1 _) hw.2.1
  have hd (a : Fin (m+1) → A) :
      ((DetStructures.Path.trajectoryMeasure p hp x).map obs) {a} =
        ENNReal.ofReal (DetStructures.MarkovFunctions.pathWeight ν P a) := by
    rw [Measure.map_apply hobs (measurableSet_singleton a)]
    have hevent : obs ⁻¹' {a} = DetStructures.Path.FDDEvent k a := by
      ext ω
      simp [obs, DetStructures.Path.FDDEvent, funext_iff]
    rw [hevent]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (hw.1 a)]
    simpa [measureReal_def, DetStructures.Path.FDDEvent, obs,
      DetStructures.MarkovFunctions.pathWeight, ν, P, funext_iff] using
      DetStructures.Path.trajectoryMeasure_fdd_real p hp x k hk a
  calc
    _ = ((DetStructures.Path.trajectoryMeasure p hp x).map obs) S := by
      rw [Measure.map_apply hobs hS]; rfl
    _ = ∑' a, S.indicator (fun a => ((DetStructures.Path.trajectoryMeasure p hp x).map obs) {a}) a :=
      (Measure.tsum_indicator_apply_singleton _ S hS).symm
    _ = ∑' a, ENNReal.ofReal (if proj a = b then
        DetStructures.MarkovFunctions.pathWeight ν P a else 0) := by
      apply tsum_congr
      intro a
      by_cases ha : proj a = b <;> simp [S, ha, hd]
    _ = ENNReal.ofReal (DetStructures.MarkovFunctions.pathWeight
        (DetStructures.countingPushforward π ν) Q b) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => by
        split_ifs <;> first | exact hw.1 _ | exact le_rfl) hsfiltered]
      congr 1
    _ = _ := by
      apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp
      have he : DetStructures.countingPushforward π ν = DetStructures.matrixPower q (k 0) (π x) := by
        funext a
        exact DetStructures.matrixPower_lumping hp hq π hlump _ _ _
      rw [he, ENNReal.toReal_ofReal]
      · simpa [measureReal_def, DetStructures.Path.FDDEvent,
          DetStructures.MarkovFunctions.pathWeight, Q, funext_iff] using
          (DetStructures.Path.trajectoryMeasure_fdd_real q hq (π x) k hk b).symm
      · exact (DetStructures.MarkovFunctions.pathWeight_countingProbability
          (DetStructures.matrixPower_countingProbability hq _ _) Q
          (fun _ => DetStructures.matrixPower_countingProbability hq _)).1 b


def pathPrefix {N : ℕ} (ω : ℕ → Array (N + 1)) : ℕ → Array N :=
  fun t => arrayPrefix (ω t)

theorem measurable_pathPrefix (N : ℕ) : Measurable (@pathPrefix N) :=
  Measurable.of_eval fun t => (measurable_of_countable arrayPrefix).comp (measurable_pi_apply t)

/-- The actual finite-depth path measures are projectively consistent. -/
theorem finitePathMeasure_prefix (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    (finitePathMeasure a steps hsteps (N+1)).map pathPrefix =
      finitePathMeasure a steps hsteps N := by
  have h := trajectoryMeasure_lumping (timedStep a steps) (timedStep a steps)
    (timedStep_countingProbability a steps hsteps) (timedStep_countingProbability a steps hsteps)
    (fun z : ℕ × Array (N+1) => (z.1,arrayPrefix z.2))
    (timedStep_lumping a steps hsteps N) (0,packed (N+1))
  have hp : arrayPrefix (packed (N+1)) = packed N := rfl
  rw [hp] at h
  unfold finitePathMeasure finiteTimedMeasure
  rw [Measure.map_map (measurable_pathPrefix N) (by fun_prop)]
  rw [← h, Measure.map_map (by fun_prop) (by
    exact Measurable.of_eval fun t => (measurable_of_countable
      (fun z : ℕ × Array (N+1) => (z.1,arrayPrefix z.2))).comp (measurable_pi_apply t))]
  rfl

instance arrayNonempty (N : ℕ) : Nonempty (Array N) := ⟨packed N⟩

open Preorder
/-- Tower coordinate `N` is the whole legal depth-`N` discrete trajectory. -/
abbrev TraceDepthTrajectory := (N : ℕ) → (ℕ → Array N)

                                                                                
                                                                                
                                                                                    
def discreteDepthExtension (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    Kernel ((ℕ → Array N)) ((ℕ → Array (N + 1))) :=
  condDistrib id ((@pathPrefix N)) (finitePathMeasure a steps hsteps (N + 1))

instance discreteDepthExtension_isMarkovKernel (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    IsMarkovKernel (discreteDepthExtension a steps hsteps N) := by
  unfold discreteDepthExtension
  infer_instance

def discreteDepthKernel (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    Kernel ((i : Finset.Iic N) → (ℕ → Array i.val)) ((ℕ → Array (N + 1))) :=
  (discreteDepthExtension a steps hsteps N).comap (fun x => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance discreteDepthKernel_isMarkovKernel (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    IsMarkovKernel (discreteDepthKernel a steps hsteps N) := by
  unfold discreteDepthKernel
  infer_instance

theorem discreteDepthKernel_apply (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ)
    (x : (i : Finset.Iic N) → (ℕ → Array i.val)) :
    discreteDepthKernel a steps hsteps N x =
      discreteDepthExtension a steps hsteps N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) := rfl

def discreteDepthMeasure (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) : Measure TraceDepthTrajectory :=
  Kernel.trajMeasure (finitePathMeasure a steps hsteps 0) (discreteDepthKernel a steps hsteps)

instance discreteDepthMeasure_isProbabilityMeasure (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) :
    IsProbabilityMeasure (discreteDepthMeasure a steps hsteps) := by
  unfold discreteDepthMeasure
  infer_instance

theorem discreteDepthExtension_comp (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    discreteDepthExtension a steps hsteps N ∘ₘ finitePathMeasure a steps hsteps N =
      finitePathMeasure a steps hsteps (N + 1) := by
  have h := condDistrib_comp_map (μ := finitePathMeasure a steps hsteps (N + 1))
    (X := (@pathPrefix N)) (Y := id) (measurable_pathPrefix N).aemeasurable aemeasurable_id
  rw [finitePathMeasure_prefix a steps hsteps N, Measure.map_id] at h
  exact h

theorem discreteDepthMeasure_succ (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    (discreteDepthMeasure a steps hsteps).map (fun x => x (N + 1)) =
      discreteDepthExtension a steps hsteps N ∘ₘ
        (discreteDepthMeasure a steps hsteps).map (fun x => x N) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun N => ℕ → Array N) (μ₀ := finitePathMeasure a steps hsteps 0) (κ := discreteDepthKernel a steps hsteps) (a := N)
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hs
  change discreteDepthKernel a steps hsteps N ∘ₘ
      (discreteDepthMeasure a steps hsteps).map (frestrictLe N) =
    (discreteDepthMeasure a steps hsteps).map (fun x => x (N + 1)) at hs
  rw [← hs]
  change ((discreteDepthMeasure a steps hsteps).map (frestrictLe N)).bind
      (fun x => discreteDepthExtension a steps hsteps N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)) =
    ((discreteDepthMeasure a steps hsteps).map (fun x => x N)).bind (discreteDepthExtension a steps hsteps N)
  have hb := Measure.bind_map
    (m := (discreteDepthMeasure a steps hsteps).map (frestrictLe N))
    (f := fun x : (i : Finset.Iic N) → (ℕ → Array i.val) => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (g := discreteDepthExtension a steps hsteps N)
    (measurable_pi_apply _).aemeasurable (discreteDepthExtension a steps hsteps N).aemeasurable
  rw [← hb, Measure.map_map
    (g := fun x : (i : Finset.Iic N) → (ℕ → Array i.val) => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (f := (frestrictLe N : TraceDepthTrajectory → _))
    (measurable_pi_apply _) (measurable_frestrictLe N)]
  rfl

theorem discreteDepthMeasure_marginal (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    (discreteDepthMeasure a steps hsteps).map (fun x => x N) = finitePathMeasure a steps hsteps N := by
  induction N with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    have ha : ({a} : Set ((ℕ → Array 0))) = Set.univ := by
      ext b
      simp [Subsingleton.elim b a]
    simp only [ha, measure_univ]
  | succ N ih => rw [discreteDepthMeasure_succ, ih, discreteDepthExtension_comp a steps hsteps]

theorem discreteDepthMeasure_coherent_step (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (N : ℕ) :
    ∀ᵐ x ∂discreteDepthMeasure a steps hsteps, (@pathPrefix N) (x (N + 1)) = x N := by
  have hjoint : finitePathMeasure a steps hsteps N ⊗ₘ discreteDepthExtension a steps hsteps N =
      (finitePathMeasure a steps hsteps (N + 1)).map (fun b => ((@pathPrefix N) b, b)) := by
    have h := compProd_map_condDistrib (μ := finitePathMeasure a steps hsteps (N + 1))
      (X := (@pathPrefix N)) (Y := id) (measurable_pathPrefix N).aemeasurable aemeasurable_id
    rw [finitePathMeasure_prefix a steps hsteps N] at h
    exact h
  have hext : ∀ᵐ z ∂finitePathMeasure a steps hsteps N ⊗ₘ discreteDepthExtension a steps hsteps N,
      (@pathPrefix N) z.2 = z.1 := by
    rw [hjoint]
    apply (ae_map_iff (f := fun b : (ℕ → Array (N + 1)) => ((@pathPrefix N) b, b))
      (p := fun z : (ℕ → Array N) × (ℕ → Array (N + 1)) => (@pathPrefix N) z.2 = z.1)
      ((measurable_pathPrefix N).prod measurable_id).aemeasurable
      (measurableSet_eq_fun ((measurable_pathPrefix N).comp measurable_snd) measurable_fst)).2
    exact Filter.Eventually.of_forall (fun _ => rfl)
  have hcond := Measure.ae_ae_of_ae_compProd hext
  have hpref : ((discreteDepthMeasure a steps hsteps).map (frestrictLe N)).map
      (fun x : (i : Finset.Iic N) → (ℕ → Array i.val) =>
        x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) = finitePathMeasure a steps hsteps N := by
    rw [Measure.map_map
    (g := fun x : (i : Finset.Iic N) → (ℕ → Array i.val) => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (f := (frestrictLe N : TraceDepthTrajectory → _))
    (measurable_pi_apply _) (measurable_frestrictLe N)]
    exact discreteDepthMeasure_marginal a steps hsteps N
  have hcond' : ∀ᵐ x ∂(discreteDepthMeasure a steps hsteps).map (frestrictLe N),
      ∀ᵐ y ∂discreteDepthKernel a steps hsteps N x, (@pathPrefix N) y = x ⟨N, Finset.mem_Iic.mpr le_rfl⟩ := by
    simp only [discreteDepthKernel_apply]
    have hcondmap : ∀ᵐ b ∂((discreteDepthMeasure a steps hsteps).map (frestrictLe N)).map
        (fun x : (i : Finset.Iic N) → (ℕ → Array i.val) => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩),
        ∀ᵐ y ∂discreteDepthExtension a steps hsteps N b, (@pathPrefix N) y = b := by
      rw [hpref]
      exact hcond
    exact ae_of_ae_map
      (μ := (discreteDepthMeasure a steps hsteps).map (frestrictLe N))
      (p := fun b : (ℕ → Array N) => ∀ᵐ y ∂discreteDepthExtension a steps hsteps N b, (@pathPrefix N) y = b)
      (f := fun x : (i : Finset.Iic N) → (ℕ → Array i.val) => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _).aemeasurable hcondmap
  have hprod := Measure.ae_compProd_of_ae_ae
    (p := fun z : ((i : Finset.Iic N) → (ℕ → Array i.val)) × (ℕ → Array (N + 1)) =>
      (@pathPrefix N) z.2 = z.1 ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (measurableSet_eq_fun ((measurable_pathPrefix N).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)) hcond'
  rw [discreteDepthMeasure,
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hprod
  exact ae_of_ae_map (by fun_prop) hprod

theorem discreteDepthMeasure_coherent (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) :
    ∀ᵐ x ∂discreteDepthMeasure a steps hsteps, ∀ N : ℕ, (@pathPrefix N) (x (N + 1)) = x N := by
  rw [ae_all_iff]
  exact discreteDepthMeasure_coherent_step a steps hsteps


/-- A tower is coherent when every adjacent depth gives exactly the same
lower rows for the whole discrete-time trajectory. -/
def Coherent (x : TraceDepthTrajectory) : Prop := ∀ N, pathPrefix (x (N+1)) = x N

theorem measurableSet_coherent : MeasurableSet {x : TraceDepthTrajectory | Coherent x} := by
  simp only [Coherent, Set.ofPred_forall]
  exact MeasurableSet.iInter fun N => measurableSet_eq_fun
    ((measurable_pathPrefix N).comp (measurable_pi_apply (N+1))) (measurable_pi_apply N)

private theorem coherent_row {x : TraceDepthTrajectory} (hx : Coherent x)
    (t n N : ℕ) (hn : n < N) :
    (x N t).val ⟨n,hn⟩ = (x (n+1) t).val (Fin.last n) := by
  induction N, (show n+1 ≤ N by omega) using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have h := congrArg (fun ω : ℕ → Array N => (ω t).val ⟨n,by omega⟩) (hx N)
    change (x (N+1) t).val ⟨n,hn⟩ = (x N t).val ⟨n,by omega⟩ at h
    exact h.trans (ih (by omega))

def towerData (x : TraceDepthTrajectory) (t : ℕ) (n : ℕ) : Fin (n+1) → ℕ :=
  (x (n+1) t).val (Fin.last n)

private theorem truncate_towerData {x : TraceDepthTrajectory} (hx : Coherent x)
    (t N : ℕ) : truncateRaw (towerData x t) N = (x N t).val := by
  funext n
  exact (coherent_row hx t n.val N n.isLt).symm

def packedInfinite : InfiniteArray where
  data _ i := i.val
  legal N := (packed N).property

                                                                             
                                                                               
def depthPathToArray (x : TraceDepthTrajectory) (t : ℕ) : InfiniteArray :=
  if hx : Coherent x then
    { data := towerData x t
      legal := fun N => by rw [truncate_towerData hx]; exact (x N t).property }
  else packedInfinite

theorem truncate_depthPathToArray {x : TraceDepthTrajectory} (hx : Coherent x)
    (t N : ℕ) : (depthPathToArray x t).truncate N = x N t := by
  apply Subtype.ext
  simp only [depthPathToArray, dite_eq_left hx, InfiniteArray.truncate]
  exact truncate_towerData hx t N

theorem measurable_depthPathToArray : Measurable depthPathToArray := by
  apply Measurable.of_eval
  intro t
  apply measurable_iff_comap_le.mpr
  change (⨆ N : ℕ, MeasurableSpace.comap (fun z : InfiniteArray => z.truncate N) ⊤).comap
    (fun x => depthPathToArray x t) ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro N
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  have he : (fun x : TraceDepthTrajectory => (depthPathToArray x t).truncate N) =
      fun x => if Coherent x then x N t else packed N := by
    funext x
    by_cases hx : Coherent x
    · simp [hx, truncate_depthPathToArray hx]
    · simp only [depthPathToArray, dite_eq_right hx, ite_eq_right hx]
      exact Subtype.ext rfl
  rw [show (fun z : InfiniteArray => z.truncate N) ∘ (fun x => depthPathToArray x t) =
    (fun x : TraceDepthTrajectory => (depthPathToArray x t).truncate N) from rfl, he]
  exact Measurable.ite measurableSet_coherent
    ((measurable_pi_apply t).comp (measurable_pi_apply N)) measurable_const

/-- The actual infinite-depth packed discrete array path probability law
for any admissible mixed Bernoulli/geometric schedule. -/
def packedDiscretePathMeasure (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) : Measure (ℕ → InfiniteArray) :=
  (discreteDepthMeasure a steps hsteps).map depthPathToArray

instance packedDiscretePathMeasure_probability (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) :
    IsProbabilityMeasure (packedDiscretePathMeasure a steps hsteps) := by
  unfold packedDiscretePathMeasure
  infer_instance


private theorem measurable_arrayTruncate (N : ℕ) :
    Measurable (fun z : InfiniteArray => z.truncate N) :=
  measurable_iff_comap_le.mpr (le_iSup (fun M : ℕ =>
    MeasurableSpace.comap (fun z : InfiniteArray => z.truncate M) ⊤) N)

/-- The infinite-depth measure has exactly the packed finite-history
weights defined from source updates (4) and (5). -/
theorem packedDiscretePathMeasure_law (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) :
    PackedArrayPathLaw (fun _ => arrayDiscrete a steps) (packedDiscretePathMeasure a steps hsteps) := by
  refine ⟨inferInstance, ?_⟩
  intro N m times states htimes _
  have hmeas : MeasurableSet {z : ℕ → InfiniteArray | ∀ i,
      (z (times i)).truncate N = states i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_arrayTruncate N).comp (measurable_pi_apply _)) measurable_const
  rw [packedDiscretePathMeasure, Measure.map_apply measurable_depthPathToArray hmeas]
  have he : depthPathToArray ⁻¹' {z : ℕ → InfiniteArray | ∀ i,
      (z (times i)).truncate N = states i} =ᵐ[discreteDepthMeasure a steps hsteps]
      (fun x : TraceDepthTrajectory => x N) ⁻¹' {z | ∀ i, z (times i) = states i} := by
    filter_upwards [discreteDepthMeasure_coherent a steps hsteps] with x hx
    simp only [mem_preimage, mem_ofPred_eq]
    simp only [truncate_depthPathToArray hx]
  rw [measure_congr he, ← Measure.map_apply (measurable_pi_apply N) (by measurability),
    discreteDepthMeasure_marginal]
  exact finitePathMeasure_fdd a steps hsteps N m times states htimes.monotone

end DiscreteArrayProcess
end InhomogeneousModels
