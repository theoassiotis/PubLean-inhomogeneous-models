module

public import KM.Graphical.DualBirthDeathLaw
public import KM.Graphical.FullPastFlowFactorization
public import KM.Graphical.RandomMapComposition

                                                                           
                                                                        
                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.DualBackwardFDD
open InfiniteFlow DualInfiniteFlow FullPastFlowFactorization FlowShift PoissonSkeleton
open DualBirthDeathLaw

/-- Literal live inverse cut, with empty cut assigned the cemetery -1. -/
def liveCut (F : ℤ → ℤ) (y : ℤ) : ℤ :=
  if {x : ℤ | 0 ≤ x ∧ F x ≤ y}.Nonempty then sSup {x : ℤ | 0 ≤ x ∧ F x ≤ y} else -1

/-- A countable supremum representation, including empty and unbounded cuts,
for the actual totalized integer supremum. -/
theorem liveCut_eq_iSup (F : ℤ → ℤ) (y : ℤ) :
    liveCut F y = ⨆ n : ℕ, if F (n : ℤ) ≤ y then (n : ℤ) else -1 := by
  let S : Set ℤ := {x | 0 ≤ x ∧ F x ≤ y}
  let g : ℕ → ℤ := fun n => if F (n : ℤ) ≤ y then (n : ℤ) else -1
  by_cases hn : S.Nonempty
  · rw [liveCut, ite_eq_left hn]
    change sSup S = sSup (Set.range g)
    by_cases hb : BddAbove S
    · have hs : sSup S ∈ S := Int.csSup_mem hn hb
      have hg : IsGreatest (Set.range g) (sSup S) := by
        constructor
        · refine ⟨(sSup S).toNat, ?_⟩
          dsimp [g]
          rw [Int.toNat_of_nonneg hs.1, ite_eq_left hs.2]
        · rintro z ⟨n,rfl⟩
          dsimp [g]
          split_ifs with h
          · exact le_csSup hb ⟨Int.natCast_nonneg n,h⟩
          · have hs0 : 0 ≤ sSup S := hs.1
            omega
      exact hg.csSup_eq.symm
    · have hg : ¬ BddAbove (Set.range g) := by
        rintro ⟨b,hb'⟩
        apply hb
        refine ⟨b, ?_⟩
        intro x hx
        have h := hb' (Set.mem_range_self x.toNat)
        dsimp [g] at h
        rwa [Int.toNat_of_nonneg hx.1, ite_eq_left hx.2] at h
      rw [Int.csSup_of_not_bddAbove hb, Int.csSup_of_not_bddAbove hg]
  · have hg : g = fun _ => (-1 : ℤ) := by
      funext n
      have h : ¬ F (n : ℤ) ≤ y := fun h => hn ⟨n,Int.natCast_nonneg n,h⟩
      simp [g,h]
    change (if S.Nonempty then sSup S else -1) = sSup (Set.range g)
    rw [ite_eq_right hn, hg]
    simp

theorem liveCut_measurable (y : ℤ) : Measurable (fun F : ℤ → ℤ => liveCut F y) := by
  simp_rw [liveCut_eq_iSup]
  apply Measurable.iSup
  intro n
  exact measurable_const.ite (measurableSet_le (measurable_pi_apply (n : ℤ)) measurable_const)
    measurable_const

/-- Decode the live half-line and the cemetery into the existing killed state. -/
def decode (z : ℤ) : BoundedPaths.State := if 0 ≤ z then some z.toNat else none

theorem decode_measurable : Measurable decode := measurable_of_countable _

@[simp] theorem decode_embed (a : BoundedPaths.State) : decode (embed a) = a := by
  cases a <;> simp [decode,embed]

theorem embed_decode (z : ℤ) (hz : -1 ≤ z) : embed (decode z) = z := by
  by_cases h : 0 ≤ z
  · simp [decode,h,embed,Int.toNat_of_nonneg h]
  · have he : z = -1 := by omega
    subst z
    simp [decode,embed]

/-- The actual backward dual in the killed countable state space. -/
def dualState (R : Rates) (s t : ℝ) (a : BoundedPaths.State) (ω : Sample) : BoundedPaths.State :=
  decode (dualFlow R s t (embed a) ω)

theorem dualState_measurable (R : Rates) (s t : ℝ) (a : BoundedPaths.State) :
    Measurable (dualState R s t a) := decode_measurable.comp (dualFlow_measurable R s t (embed a))

theorem embed_dualState (E : BoundedPaths.Environment) (s t : ℝ) (a : BoundedPaths.State) (ω : Sample) :
    embed (dualState E.rates s t a ω) = dualFlow E.rates s t (embed a) ω := by
  apply embed_decode
  apply dualFlow_ge_cemetery E
  cases a <;> simp only [embed] <;> omega

/-- Actual backward composition in the killed state coordinates. -/
theorem dualState_comp (E : BoundedPaths.Environment) {ω : Sample} (hg : DualInfiniteFlow.Good E.rates ω)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (a : BoundedPaths.State) :
    dualState E.rates s t a ω = dualState E.rates s u (dualState E.rates u t a ω) ω := by
  apply embed_injective
  rw [embed_dualState, embed_dualState, embed_dualState,
    dualFlow_comp hg hsu hut]


/-- Measurable past inverse-cut map, expressed using only the actual primal
flow history through u. -/
def pastFactor (s u : ℝ≥0) (hsu : s ≤ u) (F : FullPastSpace u) : BoundedPaths.State → BoundedPaths.State :=
  fun a => decode (liveCut (F ⟨s,hsu⟩ ⟨u,le_rfl⟩) (embed a))

theorem pastFactor_measurable (s u : ℝ≥0) (hsu : s ≤ u) : Measurable (pastFactor s u hsu) := by
  apply Measurable.of_eval
  intro a
  exact decode_measurable.comp ((liveCut_measurable (embed a)).comp
    ((measurable_pi_apply _).comp (measurable_pi_apply _)))

/-- Measurable future inverse cut, expressed using only the actual shifted
future primal flow field. -/
def futureFactor (v : ℝ≥0) (G : ℝ≥0 → ℝ≥0 → ℤ → ℤ) : BoundedPaths.State → BoundedPaths.State :=
  fun a => decode (liveCut (G 0 v) (embed a))

theorem futureFactor_measurable (v : ℝ≥0) : Measurable (futureFactor v) := by
  apply Measurable.of_eval
  intro a
  exact decode_measurable.comp ((liveCut_measurable (embed a)).comp
    ((measurable_pi_apply v).comp (measurable_pi_apply (0 : ℝ≥0))))

/-- The literal past inverse cut agrees with the actual backward dual on
the common good event, including its empty-cut/cemetery case. -/
theorem pastFactor_eq (E : BoundedPaths.Environment) (s u : ℝ≥0) (hsu : s ≤ u)
    {ω : Sample} (hg : DualInfiniteFlow.Good E.rates ω) :
    pastFactor s u hsu (fullPastFlowMap E.rates u ω) =
      fun a => dualState E.rates s u a ω := by
  funext a
  change decode (halfLineInverseCut E.rates s u (embed a) ω) = _
  have hy : (-1 : ℤ) ≤ embed a := by cases a <;> dsimp [embed] <;> omega
  exact congrArg decode (halfLineInverseCut_eq_dualFlow E hg s u hy)

theorem futureFactor_eq (E : BoundedPaths.Environment) (u v : ℝ≥0)
    {ω : Sample} (hg : DualInfiniteFlow.Good E.rates ω) :
    futureFactor v (shiftedPositiveFlowMap E.rates u ω) =
      fun a => dualState E.rates u ((u : ℝ)+v) a ω := by
  funext a
  change decode (liveCut (fun x => flow E.rates ((u : ℝ)+0) ((u : ℝ)+v) x ω) (embed a)) = _
  rw [add_zero]
  change decode (halfLineInverseCut E.rates u ((u : ℝ)+v) (embed a) ω) = _
  have hy : (-1 : ℤ) ≤ embed a := by cases a <;> dsimp [embed] <;> omega
  exact congrArg decode (halfLineInverseCut_eq_dualFlow E hg u ((u : ℝ)+v) hy)

/-- The actual past dual map is independent of the entire actual future
primal flow field, as a proved consequence of inverse-cut factorization. -/
theorem pastDualMap_indep_futureFlow (E : BoundedPaths.Environment) (s u : ℝ≥0) (hsu : s ≤ u) :
    IndepFun (fun ω : Sample => fun a => dualState E.rates s u a ω)
      (shiftedPositiveFlowMap E.rates u) (law E.rates) := by
  have hi := (fullPastFlow_indep_futureFlow E u).comp (pastFactor_measurable s u hsu) measurable_id
  apply hi.congr _ Filter.EventuallyEq.rfl
  filter_upwards [DualInfiniteFlow.ae_good E] with ω hg
  exact pastFactor_eq E s u hsu hg

/-- Independence required for the reverse-order random-map composition. -/
theorem pastDualMap_indep_futureState (E : BoundedPaths.Environment) (s u : ℝ≥0)
    (hsu : s ≤ u) (v : ℝ≥0) (a : BoundedPaths.State) :
    IndepFun (fun ω : Sample => fun b => dualState E.rates s u b ω)
      (dualState E.rates u ((u : ℝ)+v) a) (law E.rates) := by
  have hi := (pastDualMap_indep_futureFlow E s u hsu).comp measurable_id
    ((measurable_pi_apply a).comp (futureFactor_measurable v))
  apply hi.congr Filter.EventuallyEq.rfl
  filter_upwards [DualInfiniteFlow.ae_good E] with ω hg
  exact congrFun (futureFactor_eq E u v hg) a


/-- Actual two-step backward event factorization, derived from the independent
past dual map and future dual endpoint, rather than an assumed Markov property. -/
theorem two_step_graphical (E : BoundedPaths.Environment) (s u : ℝ≥0) (hsu : s ≤ u)
    (v : ℝ≥0) (y a b : BoundedPaths.State) :
    law E.rates {ω | dualState E.rates u ((u : ℝ)+v) y ω = a ∧
      dualState E.rates s ((u : ℝ)+v) y ω = b} =
        law E.rates {ω | dualState E.rates u ((u : ℝ)+v) y ω = a} *
          law E.rates {ω | dualState E.rates s u a ω = b} := by
  have hi := ((pastDualMap_indep_futureState E s u hsu v y).symm.comp
    measurable_id (measurable_pi_apply a)).measure_inter_preimage_eq_mul
      {a} {b} (measurableSet_singleton a) (measurableSet_singleton b)
  have he : {ω | dualState E.rates u ((u : ℝ)+v) y ω = a ∧
      dualState E.rates s ((u : ℝ)+v) y ω = b} =ᵐ[law E.rates]
        ({ω | dualState E.rates u ((u : ℝ)+v) y ω = a} ∩
          {ω | dualState E.rates s u a ω = b}) := by
    filter_upwards [DualInfiniteFlow.ae_good E] with ω hg
    have hc := dualState_comp E hg (s := (s : ℝ)) (u := (u : ℝ))
      (t := (u : ℝ)+v) hsu (le_add_of_nonneg_right v.2) y
    apply propext
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨ha,by rwa [hc,ha] at hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,by rwa [hc,ha]⟩
  rw [measure_congr he]
  exact hi

/-- The actual backward state has exactly the killed bounded-chain row law,
for both live and cemetery initial states and all nonnegative durations. -/
theorem dualState_mass (E : BoundedPaths.Environment) (s t : ℝ≥0) (a b : BoundedPaths.State) :
    law E.rates {ω | dualState E.rates s ((s : ℝ)+t) a ω = b} =
      ENNReal.ofReal (BoundedPaths.kernel E true t a b) := by
  have he : {ω | dualState E.rates s ((s : ℝ)+t) a ω = b} =
      {ω | dualFlow E.rates s ((s : ℝ)+t) (embed a) ω = embed b} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [← embed_dualState E s ((s : ℝ)+t) a ω, h]
    · intro h
      apply embed_injective
      rwa [embed_dualState E s ((s : ℝ)+t) a ω]
  rw [he]
  have hmap := Measure.map_apply (μ := law E.rates) (dualFlow_measurable E.rates s ((s : ℝ)+t) (embed a))
    (measurableSet_singleton (embed b))
  change law E.rates ((dualFlow E.rates s ((s : ℝ)+t) (embed a)) ⁻¹' {embed b}) = _
  rw [← hmap]
  change SiegmundFlow.dualTransition E.rates s ((s : ℝ)+t) (embed a) {embed b} = _
  rw [DualBirthDeathLaw.dualTransition_from_zero E s s.2 t (embed a)]
  have hLaw : SiegmundFlow.dualTransition E.rates 0 t (embed a) =
      (BoundedPaths.pathLaw E true a).map (fun ω => embed (BoundedPaths.process t ω)) := by
    cases a with
    | none => exact dualTransition_cemetery_eq_embedded E t t.2
    | some n => exact dualTransition_eq_endpointLaw E t t.2 n
  rw [hLaw, Measure.map_apply (embedded_process_measurable t) (measurableSet_singleton (embed b))]
  have hpre : (fun ω => embed (BoundedPaths.process t ω)) ⁻¹' {embed b} =
      {ω | BoundedPaths.process t ω = b} := by
    ext ω
    exact embed_injective.eq_iff
  rw [hpre]
  exact BoundedDuality.pathLaw_singleton E true t t.2 a b

/-- Actual two-step backward FDD equals the killed birth--death product,
including visits to and persistence in the cemetery. -/
theorem two_step_killed (E : BoundedPaths.Environment) (s u : ℝ≥0) (hsu : s ≤ u)
    (v : ℝ≥0) (y a b : BoundedPaths.State) :
    law E.rates {ω | dualState E.rates u ((u : ℝ)+v) y ω = a ∧
      dualState E.rates s ((u : ℝ)+v) y ω = b} =
        ENNReal.ofReal (BoundedPaths.kernel E true v y a) *
          ENNReal.ofReal (BoundedPaths.kernel E true (u-s) a b) := by
  rw [two_step_graphical E s u hsu v y a b, dualState_mass E u v y a]
  have h := dualState_mass E s (u-s) a b
  have hu : (s : ℝ)+(u-s : ℝ≥0) = u := by rw [NNReal.coe_sub hsu]; ring
  rw [hu] at h
  rw [h, NNReal.coe_sub hsu]

end KM.Graphical.DualBackwardFDD
