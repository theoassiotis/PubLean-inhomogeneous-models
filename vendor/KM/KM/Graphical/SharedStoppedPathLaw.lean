module

public import KM.Graphical.SharedStoppedPathMarkov

/-! Whole-law equality on the evaluation sigma algebra. The actual same-clock
coalescing row and the actual separately driven row give the same law once
both are killed at their first loss of strict order or liveness. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal

namespace KM.Graphical.SharedStoppedPath
open AdmissibleKilledProcess (chamberLive liveChamber_chamberLive process_before)
open AdmissibleKilledMarkov (past KilledPastSpace)
open AdmissibleKilledCemeteryMarkov (history history_mass_succ kernel pathLaw)
open UnboundedKilledPaths (chamberIntegers)

private theorem history_eq (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x : Chamber R.lattice n) (T : ℕ → ℝ≥0) (hT : Monotone T)
    (a : ℕ → AdmissibleKilledProcess.State R n) (m : ℕ) :
    cadlagLaw R dual x (history R T a m) =
      pathLaw R dual (some (chamberLive x)) (history R T a m) := by
  induction m with
  | zero =>
    have he : history R T a 0 = {f | PathSpace.eval (T 0) f = a 0} := by
      ext f
      change (∀ j : Fin 1, _) ↔ _
      exact Fin.forall_fin_one
    rw [he, endpoint_eq_independent R hA dual x (T 0) (T 0).2, pathLaw, liveChamber_chamberLive]
  | succ m ih =>
    let s := T m
    let t := T (m+1)-T m
    have hst : s+t = T (m+1) := add_tsub_cancel_of_le (hT (Nat.le_succ m))
    have hb (j : Fin (m+1)) : T j ≤ s := hT (by have := j.isLt; omega)
    let C : Set (KilledPastSpace R n s) := {p | ∀ j : Fin (m+1), p ⟨T j, hb j⟩ = a j}
    have hC : MeasurableSet C := by
      dsimp only [C]
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have h := past_bridge R hA dual s t x (a m) (a (m+1)) C hC
    have hright : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
        past R s f ∈ C ∧ PathSpace.eval s f = a m} = history R T a m := by
      ext f
      change ((∀ j : Fin (m+1), PathSpace.eval (T j) f = a j) ∧
        PathSpace.eval s f = a m) ↔ (∀ j : Fin (m+1), PathSpace.eval (T j) f = a j)
      exact ⟨And.left, fun hf => ⟨hf, hf ⟨m, Nat.lt_succ_self m⟩⟩⟩
    have hleft : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
        past R s f ∈ C ∧ PathSpace.eval s f = a m ∧ PathSpace.eval ((s : ℝ)+t) f = a (m+1)} =
        history R T a (m+1) := by
      ext f
      simp only [mem_ofPred_eq, ← and_assoc]
      have htime : (s : ℝ)+t = (T (m+1) : ℝ) := by exact_mod_cast hst
      have hh : (past R s f ∈ C ∧ PathSpace.eval s f = a m) =
          (∀ j : Fin (m+1), PathSpace.eval (T j) f = a j) :=
        congrArg (fun S => f ∈ S) hright
      rw [htime, hh]
      exact (Fin.forall_fin_succ' (P := fun j : Fin ((m+1)+1) =>
        PathSpace.eval (T j) f = a j)).symm
    rw [hleft,hright,ih] at h
    exact h.trans (history_mass_succ R hA dual (some (chamberLive x)) T hT a m).symm

/-- All finite lists of ordered nonnegative evaluations have equal masses
for the two actual laws, including repeated times and cemetery outcomes. -/
theorem fdd_eq (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n m : ℕ} (x : Chamber R.lattice n) (T : Fin (m+1) → ℝ≥0) (hT : Monotone T)
    (a : Fin (m+1) → AdmissibleKilledProcess.State R n) :
    cadlagLaw R dual x {f | ∀ j : Fin (m+1), PathSpace.eval (T j) f = a j} =
      AdmissibleKilledProcess.cadlagLaw R dual x {f | ∀ j : Fin (m+1), PathSpace.eval (T j) f = a j} := by
  let c : ℕ → Fin (m+1) := fun j => ⟨min j m, by omega⟩
  have hc : Monotone c := fun _ _ hij => min_le_min_right m hij
  have h := history_eq R hA dual x (T ∘ c) (hT.comp hc) (a ∘ c) m
  have he : history R (T ∘ c) (a ∘ c) m = {f | ∀ j : Fin (m+1), PathSpace.eval (T j) f = a j} := by
    ext f
    apply forall_congr'
    intro j
    have hj : c j = j := Fin.ext (min_eq_left (by have := j.isLt; omega))
    simp only [Function.comp_apply,hj]
  simpa only [he, pathLaw, liveChamber_chamberLive] using h

private theorem forget_eq_clamped {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [TopologicalSpace α] (μ : Measure Ω) (f : Ω → PathSpace.Space α) (hf : Measurable f)
    (hbefore : ∀ ω t, t ≤ 0 → PathSpace.eval t (f ω) = PathSpace.eval 0 (f ω)) :
    (μ.map f).map (Subtype.val : PathSpace.Space α → ℝ → α) =
      ((μ.map f).map (fun g (t : ℝ≥0) => PathSpace.eval t g)).map
        (fun v (t : ℝ) => v t.toNNReal) := by
  have hrestrict : Measurable (fun (g : PathSpace.Space α) (t : ℝ≥0) => PathSpace.eval t g) :=
    Measurable.of_eval fun t => PathSpace.measurable_eval t
  have hextend : Measurable (fun (v : ℝ≥0 → α) (t : ℝ) => v t.toNNReal) :=
    Measurable.of_eval fun t => measurable_pi_apply t.toNNReal
  rw [Measure.map_map hrestrict hf, Measure.map_map hextend (hrestrict.comp hf),
    Measure.map_map measurable_subtype_coe hf]
  congr 1
  funext ω t
  change PathSpace.eval t (f ω) = PathSpace.eval (t.toNNReal : ℝ) (f ω)
  by_cases ht : 0 ≤ t
  · rw [Real.coe_toNNReal _ ht]
  · have ht' := (lt_of_not_ge ht).le
    rw [Real.toNNReal_of_nonpos ht', NNReal.coe_zero, hbefore ω t ht']

/-- The actual stopped shared law is the actual collision-killed independent
law on the whole real-time càdlàg evaluation space. -/
theorem cadlagLaw_eq_independent (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x : Chamber R.lattice n) :
    cadlagLaw R dual x = AdmissibleKilledProcess.cadlagLaw R dual x := by
  let read (f : PathSpace.Space (AdmissibleKilledProcess.State R n)) (t : ℝ≥0) :=
    PathSpace.eval t f
  have hm : Measurable read := Measurable.of_eval fun t => PathSpace.measurable_eval t
  have hnonneg : (cadlagLaw R dual x).map read =
      (AdmissibleKilledProcess.cadlagLaw R dual x).map read := by
    apply IndependentKilledFinite.ordered_eval_law_eq _ _ _ _ hm hm
    intro m T hT a
    simp only [funext_iff]
    exact fdd_eq R hA dual x T hT a
  have hforget : (cadlagLaw R dual x).map Subtype.val =
      (AdmissibleKilledProcess.cadlagLaw R dual x).map Subtype.val := by
    have hs := forget_eq_clamped (law (activeRates R dual)) (killedMap R dual x)
      (killedMap_measurable R dual x) (fun ω t ht => process_before (rowMap R dual x ω) ht)
    have hi := forget_eq_clamped (AdmissibleIndependentPaths.clockLaw R dual n)
      (AdmissibleKilledMarkov.killedMap R dual x) (AdmissibleKilledMarkov.killedMap_measurable R dual x)
      (fun ω t ht => process_before (AdmissibleIndependentPaths.cadlagPathMap R dual
        (chamberIntegers x) ω) ht)
    rw [← cadlagLaw] at hs
    rw [← AdmissibleKilledMarkov.cadlagLaw_eq_map] at hi
    rw [hs, hi]
    exact congrArg (fun μ : Measure (ℝ≥0 → AdmissibleKilledProcess.State R n) =>
      μ.map (fun v (t : ℝ) => v t.toNNReal)) hnonneg
  apply Measure.ext
  intro S hS
  obtain ⟨U,hU,hUS⟩ := hS
  have he := congrArg (fun μ : Measure (ℝ → AdmissibleKilledProcess.State R n) => μ U) hforget
  rw [Measure.map_apply measurable_subtype_coe hU, Measure.map_apply measurable_subtype_coe hU,
    hUS] at he
  exact he

#print axioms fdd_eq
#print axioms cadlagLaw_eq_independent

end KM.Graphical.SharedStoppedPath
