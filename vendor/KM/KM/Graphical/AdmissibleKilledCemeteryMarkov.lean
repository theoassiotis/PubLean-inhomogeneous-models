module

public import KM.Graphical.AdmissibleKilledMarkov

/-! Actual transition kernel and deterministic-time Markov laws for all
live and cemetery initial states. Including the cemetery gives probability
rows and allows repeated cuts and arbitrary killed histories. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace KM.Graphical.AdmissibleKilledCemeteryMarkov
open AdmissibleKilledProcess (cadlagLaw liveChamber chamberLive chamberLive_liveChamber
  liveChamber_chamberLive)
open AdmissibleKilledMarkov
open UnboundedKilledPaths (chamberIntegers)

def constantCemetery (R : Rates) (n : ℕ) :
    PathSpace.Space (AdmissibleKilledProcess.State R n) := ⟨fun _ => none, IsCadlag.const⟩

/-- Actual law from an arbitrary initial state. The cemetery has the
constant cemetery trajectory. -/
def pathLaw (R : Rates) (dual : Bool) {n : ℕ}
    (z : AdmissibleKilledProcess.State R n) :
    Measure (PathSpace.Space (AdmissibleKilledProcess.State R n)) :=
  match z with
  | none => Measure.dirac (constantCemetery R n)
  | some z => cadlagLaw R dual (liveChamber z)

instance pathLaw_probability (R : Rates) (dual : Bool) {n : ℕ}
    (z : AdmissibleKilledProcess.State R n) :
    IsProbabilityMeasure (pathLaw R dual z) := by
  cases z <;> unfold pathLaw <;> infer_instance

/-- The honest kernel uses the actual endpoint law, including the killing
probability in its cemetery column. -/
def kernel (R : Rates) (dual : Bool) {n : ℕ} (t : ℝ≥0)
    (z w : AdmissibleKilledProcess.State R n) : ℝ≥0∞ :=
  pathLaw R dual z {f | PathSpace.eval t f = w}

@[simp] theorem kernel_none (R : Rates) (dual : Bool) {n : ℕ} (t : ℝ≥0)
    (w : AdmissibleKilledProcess.State R n) :
    kernel R dual t none w = if w = none then 1 else 0 := by
  unfold kernel pathLaw
  rw [Measure.dirac_apply' _ (measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const)]
  by_cases h : w = none
  · subst w
    simp [constantCemetery, PathSpace.eval]
  · simp [constantCemetery, PathSpace.eval, h, Ne.symm h]

theorem kernel_tsum (R : Rates) (dual : Bool) {n : ℕ} (t : ℝ≥0)
    (z : AdmissibleKilledProcess.State R n) :
    (∑' w : AdmissibleKilledProcess.State R n, kernel R dual t z w) = 1 := by
  let F (w : AdmissibleKilledProcess.State R n) := {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
    PathSpace.eval t f = w}
  have hm (w : AdmissibleKilledProcess.State R n) : MeasurableSet (F w) :=
    measurableSet_eq_fun (PathSpace.measurable_eval _) measurable_const
  have hd : Pairwise (fun z w : AdmissibleKilledProcess.State R n => Disjoint (F z) (F w)) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.symm.trans hb)
  have hu : ⋃ w, F w = univ := by
    apply eq_univ_of_forall
    intro f
    exact mem_iUnion.mpr ⟨PathSpace.eval t f,rfl⟩
  change (∑' w, pathLaw R dual z (F w)) = 1
  rw [← measure_iUnion hd hm, hu, measure_univ]

/-- The missing live mass is exactly the probability of the cemetery. -/
theorem kernel_cemetery (R : Rates) (dual : Bool) {n : ℕ} (t : ℝ≥0)
    (z : AdmissibleKilledProcess.State R n) :
    kernel R dual t z none = 1 - ∑' y : Chamber R.lattice n,
      kernel R dual t z (some (chamberLive y)) := by
  let F (y : Chamber R.lattice n) := {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
    PathSpace.eval t f = some (chamberLive y)}
  have hm (y : Chamber R.lattice n) : MeasurableSet (F y) :=
    measurableSet_eq_fun (PathSpace.measurable_eval _) measurable_const
  have hd : Pairwise (fun x y : Chamber R.lattice n => Disjoint (F x) (F y)) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro f hx hy
    have he : some (chamberLive x) = some (chamberLive y) := hx.symm.trans hy
    have hh := congrArg liveChamber (Option.some.inj he)
    exact hxy (by simpa only [liveChamber_chamberLive] using hh)
  have hu : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) | PathSpace.eval t f = none} =
      (⋃ y, F y)ᶜ := by
    ext f
    simp only [F, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    cases hh : PathSpace.eval t f with
    | none => simp
    | some a =>
      simp only [reduceCtorEq, false_iff, not_forall, not_not, Option.some.injEq]
      exact ⟨liveChamber a, (chamberLive_liveChamber a).symm⟩
  change pathLaw R dual z {f | PathSpace.eval t f = none} = 1 - ∑' y, pathLaw R dual z (F y)
  rw [hu, measure_compl (MeasurableSet.iUnion hm) (measure_ne_top _ _),
    measure_univ, measure_iUnion hd hm]

theorem ae_cadlagLaw_initial (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x : Chamber R.lattice n) :
    ∀ᵐ f ∂cadlagLaw R dual x, PathSpace.eval 0 f = some (chamberLive x) := by
  rw [cadlagLaw_eq_map, ae_map_iff (killedMap_measurable R dual x).aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [ae_killedMap_eq_observed R hA dual x,
    AdmissibleIndependentPaths.ae_process_cadlag R hA dual (chamberIntegers x)] with ω ho hc
  have hh := ho 0
  rw [NNReal.coe_zero] at hh
  rw [hh]
  apply (observedProcess_eq_some_iff_closed R 0
    (fun u => AdmissibleIndependentPaths.process R dual (chamberIntegers x) u ω)
    hc.isRightContinuous _).mpr
  have he : AdmissibleIndependentPaths.process R dual (chamberIntegers x) 0 ω =
      chamberIntegers x := funext fun i => InfiniteFlow.flow_same_time _ _ _ _
  refine ⟨he, fun u hu hut => ?_⟩
  have hu0 : u = 0 := le_antisymm hut hu
  rw [hu0, he]
  exact AdmissibleKilledLocalization.chamber_valid x

theorem ae_initial (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (z : AdmissibleKilledProcess.State R n) :
    ∀ᵐ f ∂pathLaw R dual z, PathSpace.eval 0 f = z := by
  cases z with
  | none =>
    rw [pathLaw, ae_dirac_iff (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
    rfl
  | some z =>
    simpa only [pathLaw, chamberLive_liveChamber] using ae_cadlagLaw_initial R hA dual (liveChamber z)

theorem kernel_zero (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (z w : AdmissibleKilledProcess.State R n) :
    kernel R dual 0 z w = if w = z then 1 else 0 := by
  have he : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
      PathSpace.eval ((0 : ℝ≥0) : ℝ) f = w} =ᵐ[pathLaw R dual z] {f | z = w} := by
    filter_upwards [ae_initial R hA dual z] with f hf
    simp only [NNReal.coe_zero, hf]
  rw [kernel, measure_congr he]
  by_cases h : w = z <;> simp [h, eq_comm (a := z)]

/-- Deterministic-time Markov property conditioned on every measurable
event of the complete killed past and any present state. -/
theorem killed_past_bridge (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (s t : ℝ≥0) (x z w : AdmissibleKilledProcess.State R n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    pathLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = z ∧
      PathSpace.eval ((s : ℝ)+t) f = w} =
    pathLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = z} * kernel R dual t z w := by
  cases x with
  | none =>
    have hl : MeasurableSet {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
        past R s f ∈ C ∧ PathSpace.eval s f = z ∧ PathSpace.eval ((s : ℝ)+t) f = w} :=
      ((past_measurable R s) hC).inter
        ((measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).inter
          (measurableSet_eq_fun (PathSpace.measurable_eval ((s : ℝ)+t)) measurable_const))
    have hr : MeasurableSet {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
        past R s f ∈ C ∧ PathSpace.eval s f = z} :=
      ((past_measurable R s) hC).inter (measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const)
    rw [pathLaw, Measure.dirac_apply' _ hl, Measure.dirac_apply' _ hr]
    have he (u : ℝ) : PathSpace.eval u (constantCemetery R n) = none := rfl
    by_cases hp : past R s (constantCemetery R n) ∈ C <;>
      cases z <;> cases w <;> simp [hp, he]
  | some a =>
    cases z with
    | some b =>
      simpa only [pathLaw, kernel, chamberLive_liveChamber] using
        killed_past_live_bridge R hA dual s t (liveChamber a) (liveChamber b) w C hC
    | none =>
      let Q := fun f : PathSpace.Space (AdmissibleKilledProcess.State R n) =>
        past R s f ∈ C ∧ PathSpace.eval s f = none
      have habs : ∀ᵐ f ∂pathLaw R dual (some a), PathSpace.eval s f = none →
          PathSpace.eval ((s : ℝ)+t) f = none := by
        change ∀ᵐ f ∂cadlagLaw R dual (liveChamber a), _
        rw [cadlagLaw_eq_map, ae_map_iff (killedMap_measurable R dual _).aemeasurable
          (by
            simp only [imp_iff_not_or, Set.ofPred_or]
            exact (measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).compl.union
              (measurableSet_eq_fun (PathSpace.measurable_eval ((s : ℝ)+t)) measurable_const))]
        exact ae_of_all _ fun ω h => AdmissibleKilledProcess.process_absorbing
          (AdmissibleIndependentPaths.cadlagPathMap R dual (chamberIntegers (liveChamber a)) ω)
          (le_add_of_nonneg_right t.2) h
      have he : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
          past R s f ∈ C ∧ PathSpace.eval s f = none ∧ PathSpace.eval ((s : ℝ)+t) f = w}
          =ᵐ[pathLaw R dual (some a)] {f | Q f ∧ w = none} := by
        filter_upwards [habs] with f hf
        apply propext
        change (_ ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ _)
        rw [and_assoc]
        apply and_congr_right
        intro _
        exact and_congr_right (fun h => by rw [hf h]; exact eq_comm)
      rw [measure_congr he, kernel_none]
      by_cases hw : w = none <;> simp [Q, hw]

theorem two_time_mass (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (x z w : AdmissibleKilledProcess.State R n) :
    pathLaw R dual x {f | PathSpace.eval s f = z ∧ PathSpace.eval ((s : ℝ)+t) f = w} =
      kernel R dual s x z * kernel R dual t z w := by
  simpa only [Set.mem_univ, true_and, kernel] using
    killed_past_bridge R hA dual s t x z w univ MeasurableSet.univ

/-- Chapman–Kolmogorov follows from the actual full-state two-time law. -/
theorem kernel_comp (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (s t : ℝ≥0) (x w : AdmissibleKilledProcess.State R n) :
    (∑' z : AdmissibleKilledProcess.State R n, kernel R dual s x z * kernel R dual t z w) =
      kernel R dual (s+t) x w := by
  let F (z : AdmissibleKilledProcess.State R n) := {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
    PathSpace.eval s f = z ∧ PathSpace.eval ((s : ℝ)+t) f = w}
  have hm (z : AdmissibleKilledProcess.State R n) : MeasurableSet (F z) :=
    (measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).inter
      (measurableSet_eq_fun (PathSpace.measurable_eval ((s : ℝ)+t)) measurable_const)
  have hd : Pairwise (fun u v : AdmissibleKilledProcess.State R n => Disjoint (F u) (F v)) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.1.symm.trans hb.1)
  have hu : (⋃ z, F z) = {f | PathSpace.eval ((s : ℝ)+t) f = w} := by
    ext f
    simp only [F, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨PathSpace.eval s f,rfl,h⟩⟩
  calc
    _ = ∑' z, pathLaw R dual x (F z) := tsum_congr fun z =>
      (two_time_mass R hA dual s t x z w).symm
    _ = _ := by rw [← measure_iUnion hd hm, hu]; simp only [kernel, NNReal.coe_add]

/-- A finite history in natural-number notation. Only observations indexed
by `Fin (m+1)` enter the event. -/
def history (R : Rates) {n : ℕ} (times : ℕ → ℝ≥0)
    (a : ℕ → AdmissibleKilledProcess.State R n) (m : ℕ) :
    Set (PathSpace.Space (AdmissibleKilledProcess.State R n)) :=
  {f | ∀ j : Fin (m+1), PathSpace.eval (times j) f = a j}

theorem history_mass_succ (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (x : AdmissibleKilledProcess.State R n) (times : ℕ → ℝ≥0) (hmono : Monotone times)
    (a : ℕ → AdmissibleKilledProcess.State R n) (m : ℕ) :
    pathLaw R dual x (history R times a (m+1)) =
      pathLaw R dual x (history R times a m) *
        kernel R dual (times (m+1)-times m) (a m) (a (m+1)) := by
  let s := times m
  let t := times (m+1)-times m
  have hst : s+t = times (m+1) := add_tsub_cancel_of_le (hmono (Nat.le_succ m))
  have hb (j : Fin (m+1)) : times j ≤ s := hmono (by have := j.isLt; omega)
  let C : Set (KilledPastSpace R n s) := {p | ∀ j : Fin (m+1), p ⟨times j, hb j⟩ = a j}
  have hC : MeasurableSet C := by
    dsimp only [C]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have h := killed_past_bridge R hA dual s t x (a m) (a (m+1)) C hC
  have hright : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
      past R s f ∈ C ∧ PathSpace.eval s f = a m} = history R times a m := by
    ext f
    change ((∀ j : Fin (m+1), PathSpace.eval (times j) f = a j) ∧
      PathSpace.eval s f = a m) ↔ (∀ j : Fin (m+1), PathSpace.eval (times j) f = a j)
    exact ⟨And.left, fun hf => ⟨hf, hf ⟨m, Nat.lt_succ_self m⟩⟩⟩
  have hleft : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
      past R s f ∈ C ∧ PathSpace.eval s f = a m ∧ PathSpace.eval ((s : ℝ)+t) f = a (m+1)} =
      history R times a (m+1) := by
    ext f
    simp only [mem_ofPred_eq, ← and_assoc]
    have htime : (s : ℝ)+t = (times (m+1) : ℝ) := by exact_mod_cast hst
    have hh : (past R s f ∈ C ∧ PathSpace.eval s f = a m) =
        (∀ j : Fin (m+1), PathSpace.eval (times j) f = a j) :=
      congrArg (fun S => f ∈ S) hright
    rw [htime, hh]
    exact (Fin.forall_fin_succ' (P := fun j : Fin ((m+1)+1) =>
      PathSpace.eval (times j) f = a j)).symm
  rw [hleft,hright] at h
  exact h

theorem history_mass (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (x : AdmissibleKilledProcess.State R n) (times : ℕ → ℝ≥0) (hmono : Monotone times)
    (a : ℕ → AdmissibleKilledProcess.State R n) (m : ℕ) :
    pathLaw R dual x (history R times a m) =
      kernel R dual (times 0) x (a 0) *
        ∏ j ∈ Finset.range m, kernel R dual (times (j+1)-times j) (a j) (a (j+1)) := by
  induction m with
  | zero =>
    have he : history R times a 0 = {f | PathSpace.eval (times 0) f = a 0} := by
      ext f
      change (∀ j : Fin 1, _) ↔ _
      exact Fin.forall_fin_one
    simp only [he, Finset.range_zero, Finset.prod_empty, mul_one, kernel]
  | succ m ih =>
    rw [history_mass_succ R hA dual x times hmono a m, ih, Finset.prod_range_succ, mul_assoc]

/-- The actual finite-dimensional distributions on càdlàg paths, for any
initial state and every pattern of live and cemetery observations. -/
theorem pathLaw_fdd (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n m : ℕ}
    (x : AdmissibleKilledProcess.State R n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → AdmissibleKilledProcess.State R n) :
    pathLaw R dual x {f | ∀ j : Fin (m+1), PathSpace.eval (times j) f = a j} =
      kernel R dual (times 0) x (a 0) *
        ∏ j : Fin m, kernel R dual (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
  let c : ℕ → Fin (m+1) := fun j => ⟨min j m, by omega⟩
  have hc : Monotone c := fun _ _ hij => min_le_min_right m hij
  let T := times ∘ c
  let b := a ∘ c
  have h := history_mass R hA dual x T (hmono.comp hc) b m
  have hl : history R T b m = {f | ∀ j : Fin (m+1), PathSpace.eval (times j) f = a j} := by
    ext f
    apply forall_congr'
    intro j
    have hj : c j = j := Fin.ext (min_eq_left (by have := j.isLt; omega))
    simp only [T,b,Function.comp_apply,hj]
  rw [hl] at h
  have h0 : c 0 = 0 := Fin.ext (min_eq_left (Nat.zero_le m))
  have hp : (∏ j ∈ Finset.range m, kernel R dual (T (j+1)-T j) (b j) (b (j+1))) =
      ∏ j : Fin m, kernel R dual (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    have hj : c j = j.castSucc := Fin.ext (min_eq_left (Nat.le_of_lt j.isLt))
    have hj1 : c (j+1) = j.succ := Fin.ext (min_eq_left (by have := j.isLt; omega))
    simp only [T,b,Function.comp_apply,hj,hj1]
  rw [hp] at h
  simpa only [T,b,Function.comp_apply,h0] using h

#print axioms killed_past_bridge
#print axioms kernel_zero
#print axioms kernel_tsum
#print axioms kernel_cemetery
#print axioms kernel_comp
#print axioms pathLaw_fdd

end KM.Graphical.AdmissibleKilledCemeteryMarkov
