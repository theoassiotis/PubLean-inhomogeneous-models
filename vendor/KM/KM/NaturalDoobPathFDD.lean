module
public import KM.NaturalDoobSegments
public import KM.NaturalDoobPaths
public import KM.FiniteDimensionalAppend

/-! Actual conditional unit-segment laws and finite-prefix source laws for
the explicitly constructed infinite canonical original Doob paths. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Set Finset Preorder
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalDoobPathFDD
open Graphical NaturalKilledProcess NaturalDoobSegments

/-- The actual next whole segment, conditional on a specified previous live
endpoint, has the actual horizon-one canonical law. This uses the explicit
Ionescu--Tulcea compProd identity, not a numerical semigroup argument. -/
theorem next_segment_mass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x z : Chamber R.lattice (n+1)) (k : ℕ)
    (A : Set (History n k)) (hA : MeasurableSet A)
    (hendpoint : ∀ p ∈ A, PathSpace.eval 1 (p ⟨k,Finset.mem_Iic.mpr le_rfl⟩) = some (chamberLive hL z))
    (B : Set (Segment n)) (hB : MeasurableSet B) :
    trajectoryLaw R hR hL hN n x {ω | frestrictLe k ω ∈ A ∧ ω (k+1) ∈ B} =
      trajectoryLaw R hR hL hN n x ((frestrictLe k) ⁻¹' A) * NaturalDoobHorizon.law R hL n 1 z B := by
  let : ∀ j, IsMarkovKernel (nextKernel R hL n x j) := nextKernel_markov R hR hL hN n x
  have h := congrArg (fun μ : Measure (History n k × Segment n) => μ (A ×ˢ B))
    (trajectory_pair_map R hR hL hN n x k)
  rw [Measure.map_apply ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k+1))) (hA.prod hB)] at h
  calc
    _ = ((trajectoryLaw R hR hL hN n x).map (frestrictLe k) ⊗ₘ nextKernel R hL n x k) (A ×ˢ B) := h.symm
    _ = ∫⁻ p in A, nextKernel R hL n x k p B ∂(trajectoryLaw R hR hL hN n x).map (frestrictLe k) :=
      Measure.compProd_apply_prod hA hB
    _ = ∫⁻ _ in A, NaturalDoobHorizon.law R hL n 1 z B
        ∂(trajectoryLaw R hR hL hN n x).map (frestrictLe k) := by
      apply setLIntegral_congr_fun hA
      intro p hp
      change NaturalDoobHorizon.law R hL n 1
        (endpointStart hL x (PathSpace.eval 1 (p ⟨k,Finset.mem_Iic.mpr le_rfl⟩))) B = _
      rw [hendpoint p hp]
      simp only [endpointStart,NaturalDoobHorizon.liveChamber_chamberLive]
    _ = _ := by
      rw [lintegral_const]
      simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      rw [Measure.map_apply (measurable_frestrictLe k) hA,mul_comm]

/-- A genuine finite observation cylinder for each sampled unit, including
its terminal endpoint as the last observation. -/
def prefixEvent {R : Rates} (hL : R.lattice = .halfLine) {n m : ℕ}
    (times : ℕ → Fin (m+1) → ℝ≥0) (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1)) (k : ℕ) :
    Set (History n k) :=
  {p | ∀ i : Fin (k+1), p ⟨i,Finset.mem_Iic.mpr (by have := i.isLt; omega)⟩ ∈
    NaturalDoobHorizon.cylinder hL (times i) (a i)}

theorem measurableSet_prefixEvent {R : Rates} (hL : R.lattice = .halfLine) {n m : ℕ}
    (times : ℕ → Fin (m+1) → ℝ≥0) (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1)) (k : ℕ) :
    MeasurableSet (prefixEvent hL times a k) := by
  simp only [prefixEvent,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (NaturalDoobHorizon.measurableSet_cylinder hL _ _).preimage
    (measurable_pi_apply _)

def samplePrefix {R : Rates} (hL : R.lattice = .halfLine) {n m : ℕ}
    (times : ℕ → Fin (m+1) → ℝ≥0) (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1)) (k : ℕ) :
    Set (NaturalDoobSegments.Sample n) := (frestrictLe k) ⁻¹' prefixEvent hL times a k

/-- Literal sample prefix recursion, with no probabilistic premise. -/
theorem samplePrefix_succ_iff {R : Rates} (hL : R.lattice = .halfLine) {n m : ℕ}
    (times : ℕ → Fin (m+1) → ℝ≥0) (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1))
    (k : ℕ) (ω : NaturalDoobSegments.Sample n) :
    ω ∈ samplePrefix hL times a (k+1) ↔ ω ∈ samplePrefix hL times a k ∧
      ω (k+1) ∈ NaturalDoobHorizon.cylinder hL (times (k+1)) (a (k+1)) := by
  change (∀ i : Fin ((k+1)+1), _) ↔ (∀ i : Fin (k+1), _) ∧ _
  exact Fin.forall_fin_succ'

/-- Actual source-law factorization for successive complete unit cylinders. -/
theorem samplePrefix_mass_succ (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (times : ℕ → Fin (m+1) → ℝ≥0)
    (hmono : ∀ k, Monotone (times k)) (hend : ∀ k, times k (Fin.last m) = 1)
    (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1)) (k : ℕ) :
    trajectoryLaw R hR hL hN n x (samplePrefix hL times a (k+1)) =
      trajectoryLaw R hR hL hN n x (samplePrefix hL times a k) *
        ENNReal.ofReal (DetStructures.fdd (DoobTransform.original R hL n)
          (DetStructures.delta (a k (Fin.last m))) (fun j => (times (k+1) j : ℝ)) (a (k+1))) := by
  have h := next_segment_mass R hR hL hN n x (a k (Fin.last m)) k
    (prefixEvent hL times a k) (measurableSet_prefixEvent hL times a k) (by
      intro p hp
      have he := hp ⟨k,Nat.lt_succ_self k⟩ (Fin.last m)
      simpa only [hend k,NNReal.coe_one] using he)
    (NaturalDoobHorizon.cylinder hL (times (k+1)) (a (k+1)))
    (NaturalDoobHorizon.measurableSet_cylinder hL _ _)
  have hleft : {ω : NaturalDoobSegments.Sample n | frestrictLe k ω ∈ prefixEvent hL times a k ∧
      ω (k+1) ∈ NaturalDoobHorizon.cylinder hL (times (k+1)) (a (k+1))} =
      samplePrefix hL times a (k+1) := by
    ext ω
    exact (samplePrefix_succ_iff hL times a k ω).symm
  have hf := NaturalDoobHorizon.law_fdd_live R hR hL hN (a k (Fin.last m))
    (times (k+1)) (hmono (k+1)) (a (k+1)) (1 : ℝ≥0) (by rw [hend])
  simp only [NNReal.coe_one] at hf
  rw [hleft,hf] at h
  exact h

/-- Full finite-prefix unit-cylinder laws are the product of the exact
canonical source FDD factors. Every factor is supplied by an actual sampled
conditional whole-path law. -/
theorem samplePrefix_mass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (times : ℕ → Fin (m+1) → ℝ≥0)
    (hmono : ∀ k, Monotone (times k)) (hend : ∀ k, times k (Fin.last m) = 1)
    (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1)) (k : ℕ) :
    trajectoryLaw R hR hL hN n x (samplePrefix hL times a k) =
      ENNReal.ofReal (DetStructures.fdd (DoobTransform.original R hL n)
        (DetStructures.delta x) (fun j => (times 0 j : ℝ)) (a 0)) *
      ∏ i ∈ Finset.range k, ENNReal.ofReal (DetStructures.fdd (DoobTransform.original R hL n)
        (DetStructures.delta (a i (Fin.last m))) (fun j => (times (i+1) j : ℝ)) (a (i+1))) := by
  induction k with
  | zero =>
    have he : samplePrefix hL times a 0 = (fun ω : NaturalDoobSegments.Sample n => ω 0) ⁻¹'
        NaturalDoobHorizon.cylinder hL (times 0) (a 0) := by
      ext ω
      change (∀ i : Fin 1, _) ↔ _
      exact Fin.forall_fin_one
    have hm : Measurable (fun ω : NaturalDoobSegments.Sample n => ω 0) := measurable_pi_apply 0
    rw [he,← Measure.map_apply hm (NaturalDoobHorizon.measurableSet_cylinder hL (times 0) (a 0)),
      trajectoryLaw_map_zero R hR hL hN n x]
    have hf := NaturalDoobHorizon.law_fdd_live R hR hL hN x (times 0) (hmono 0) (a 0)
      (1 : ℝ≥0) (by rw [hend])
    simpa only [NNReal.coe_one,Finset.range_zero,Finset.prod_empty,mul_one] using hf
  | succ k ih =>
    rw [samplePrefix_mass_succ R hR hL hN x times hmono hend a k,ih,Finset.prod_range_succ,mul_assoc]


/-- Number of successive edges in the recursively appended uniform grid. -/
def gridEdges (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => gridEdges m k+1+m

def gridTimes {m : ℕ} (u : Fin (m+1) → ℝ≥0) : (k : ℕ) → Fin (gridEdges m k+1) → ℝ≥0
  | 0 => u
  | k+1 => Fin.append (m := gridEdges m k+1) (n := m+1) (gridTimes u k)
      (fun j => (k+1 : ℕ)+u j)

def gridStates {α : Type*} {m : ℕ} (a : ℕ → Fin (m+1) → α) :
    (k : ℕ) → Fin (gridEdges m k+1) → α
  | 0 => a 0
  | k+1 => Fin.append (m := gridEdges m k+1) (n := m+1) (gridStates a k) (a (k+1))

theorem gridTimes_last {m : ℕ} (u : Fin (m+1) → ℝ≥0) (hu : u (Fin.last m) = 1) (k : ℕ) :
    gridTimes u k (Fin.last (gridEdges m k)) = (k+1 : ℕ) := by
  cases k with
  | zero => simpa only [gridEdges,gridTimes,Nat.zero_add,Nat.cast_one] using hu
  | succ k =>
    change Fin.append (m := gridEdges m k+1) (n := m+1) (gridTimes u k)
      (fun j => (k+1 : ℕ)+u j) (Fin.last (gridEdges m k+1+m)) = _
    rw [FiniteDimensionalAppend.append_last,hu]
    simp only [Nat.cast_add,Nat.cast_one]

theorem gridStates_last {α : Type*} {m : ℕ} (a : ℕ → Fin (m+1) → α) (k : ℕ) :
    gridStates a k (Fin.last (gridEdges m k)) = a k (Fin.last m) := by
  cases k with
  | zero => rfl
  | succ k => exact FiniteDimensionalAppend.append_last _ _

theorem gridTimes_coe_append {m : ℕ} (u : Fin (m+1) → ℝ≥0) (k : ℕ) :
    (fun j => (gridTimes u (k+1) j : ℝ)) =
      Fin.append (m := gridEdges m k+1) (n := m+1)
        (fun j => (gridTimes u k j : ℝ)) (fun j => ((k+1 : ℕ) : ℝ)+(u j : ℝ)) := by
  funext i
  refine Fin.addCases (m := gridEdges m k+1) (n := m+1) ?_ ?_ i
  · intro j
    simp only [gridTimes,Fin.append_left]
  · intro j
    simp only [gridTimes,Fin.append_right,NNReal.coe_add,NNReal.coe_natCast]

theorem gridTimes_monotone {m : ℕ} (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (hend : u (Fin.last m) = 1) (k : ℕ) : Monotone (gridTimes u k) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    have h := FiniteDimensionalAppend.monotone_append (gridEdges m k) m
      (fun j => (gridTimes u k j : ℝ)) (fun j => (u j : ℝ)) (k+1 : ℕ)
      (by exact_mod_cast gridTimes_last u hend k)
      (fun i j hij => by exact_mod_cast ih hij) (fun i j hij => by exact_mod_cast hu hij)
      (fun j => (u j).2)
    rw [← gridTimes_coe_append] at h
    exact fun i j hij => by exact_mod_cast h hij

/-- Pure source FDD append algebra for any kernel, before applying it to
our actual segment probabilities. -/
theorem grid_fdd_product {α : Type*} (P : ℝ → α → α → ℝ) (x : α) {m : ℕ}
    (u : Fin (m+1) → ℝ≥0) (hend : u (Fin.last m) = 1)
    (a : ℕ → Fin (m+1) → α) (k : ℕ) :
    DetStructures.fdd P (DetStructures.delta x) (fun j => (gridTimes u k j : ℝ)) (gridStates a k) =
      DetStructures.fdd P (DetStructures.delta x) (fun j => (u j : ℝ)) (a 0) *
      ∏ i ∈ Finset.range k, DetStructures.fdd P (DetStructures.delta (a i (Fin.last m)))
        (fun j => (u j : ℝ)) (a (i+1)) := by
  induction k with
  | zero =>
    simp only [gridTimes,gridStates,Finset.range_zero,Finset.prod_empty,mul_one]
    rfl
  | succ k ih =>
    rw [gridTimes_coe_append,gridStates,
      FiniteDimensionalAppend.fdd_append P x (gridEdges m k) m _ _ _ _ (k+1 : ℕ)
        (by exact_mod_cast gridTimes_last u hend k),gridStates_last,ih,Finset.prod_range_succ,mul_assoc]

/-- Every unit-grid observation occurs in the appended observation vector. -/
theorem gridTimes_contains {m : ℕ} (u : Fin (m+1) → ℝ≥0) (k i : ℕ) (hi : i ≤ k)
    (j : Fin (m+1)) : ∃ l, gridTimes u k l = (i : ℝ≥0)+u j := by
  induction k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst i
    exact ⟨j,by simp only [gridTimes,Nat.cast_zero,zero_add]⟩
  | succ k ih =>
    by_cases he : i = k+1
    · subst i
      exact ⟨Fin.natAdd (gridEdges m k+1) j,by simp only [gridTimes,Fin.append_right]⟩
    · obtain ⟨l,hl⟩ := ih (by omega)
      exact ⟨Fin.castAdd (m+1) l,by simpa only [gridTimes,Fin.append_left] using hl⟩

theorem gridStates_congr {α : Type*} {m : ℕ} (a b : ℕ → Fin (m+1) → α) (k : ℕ)
    (h : ∀ i ≤ k, a i = b i) : gridStates a k = gridStates b k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => rw [gridStates,gridStates,ih (fun i hi => h i (by omega)),h (k+1) le_rfl]

theorem gridStates_surjective {α : Type*} {m : ℕ} (k : ℕ) :
    Function.Surjective (fun a : ℕ → Fin (m+1) → α => gridStates a k) := by
  induction k with
  | zero => exact fun v => ⟨fun _ => v,rfl⟩
  | succ k ih =>
    intro v
    let vl := fun j : Fin (gridEdges m k+1) => v (Fin.castAdd (m+1) j)
    let vr := fun j : Fin (m+1) => v (Fin.natAdd (gridEdges m k+1) j)
    obtain ⟨a,ha⟩ := ih vl
    let b : ℕ → Fin (m+1) → α := fun i => if i = k+1 then vr else a i
    have hb : gridStates b k = vl := by
      rw [← ha]
      apply gridStates_congr
      intro i hi
      simp only [b,ite_eq_right (by omega : i ≠ k+1)]
    refine ⟨b,?_⟩
    change Fin.append (m := gridEdges m k+1) (n := m+1) (gridStates b k) (b (k+1)) = _
    rw [hb]
    have hk : b (k+1) = vr := by simp only [b,ite_true]
    rw [hk]
    exact Fin.append_castAdd_natAdd


theorem doob_fdd_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) {m : ℕ} (x : Chamber R.lattice (n+1))
    (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (a : Fin (m+1) → Chamber R.lattice (n+1)) :
    0 ≤ DetStructures.fdd (DoobTransform.original R hL n) (DetStructures.delta x)
      (fun j => (u j : ℝ)) a := by
  rw [DetStructures.Path.fdd_delta]
  apply mul_nonneg (DoobTransform.natural_original_nonneg R hR hL n (u 0) (u 0).2 x (a 0))
  apply Finset.prod_nonneg
  intro j _
  exact DoobTransform.natural_original_nonneg R hR hL n _
    (sub_nonneg.mpr (by exact_mod_cast hu j.castSucc_le_succ)) _ _

/-- The actual unit-cylinder product is exactly one canonical source FDD
on the concatenated globally ordered observation vector. -/
theorem samplePrefix_mass_grid (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (hend : u (Fin.last m) = 1) (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1)) (k : ℕ) :
    trajectoryLaw R hR hL hN n x (samplePrefix hL (fun _ => u) a k) =
      ENNReal.ofReal (DetStructures.fdd (DoobTransform.original R hL n) (DetStructures.delta x)
        (fun j => (gridTimes u k j : ℝ)) (gridStates a k)) := by
  rw [samplePrefix_mass R hR hL hN x (fun _ => u) (fun _ => hu) (fun _ => hend) a k,
    grid_fdd_product _ _ u hend a k,ENNReal.ofReal_mul (doob_fdd_nonneg R hR hL n x u hu (a 0)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => doob_fdd_nonneg R hR hL n (a i (Fin.last m)) u hu (a (i+1)))]

/-- Literal grid-event dictionary for any collection of matching closed
unit evaluations. -/
theorem grid_event_iff {R : Rates} (hL : R.lattice = .halfLine) {n m : ℕ}
    (u : Fin (m+1) → ℝ≥0) (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1))
    (g : ℝ → NaturalKilledProcess.State (n+1)) (ω : NaturalDoobSegments.Sample n)
    (hc : ∀ (k : ℕ) (j : Fin (m+1)), g ((k : ℝ)+(u j : ℝ)) = PathSpace.eval (u j) (ω k)) (k : ℕ) :
    (∀ l, g (gridTimes u k l) = some (chamberLive hL (gridStates a k l))) ↔
      ω ∈ samplePrefix hL (fun _ => u) a k := by
  induction k with
  | zero =>
    change (∀ j : Fin (m+1), _) ↔ (∀ i : Fin 1, ∀ j : Fin (m+1), _)
    rw [Fin.forall_fin_one]
    apply forall_congr'
    intro j
    change g (u j) = some (chamberLive hL (a 0 j)) ↔
      PathSpace.eval (u j) (ω 0) = some (chamberLive hL (a 0 j))
    have he : g (u j) = PathSpace.eval (u j) (ω 0) := by
      simpa only [Nat.cast_zero,zero_add] using hc 0 j
    rw [he]
  | succ k ih =>
    rw [samplePrefix_succ_iff]
    change (∀ l : Fin ((gridEdges m k+1)+(m+1)),
      g ((Fin.append (m := gridEdges m k+1) (n := m+1) (gridTimes u k) (fun j => (k+1 : ℕ)+u j) l : ℝ≥0) : ℝ) =
        some (chamberLive hL (Fin.append (gridStates a k) (a (k+1)) l))) ↔ _
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right,NNReal.coe_add,NNReal.coe_natCast]
    apply and_congr ih
    apply forall_congr'
    intro j
    rw [hc (k+1) j]

/-- Exact equality of the actual infinite glued law and the finite-horizon
law on every globally ordered uniform unit-grid live cylinder. -/
theorem grid_cylinder_mass_eq (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (hend : u (Fin.last m) = 1) (a : ℕ → Fin (m+1) → Chamber R.lattice (n+1)) (k : ℕ) :
    NaturalDoobPaths.pathLaw R hR hL hN n x
      (NaturalDoobHorizon.cylinder hL (gridTimes u k) (gridStates a k)) =
    NaturalDoobHorizon.law R hL n (k+1 : ℕ) x
      (NaturalDoobHorizon.cylinder hL (gridTimes u k) (gridStates a k)) := by
  have htime (j : Fin (m+1)) : (u j : ℝ) ≤ 1 := by
    exact_mod_cast (hu (Fin.le_last j)).trans_eq hend
  have he : NaturalDoobPaths.pathLaw R hR hL hN n x
      (NaturalDoobHorizon.cylinder hL (gridTimes u k) (gridStates a k)) =
      trajectoryLaw R hR hL hN n x (samplePrefix hL (fun _ => u) a k) := by
    rw [NaturalDoobPaths.pathLaw,Measure.map_apply UnitSegmentGlue.pathMap_measurable
      (NaturalDoobHorizon.measurableSet_cylinder hL _ _)]
    apply measure_congr
    filter_upwards [NaturalDoobPaths.ae_closed_unit R hR hL hN n x] with ω hω
    apply propext
    exact grid_event_iff hL u a _ ω (fun i j => hω i (u j) (u j).2 (htime j)) k
  rw [he,samplePrefix_mass_grid R hR hL hN x u hu hend a k]
  have hf := NaturalDoobHorizon.law_fdd_live R hR hL hN x (gridTimes u k)
    (gridTimes_monotone u hu hend k) (gridStates a k) (k+1 : ℕ)
    (by rw [gridTimes_last u hend])
  simpa only [NNReal.coe_natCast] using hf.symm

/-- Complete finite grid-vector distributions agree, including every
cemetery assignment. Live coordinates are actual increasing nonnegative rows. -/
theorem grid_eval_law_eq (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (hend : u (Fin.last m) = 1) (k : ℕ) :
    (NaturalDoobPaths.pathLaw R hR hL hN n x).map
      (fun f => fun l => PathSpace.eval (gridTimes u k l) f) =
    (NaturalDoobHorizon.law R hL n (k+1 : ℕ) x).map
      (fun f => fun l => PathSpace.eval (gridTimes u k l) f) := by
  have hm : Measurable (fun f : NaturalDoobHorizon.Sample n => fun l => PathSpace.eval (gridTimes u k l) f) :=
    Measurable.of_eval fun l => PathSpace.measurable_eval _
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hm (measurableSet_singleton v),Measure.map_apply hm (measurableSet_singleton v)]
  by_cases hv : ∀ l, v l ≠ none
  · have hex (l : Fin (gridEdges m k+1)) : ∃ y : Chamber R.lattice (n+1), v l = some (chamberLive hL y) := by
      cases he : v l with
      | none => exact (hv l he).elim
      | some w => exact ⟨liveChamber hL w,by simp only [chamberLive_liveChamber]⟩
    choose y hy using hex
    obtain ⟨a,ha⟩ := gridStates_surjective (m := m) k y
    have he : (fun f => fun l => PathSpace.eval (gridTimes u k l) f) ⁻¹' {v} =
        NaturalDoobHorizon.cylinder hL (gridTimes u k) (gridStates a k) := by
      ext f
      change (fun l => PathSpace.eval (gridTimes u k l) f) = v ↔ ∀ l, _
      simp only [funext_iff]
      apply forall_congr'
      intro l
      have hal : gridStates a k l = y l := congrFun ha l
      rw [hal,hy l]
    rw [he]
    exact grid_cylinder_mass_eq R hR hL hN x u hu hend a k
  · obtain ⟨l,hl⟩ := not_forall.mp hv
    have hl : v l = none := not_not.mp hl
    have ht : (gridTimes u k l : ℝ) ≤ (k+1 : ℕ) := by
      exact_mod_cast ((gridTimes_monotone u hu hend k) (Fin.le_last l)).trans_eq (gridTimes_last u hend k)
    have hsub : (fun f => fun l => PathSpace.eval (gridTimes u k l) f) ⁻¹' {v} ⊆
        {f : NaturalDoobHorizon.Sample n | PathSpace.eval (gridTimes u k l) f = none} := by
      intro f hf
      exact (congrFun hf l).trans hl
    have hzG : NaturalDoobPaths.pathLaw R hR hL hN n x
        {f | PathSpace.eval (gridTimes u k l) f = none} = 0 := by
      have h := (NaturalDoobPaths.ae_path_live R hR hL hN n x).mono fun _ hf => hf (gridTimes u k l) (gridTimes u k l).2
      simpa only [not_not] using ae_iff.mp h
    have hzH := NaturalDoobHorizon.law_eval_none_of_le R hL n (k+1 : ℕ) x
      (gridTimes u k l) (gridTimes u k l).2 ht
    exact (measure_mono_null hsub hzG).trans (measure_mono_null hsub hzH).symm


/-- Literal fractional part in the nonnegative time carrier. -/
def fractionalTime (t : ℝ≥0) : ℝ≥0 :=
  ⟨(t : ℝ)-(⌊(t : ℝ)⌋₊ : ℝ),sub_nonneg.mpr (Nat.floor_le t.2)⟩

theorem fractionalTime_lt_one (t : ℝ≥0) : fractionalTime t < 1 := by
  change (t : ℝ)-(⌊(t : ℝ)⌋₊ : ℝ) < 1
  have h := Nat.lt_floor_add_one (t : ℝ)
  linarith

theorem floor_add_fractionalTime (t : ℝ≥0) : (⌊(t : ℝ)⌋₊ : ℝ≥0)+fractionalTime t = t := by
  apply NNReal.eq
  change (⌊(t : ℝ)⌋₊ : ℝ)+((t : ℝ)-(⌊(t : ℝ)⌋₊ : ℝ)) = (t : ℝ)
  ring

/-- Every finite family of real observation times is a projection of one
finite uniform unit grid. This is an explicit finite sorting construction. -/
theorem finite_eval_eq_horizon (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) {ι : Type*} [Fintype ι] (times : ι → ℝ≥0) :
    ∃ k : ℕ, (∀ i, times i ≤ (k+1 : ℕ)) ∧
      (NaturalDoobPaths.pathLaw R hR hL hN n x).map
        (fun f => fun i => PathSpace.eval (times i) f) =
      (NaturalDoobHorizon.law R hL n (k+1 : ℕ) x).map
        (fun f => fun i => PathSpace.eval (times i) f) := by
  let K : ℕ := Finset.univ.sup (fun i => ⌊(times i : ℝ)⌋₊)
  let s : Finset ℝ≥0 := insert 1 (Finset.univ.image fun i => fractionalTime (times i))
  have hs1 : (1 : ℝ≥0) ∈ s := Finset.mem_insert_self _ _
  have hsB (v : s) : v.val ≤ 1 := by
    rcases Finset.mem_insert.mp v.property with he | he
    · exact he.le
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      rw [← hi]
      exact (fractionalTime_lt_one (times i)).le
  have hsne : s.Nonempty := ⟨1,hs1⟩
  obtain ⟨m,hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hsne)
  let e : Fin (m+1) ≃o s := s.orderIsoOfFin hcard
  let u : Fin (m+1) → ℝ≥0 := fun j => (e j).val
  have hu : Monotone u := fun i j hij => e.monotone hij
  have hend : u (Fin.last m) = 1 := by
    apply le_antisymm (hsB (e (Fin.last m)))
    let j := e.symm ⟨1,hs1⟩
    have hj : u j = 1 := by simp only [u,j,OrderIso.apply_symm_apply]
    rw [← hj]
    exact hu (Fin.le_last j)
  have hcover (i : ι) : ∃ l : Fin (gridEdges m K+1), gridTimes u K l = times i := by
    have hf : fractionalTime (times i) ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    let j := e.symm ⟨fractionalTime (times i),hf⟩
    have hj : u j = fractionalTime (times i) := by simp only [u,j,OrderIso.apply_symm_apply]
    obtain ⟨l,hl⟩ := gridTimes_contains u K ⌊(times i : ℝ)⌋₊
      (Finset.le_sup (f := fun i => ⌊(times i : ℝ)⌋₊) (Finset.mem_univ i)) j
    exact ⟨l,hl.trans (by rw [hj,floor_add_fractionalTime])⟩
  choose L hLtime using hcover
  have hbound (i : ι) : times i ≤ (K+1 : ℕ) := by
    rw [← hLtime i]
    exact (gridTimes_monotone u hu hend K (Fin.le_last _)).trans_eq (gridTimes_last u hend K)
  refine ⟨K,hbound,?_⟩
  let project : (Fin (gridEdges m K+1) → NaturalKilledProcess.State (n+1)) → ι → NaturalKilledProcess.State (n+1) :=
    fun v i => v (L i)
  have hp : Measurable project := Measurable.of_eval fun i => measurable_pi_apply (L i)
  have hg : Measurable (fun f : NaturalDoobHorizon.Sample n => fun l => PathSpace.eval (gridTimes u K l) f) :=
    Measurable.of_eval fun l => PathSpace.measurable_eval _
  have h := congrArg (fun μ : Measure (Fin (gridEdges m K+1) → NaturalKilledProcess.State (n+1)) => μ.map project)
    (grid_eval_law_eq R hR hL hN x u hu hend K)
  rw [Measure.map_map hp hg,Measure.map_map hp hg] at h
  have he : project ∘ (fun f : NaturalDoobHorizon.Sample n => fun l => PathSpace.eval (gridTimes u K l) f) =
      (fun f => fun i => PathSpace.eval (times i) f) := by
    funext f i
    change PathSpace.eval (gridTimes u K (L i)) f = PathSpace.eval (times i) f
    rw [hLtime i]
  rw [he] at h
  exact h

/-- The actual infinite noncolliding càdlàg path law has the exact canonical
original Doob finite-dimensional distributions at arbitrary nonnegative real
times. This is a consequence of the actual unit kernels and a finite grid
projection, not an endpoint-semigroup identification. -/
theorem pathLaw_fdd (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice (n+1)) :
    NaturalDoobPaths.pathLaw R hR hL hN n x (NaturalDoobHorizon.cylinder hL times a) =
      ENNReal.ofReal (DetStructures.fdd (DoobTransform.original R hL n)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  obtain ⟨k,hbound,he⟩ := finite_eval_eq_horizon R hR hL hN n x times
  let v : Fin (m+1) → NaturalKilledProcess.State (n+1) := fun j => some (chamberLive hL (a j))
  have hm : Measurable (fun f : NaturalDoobHorizon.Sample n => fun j => PathSpace.eval (times j) f) :=
    Measurable.of_eval fun j => PathSpace.measurable_eval _
  have h := congrArg (fun μ : Measure (Fin (m+1) → NaturalKilledProcess.State (n+1)) => μ {v}) he
  rw [Measure.map_apply hm (measurableSet_singleton v),Measure.map_apply hm (measurableSet_singleton v)] at h
  have hset : (fun f : NaturalDoobHorizon.Sample n => fun j => PathSpace.eval (times j) f) ⁻¹' {v} =
      NaturalDoobHorizon.cylinder hL times a := by
    ext f
    exact funext_iff
  rw [hset] at h
  rw [h]
  have hf := NaturalDoobHorizon.law_fdd_live R hR hL hN x times hmono a (k+1 : ℕ) (hbound (Fin.last m))
  simpa only [NNReal.coe_natCast] using hf


/-- Finite observations below a common smaller horizon have exactly the
same law under both actual finite-horizon terminal tilts. -/
theorem horizon_finite_eval_consistent_of_le (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (S T : ℝ≥0) (hST : S ≤ T)
    {ι : Type*} [Fintype ι] (times : ι → ℝ≥0) (hS : ∀ i, times i ≤ S) :
    (NaturalDoobHorizon.law R hL n S x).map (fun f => fun i => PathSpace.eval (times i) f) =
    (NaturalDoobHorizon.law R hL n T x).map (fun f => fun i => PathSpace.eval (times i) f) := by
  let project : (Set.Icc (0 : ℝ) (S : ℝ) → NaturalKilledProcess.State (n+1)) →
      ι → NaturalKilledProcess.State (n+1) :=
    fun f i => f ⟨times i,⟨(times i).2,by exact_mod_cast hS i⟩⟩
  have hp : Measurable project := Measurable.of_eval fun i => measurable_pi_apply _
  have he := congrArg (fun μ : Measure (Set.Icc (0 : ℝ) (S : ℝ) → NaturalKilledProcess.State (n+1)) =>
      μ.map project) (NaturalDoobHorizon.law_restriction_consistent R hR hL hN n x S T hST)
  rw [Measure.map_map hp (NaturalDoobHorizon.restrictPath_measurable n S),
    Measure.map_map hp (NaturalDoobHorizon.restrictPath_measurable n S)] at he
  exact he

theorem horizon_finite_eval_consistent (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (S T : ℝ≥0)
    {ι : Type*} [Fintype ι] (times : ι → ℝ≥0) (hS : ∀ i, times i ≤ S) (hT : ∀ i, times i ≤ T) :
    (NaturalDoobHorizon.law R hL n S x).map (fun f => fun i => PathSpace.eval (times i) f) =
    (NaturalDoobHorizon.law R hL n T x).map (fun f => fun i => PathSpace.eval (times i) f) := by
  rcases le_total S T with hST | hTS
  · exact horizon_finite_eval_consistent_of_le R hR hL hN n x S T hST times hS
  · exact (horizon_finite_eval_consistent_of_le R hR hL hN n x T S hTS times hT).symm

/-- Every finite observation vector of the infinite glued law agrees with
its actual finite-horizon law at any horizon containing those observations. -/
theorem pathLaw_finite_eval_eq_horizon (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (S : ℝ≥0)
    {ι : Type*} [Fintype ι] (times : ι → ℝ≥0) (hS : ∀ i, times i ≤ S) :
    (NaturalDoobPaths.pathLaw R hR hL hN n x).map (fun f => fun i => PathSpace.eval (times i) f) =
    (NaturalDoobHorizon.law R hL n S x).map (fun f => fun i => PathSpace.eval (times i) f) := by
  obtain ⟨k,hk,he⟩ := finite_eval_eq_horizon R hR hL hN n x times
  exact he.trans (horizon_finite_eval_consistent R hR hL hN n x (k+1 : ℕ) S times hk hS)

/-- Complete closed-horizon identification of the actual infinite glued
path law with the actual canonical terminal-density horizon law. This
includes every integer prefix and all measurable evaluation-path events. -/
theorem pathLaw_restriction_eq_horizon (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (S : ℝ≥0) :
    (NaturalDoobPaths.pathLaw R hR hL hN n x).map (NaturalDoobHorizon.restrictPath n S) =
    (NaturalDoobHorizon.law R hL n S x).map (NaturalDoobHorizon.restrictPath n S) := by
  let μ := (NaturalDoobPaths.pathLaw R hR hL hN n x).map (NaturalDoobHorizon.restrictPath n S)
  let ν := (NaturalDoobHorizon.law R hL n S x).map (NaturalDoobHorizon.restrictPath n S)
  let : IsProbabilityMeasure (NaturalDoobHorizon.law R hL n S x) :=
    NaturalDoobHorizon.law_probability R hR hL hN n S S.2 x
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (NaturalDoobHorizon.restrictPath_measurable n S).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (NaturalDoobHorizon.restrictPath_measurable n S).aemeasurable).mpr inferInstance
  have hfinite (I : Finset (Set.Icc (0 : ℝ) (S : ℝ))) : μ.map I.restrict = ν.map I.restrict := by
    dsimp [μ,ν]
    rw [Measure.map_map (Finset.measurable_restrict _) (NaturalDoobHorizon.restrictPath_measurable n S),
      Measure.map_map (Finset.measurable_restrict _) (NaturalDoobHorizon.restrictPath_measurable n S)]
    let times : I → ℝ≥0 := fun i => ⟨i.val.val,i.val.property.1⟩
    exact pathLaw_finite_eval_eq_horizon R hR hL hN n x S times
      (fun i => by exact_mod_cast i.val.property.2)
  change μ = ν
  apply ext_of_generate_finite (measurableCylinders (fun _ : Set.Icc (0 : ℝ) (S : ℝ) =>
    NaturalKilledProcess.State (n+1))) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hA
    rw [MeasureTheory.cylinder,← Measure.map_apply (Finset.measurable_restrict _) hB,
      ← Measure.map_apply (Finset.measurable_restrict _) hB,hfinite]
  · exact measure_univ.trans measure_univ.symm

/-- The constructed sample-space process itself has the canonical source
FDD; the whole path-law identification is an actual measurable pushforward. -/
theorem process_fdd (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice (n+1)) :
    trajectoryLaw R hR hL hN n x {ω | ∀ j : Fin (m+1),
      NaturalDoobPaths.process n (times j) ω = some (chamberLive hL (a j))} =
      ENNReal.ofReal (DetStructures.fdd (DoobTransform.original R hL n)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  have h := pathLaw_fdd R hR hL hN x times hmono a
  rw [NaturalDoobPaths.pathLaw,Measure.map_apply UnitSegmentGlue.pathMap_measurable
    (NaturalDoobHorizon.measurableSet_cylinder hL times a)] at h
  exact h

                                                                          
                                             
theorem pathLaw_endpoint (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x y : Chamber R.lattice (n+1)) (t : ℝ≥0) :
    NaturalDoobPaths.pathLaw R hR hL hN n x {f | PathSpace.eval t f = some (chamberLive hL y)} =
      ENNReal.ofReal (DoobTransform.original R hL n t x y) := by
  have h := pathLaw_fdd R hR hL hN (m := 0) x (fun _ : Fin 1 => t) monotone_const (fun _ => y)
  have he : NaturalDoobHorizon.cylinder hL (fun _ : Fin 1 => t) (fun _ => y) =
      {f : NaturalDoobHorizon.Sample n | PathSpace.eval t f = some (chamberLive hL y)} := by
    ext f
    exact Fin.forall_fin_one
  rw [he] at h
  simpa only [DetStructures.Path.fdd_delta,Fin.prod_univ_zero,mul_one] using h

#print axioms process_fdd
#print axioms pathLaw_endpoint
#print axioms next_segment_mass
#print axioms samplePrefix_mass
#print axioms grid_fdd_product
#print axioms grid_eval_law_eq
#print axioms finite_eval_eq_horizon
#print axioms pathLaw_fdd
#print axioms pathLaw_restriction_eq_horizon
end KM.NaturalDoobPathFDD
