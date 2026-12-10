module

public import KM.NaturalDoobHorizonFDD
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Actual infinite chain of canonical original Doob unit path segments.
The next segment is sampled from the explicit horizon-one terminal-density
law at the previous live endpoint. Ionescu--Tulcea supplies an actual
probability on countably many segments, without a standard-Borel premise on
the inherited càdlàg evaluation space. A whole-time path identification is
separate from this meaning-carrying segment construction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Set Finset Preorder
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalDoobSegments
open Graphical NaturalKilledProcess

abbrev Segment (n : ℕ) := NaturalDoobHorizon.Sample n
abbrev History (n k : ℕ) := Finset.Iic k → Segment n
abbrev Sample (n : ℕ) := ℕ → Segment n

/-- Cemetery fallback makes the sampling kernel defined everywhere. Its
branch is never used along the proved probability-one live segment chain. -/
def endpointStart {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n+1)) : NaturalKilledProcess.State (n+1) → Chamber R.lattice (n+1)
  | none => x
  | some y => liveChamber hL y

/-- The actual unit-segment sampling kernel depends measurably only on the
countable previous terminal state. -/
def nextKernel (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (k : ℕ) : Kernel (History n k) (Segment n) where
  toFun ω := NaturalDoobHorizon.law R hL n 1
    (endpointStart hL x (PathSpace.eval 1 (ω ⟨k,Finset.mem_Iic.mpr le_rfl⟩)))
  measurable' := (measurable_of_countable (fun z : NaturalKilledProcess.State (n+1) =>
    NaturalDoobHorizon.law R hL n 1 (endpointStart hL x z))).comp
      ((PathSpace.measurable_eval 1).comp (show Measurable (fun ω : History n k => ω ⟨k,Finset.mem_Iic.mpr le_rfl⟩) from measurable_pi_apply _))

theorem nextKernel_markov (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (k : ℕ) : IsMarkovKernel (nextKernel R hL n x k) :=
by
  constructor
  intro ω
  change IsProbabilityMeasure (NaturalDoobHorizon.law R hL n 1
    (endpointStart hL x (PathSpace.eval 1 (ω ⟨k,Finset.mem_Iic.mpr le_rfl⟩))))
  exact NaturalDoobHorizon.law_probability R hR hL hN n 1 zero_le_one _

/-- Explicit Ionescu--Tulcea probability law on the full sequence of unit
segments. Every measure used in its kernel is the actual canonical tilt. -/
def trajectoryLaw (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) : Measure (Sample n) :=
  letI : ∀ k, IsMarkovKernel (nextKernel R hL n x k) := nextKernel_markov R hR hL hN n x
  Kernel.trajMeasure (NaturalDoobHorizon.law R hL n 1 x) (nextKernel R hL n x)

instance trajectoryLaw_probability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) : IsProbabilityMeasure (trajectoryLaw R hR hL hN n x) := by
  let := NaturalDoobHorizon.law_probability R hR hL hN n 1 zero_le_one x
  unfold trajectoryLaw
  infer_instance

/-- Initial projection of the arbitrary-measurable Ionescu--Tulcea law. -/
theorem trajMeasure_map_zero {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    (κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → X i) (X (k+1)))
    [∀ k, IsMarkovKernel (κ k)] (μ : Measure (X 0)) :
    (Kernel.trajMeasure μ κ).map (fun ω => ω 0) = μ := by
  have he : (fun ω : (k : ℕ) → X k => ω 0) =
      (fun ω : (i : Finset.Iic (0 : ℕ)) → X i => ω ⟨0,Finset.mem_Iic.mpr le_rfl⟩) ∘ (frestrictLe 0) := rfl
  have hk : (Kernel.traj κ 0).map (fun ω => ω 0) =
      Kernel.deterministic (fun ω : (i : Finset.Iic (0 : ℕ)) → X i => ω ⟨0,Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _) := by
    rw [he,Kernel.map_comp_right _ (measurable_frestrictLe _) (measurable_pi_apply _),
      Kernel.traj_map_frestrictLe,Kernel.partialTraj_self,Kernel.id_map]
  rw [Kernel.trajMeasure,Measure.map_comp _ _ (measurable_pi_apply _),hk,
    Measure.deterministic_comp_eq_map,Measure.map_map]
  · exact Measure.map_id
  · exact measurable_pi_apply _
  · exact (MeasurableEquiv.piUnique _).symm.measurable

/-- The first sampled segment has exactly the actual horizon-one law. -/
theorem trajectoryLaw_map_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    (trajectoryLaw R hR hL hN n x).map (fun ω => ω 0) = NaturalDoobHorizon.law R hL n 1 x := by
  let : ∀ k, IsMarkovKernel (nextKernel R hL n x k) := nextKernel_markov R hR hL hN n x
  unfold trajectoryLaw
  exact trajMeasure_map_zero _ _

/-- Actual Ionescu--Tulcea one-step joint law on the previous full history
and the next entire unit path segment. -/
theorem trajectory_pair_map (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (k : ℕ) :
    (trajectoryLaw R hR hL hN n x).map (frestrictLe k) ⊗ₘ nextKernel R hL n x k =
      (trajectoryLaw R hR hL hN n x).map (fun ω => (frestrictLe k ω,ω (k+1))) := by
  let : ∀ k, IsMarkovKernel (nextKernel R hL n x k) := nextKernel_markov R hR hL hN n x
  let := NaturalDoobHorizon.law_probability R hR hL hN n 1 zero_le_one x
  unfold trajectoryLaw
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

/-- Each sampled successor is live on the whole closed unit interval and
starts at the actual previous endpoint (with a totalized cemetery fallback). -/
theorem ae_successor (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (k : ℕ) :
    ∀ᵐ ω ∂trajectoryLaw R hR hL hN n x,
      NaturalDoobHorizon.HorizonLive n 1 (ω (k+1)) ∧
      PathSpace.eval 0 (ω (k+1)) = some (chamberLive hL
        (endpointStart hL x (PathSpace.eval 1 (ω k)))) := by
  let q : History n k × Segment n → Prop := fun p =>
    NaturalDoobHorizon.HorizonLive n 1 p.2 ∧ PathSpace.eval 0 p.2 = some (chamberLive hL
      (endpointStart hL x (PathSpace.eval 1 (p.1 ⟨k,Finset.mem_Iic.mpr le_rfl⟩))))
  have hqm : MeasurableSet {p | q p} := by
    apply MeasurableSet.inter
      ((NaturalDoobHorizon.measurableSet_horizonLive n 1 zero_le_one).preimage measurable_snd)
    apply measurableSet_eq_fun ((PathSpace.measurable_eval 0).comp measurable_snd)
    exact (measurable_of_countable (fun z : NaturalKilledProcess.State (n+1) =>
      some (chamberLive hL (endpointStart hL x z)))).comp
      ((PathSpace.measurable_eval 1).comp
        (show Measurable (fun p : History n k × Segment n =>
          p.1 ⟨k,Finset.mem_Iic.mpr le_rfl⟩) from
          (measurable_pi_apply _).comp measurable_fst))
  have hpair : ∀ᵐ p ∂((trajectoryLaw R hR hL hN n x).map (frestrictLe k) ⊗ₘ nextKernel R hL n x k),
      q p := by
    apply Measure.ae_compProd_of_ae_ae hqm
    apply ae_of_all
    intro p
    exact (NaturalDoobHorizon.ae_horizonLive R hL n 1 zero_le_one _).and
      (NaturalDoobHorizon.ae_initial R hL n 1 _)
  rw [trajectory_pair_map R hR hL hN n x k] at hpair
  exact ae_of_ae_map ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k+1))).aemeasurable hpair

/-- One common event supplies whole-unit noncollision for every segment. -/
theorem ae_all_live (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ ω ∂trajectoryLaw R hR hL hN n x,
      ∀ k, NaturalDoobHorizon.HorizonLive n 1 (ω k) := by
  apply ae_all_iff.mpr
  intro k
  cases k with
  | zero =>
    have h := NaturalDoobHorizon.ae_horizonLive R hL n 1 zero_le_one x
    rw [← trajectoryLaw_map_zero R hR hL hN n x] at h
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  | succ k => exact (ae_successor R hR hL hN n x k).mono (fun _ h => h.1)

/-- The actual successive endpoints match on one probability-one event;
the everywhere-defined cemetery fallback disappears from this statement. -/
theorem ae_endpoint_gluing (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ ω ∂trajectoryLaw R hR hL hN n x,
      ∀ k, PathSpace.eval 0 (ω (k+1)) = PathSpace.eval 1 (ω k) := by
  have hsucc : ∀ᵐ ω ∂trajectoryLaw R hR hL hN n x, ∀ k,
      PathSpace.eval 0 (ω (k+1)) = some (chamberLive hL
        (endpointStart hL x (PathSpace.eval 1 (ω k)))) :=
    ae_all_iff.mpr (fun k => (ae_successor R hR hL hN n x k).mono (fun _ h => h.2))
  filter_upwards [ae_all_live R hR hL hN n x,hsucc] with ω hl hs k
  have hne := hl k 1 zero_le_one le_rfl
  cases he : PathSpace.eval 1 (ω k) with
  | none => exact False.elim (hne he)
  | some y => simpa only [he,endpointStart,chamberLive_liveChamber] using hs k

/-- The infinite segment chain has the literal prescribed source initial row. -/
theorem ae_initial (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ ω ∂trajectoryLaw R hR hL hN n x, PathSpace.eval 0 (ω 0) = some (chamberLive hL x) := by
  have h := NaturalDoobHorizon.ae_initial R hL n 1 x
  rw [← trajectoryLaw_map_zero R hR hL hN n x] at h
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

#print axioms trajectoryLaw_probability
#print axioms trajectoryLaw_map_zero
#print axioms ae_all_live
#print axioms ae_endpoint_gluing
#print axioms ae_initial
end KM.NaturalDoobSegments
