module

public import KM.Graphical.AdmissibleKilledProcess
public import KM.Graphical.IndependentKilledFinite
public import KM.Graphical.SharedKMCoupling

/-! Actual collision-killed row paths and shared clock rows have the same
finite safe endpoint masses. Localization gives the literal Karlin–McGregor
identity for all admissible rates, both lattices and both parities. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace KM.Graphical.AdmissibleKilledKM
open AdmissibleKilledLocalization IndependentFiniteLocality InfiniteFlow
open UnboundedKilledPaths (observation chamberIntegers)

theorem finite_shared_eq_independent (R : Rates) (hR : PositiveRates R) (dual : Bool)
    {n : ℕ} (B : ℕ) (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t)
    (hx : ∀ i, chamberIntegers x i ∈ box B) (hy : ∀ i, chamberIntegers y i ∈ box B) :
    law (activeRates R dual)
      {ω | SharedKilledFinite.row (activeRates R dual) B 0 t (chamberIntegers x) ω = chamberIntegers y ∧
        ∀ u, 0 ≤ u → u ≤ t → SharedKilledFinite.Safe (activeRates R dual) B
          (SharedKilledFinite.row (activeRates R dual) B 0 u (chamberIntegers x) ω)} =
      ((AdmissibleIndependentPaths.clockLaw R dual n).map
        (paths (activeRates R dual) (box B) (chamberIntegers x)))
        (observation (validConfig R) t (chamberIntegers y)) := by
  let A := activeRates R dual
  have hsafe : SharedKilledFinite.Safe A B (chamberIntegers y) :=
    ⟨by simpa only [A, validConfig, SharedKilledGenerator.active_lattice] using chamber_valid y, hy⟩
  obtain ⟨b, hb⟩ := (SharedKilledFinite.safe_iff_exists_live A B _).mp hsafe
  have he :
      {ω | SharedKilledFinite.row A B 0 t (chamberIntegers x) ω = chamberIntegers y ∧
        ∀ u, 0 ≤ u → u ≤ t → SharedKilledFinite.Safe A B
          (SharedKilledFinite.row A B 0 u (chamberIntegers x) ω)} =ᵐ[law A]
      {ω | SharedKilledFinite.row A B 0 t (chamberIntegers x) ω = chamberIntegers y} := by
    filter_upwards [ae_noSimultaneous A] with ω hω
    simp only [← hb]
    exact propext (SharedKilledFinite.row_endpoint_iff_survival hω ht (chamberIntegers x) b).symm
  rw [measure_congr he, SharedKMCoupling.finite_endpoint_eq_finiteKilled R hR dual B x y t ht hx hy]
  exact (IndependentKilledFinite.finite_observation_eq_finiteKilled R hR dual B t ht x y hx hy).symm

theorem liveEndpointEvent_eq_kmDet (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    AdmissibleIndependentPaths.clockLaw R dual n (liveEndpointEvent R dual x y t) =
      ENNReal.ofReal (kmDet R dual t x y) := by
  apply tendsto_nhds_unique (independent_liveEndpoint_tendsto R hA dual x y t ht)
  apply (finiteKilled_tendsto_det R hA dual x y t ht).congr'
  filter_upwards [chamber_eventually_boxed x, chamber_eventually_boxed y] with B hx hy
  exact (IndependentKilledFinite.finite_observation_eq_finiteKilled R hA.1 dual B t ht x y hx hy).symm

                                                                          
                                                                         
theorem cadlagLaw_liveEndpoint_eq_kmDet (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    AdmissibleKilledProcess.cadlagLaw R dual x
      {f | PathSpace.eval t f = some (AdmissibleKilledProcess.chamberLive y)} =
      ENNReal.ofReal (kmDet R dual t x y) := by
  rw [AdmissibleKilledProcess.cadlagLaw_liveEndpoint R hA dual x y t ht,
    liveEndpointEvent_eq_kmDet R hA dual x y t ht]

#print axioms finite_shared_eq_independent
#print axioms cadlagLaw_liveEndpoint_eq_kmDet

end KM.Graphical.AdmissibleKilledKM
