module

public import KM.Graphical.SharedKilledFinite
public import KM.Graphical.SharedKilledGenerator
public import KM.Graphical.AdmissibleKilledLocalization

                                                                            
                                                                       
                                                                             
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.Operator
namespace KM.Graphical.SharedKMCoupling
open SharedKilledFinite SharedKilledGenerator AdmissibleKilledLocalization InfiniteFlow
open UnboundedKilledPaths (chamberIntegers)

theorem arrowGenerator_eq (R : Rates) (dual : Bool) {n B : ℕ}
    (a b : Live (activeRates R dual) n B) :
    arrowGenerator (activeRates R dual) n B a b = killedGenerator R dual n B a.val b.val := by
  have ha : validConfig R (boxConfig a.val) := by
    simpa only [validConfig, active_lattice] using a.property
  have hb : validConfig R (boxConfig b.val) := by
    simpa only [validConfig, active_lattice] using b.property
  simpa only [arrowGenerator, liveRow, Subtype.ext_iff] using
    (arrow_sum_eq_killedGenerator R dual a.val b.val ha hb)

theorem exp_arrowGenerator_eq (R : Rates) (dual : Bool) {n B : ℕ}
    (a b : Live (activeRates R dual) n B) (t : ℝ) :
    NormedSpace.exp (t • arrowGenerator (activeRates R dual) n B) a b =
      NormedSpace.exp (t • killedGenerator R dual n B) a.val b.val := by
  classical
  symm
  apply FiniteKarlinMcGregor.exp_restrict _ _ Subtype.val Subtype.val_injective
    (fun i j => (arrowGenerator_eq R dual i j).symm) _ t a b
  intro i k hk
  have hn : ¬ validConfig R (boxConfig k) := by
    intro hv
    exact hk ⟨⟨k, by simpa only [validConfig, active_lattice] using hv⟩, rfl⟩
  simp [killedGenerator, hn]

theorem finite_endpoint_eq_finiteKilled (R : Rates) (hR : PositiveRates R) (dual : Bool)
    {n : ℕ} (B : ℕ) (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t)
    (hx : ∀ i, chamberIntegers x i ∈ box B) (hy : ∀ i, chamberIntegers y i ∈ box B) :
    law (activeRates R dual)
      {ω | row (activeRates R dual) B 0 t (chamberIntegers x) ω = chamberIntegers y} =
        ENNReal.ofReal (finiteKilled R dual B t x y) := by
  let A := activeRates R dual
  have hs (z : Chamber R.lattice n) (hz : ∀ i, chamberIntegers z i ∈ box B) :
      Safe A B (chamberIntegers z) :=
    ⟨by simpa only [A, validConfig, active_lattice] using chamber_valid z, hz⟩
  obtain ⟨a, ha⟩ := (safe_iff_exists_live A B _).mp (hs x hx)
  obtain ⟨b, hb⟩ := (safe_iff_exists_live A B _).mp (hs y hy)
  rw [← ha, ← hb]
  change mass A t a b = _
  have hh := congrArg (fun M : Matrix (Live A n B) (Live A n B) ℝ => M a b)
    (kernel_eq_exp A (active_channel_nonneg R hR dual) n B t ht)
  calc
    mass A t a b = ENNReal.ofReal (SharedKilledFinite.kernel A n B t a b) :=
      (ENNReal.ofReal_toReal (measure_ne_top (μ := law A) (endpoint A t a b))).symm
    _ = _ := by
      rw [hh, exp_arrowGenerator_eq R dual a b t,
        FiniteKarlinMcGregor.finiteKilled_entry R dual B t x y a.val b.val
          (congrFun ha) (congrFun hb)]

/-- Literal probability of simultaneous distinct live endpoints of the shared
source flow. Includes the dual's wall loss and signed bilateral coordinates. -/
theorem endpoint_eq_kmDet (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    law (activeRates R dual)
      {ω | (fun i => flow (activeRates R dual) 0 t (chamberIntegers x i) ω) =
        chamberIntegers y} = ENNReal.ofReal (kmDet R dual t x y) := by
  apply tendsto_nhds_unique (shared_endpoint_tendsto R hA dual x y t ht)
  apply (finiteKilled_tendsto_det R hA dual x y t ht).congr'
  filter_upwards [chamber_eventually_boxed x, chamber_eventually_boxed y] with B hx hy
  exact (finite_endpoint_eq_finiteKilled R hA.1 dual B x y t ht hx hy).symm

#print axioms arrowGenerator_eq
#print axioms finite_endpoint_eq_finiteKilled
#print axioms endpoint_eq_kmDet

end KM.Graphical.SharedKMCoupling
