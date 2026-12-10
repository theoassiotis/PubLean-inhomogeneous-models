module

public import KM.Graphical.AdmissibleKilledKM
public import KM.Graphical.AdmissibleKilledCemeteryMarkov

/-! The kernel of the actual killed càdlàg Markov process consists of the
source live determinants and their missing mass at the absorbing state. -/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace KM.Graphical.AdmissibleKilledCemeteryMarkov
open AdmissibleKilledProcess (chamberLive liveChamber_chamberLive)

theorem kernel_live_eq_kmDet (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ≥0) :
    kernel R dual t (some (chamberLive x)) (some (chamberLive y)) =
      ENNReal.ofReal (kmDet R dual t x y) := by
  simp only [kernel, pathLaw, liveChamber_chamberLive]
  exact AdmissibleKilledKM.cadlagLaw_liveEndpoint_eq_kmDet R hA dual x y t t.2

theorem kernel_cemetery_eq_kmDet (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x : Chamber R.lattice n) (t : ℝ≥0) :
    kernel R dual t (some (chamberLive x)) (none) =
      1 - ∑' y : Chamber R.lattice n, ENNReal.ofReal (kmDet R dual t x y) := by
  simp_rw [kernel_cemetery R dual, kernel_live_eq_kmDet R hA dual]

#print axioms kernel_live_eq_kmDet
#print axioms kernel_cemetery_eq_kmDet
end KM.Graphical.AdmissibleKilledCemeteryMarkov
