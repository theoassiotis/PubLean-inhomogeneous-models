module

public import KM.KilledProduct
public import KM.BoundedKarlinMcGregor

/-! Karlin--McGregor for the actual independent bounded birth--death paths,
killed on collision or absorption at any real time up to the endpoint. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KM.IndependentKarlinMcGregor

theorem independent_killed_mass (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice (N + 1)) :
    killedMass E.rates dual t x y =
      (Measure.pi (fun i => BoundedPaths.pathLaw E dual
        (BoundedKarlinMcGregor.sourceRow E x i)))
        (KilledProduct.independentKilledEvent N t (BoundedKarlinMcGregor.sourceRow E y)) :=
  (BoundedKarlinMcGregor.killedMass_eq_survival E dual N t ht x y).trans
    (KilledProduct.pathLaw_killed_eq_independent_product E dual N t ht _ _)

theorem independent_killed_eq_det (E : BoundedPaths.Environment) (dual : Bool)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice (N + 1)) :
    (Measure.pi (fun i => BoundedPaths.pathLaw E dual
      (BoundedKarlinMcGregor.sourceRow E x i)))
        (KilledProduct.independentKilledEvent N t (BoundedKarlinMcGregor.sourceRow E y)) =
      ENNReal.ofReal (kmDet E.rates dual t x y) :=
  (independent_killed_mass E dual N t ht x y).symm.trans
    (BoundedKarlinMcGregor.killedKMIdentity E dual (N + 1) t ht x y).2

end KM.IndependentKarlinMcGregor
