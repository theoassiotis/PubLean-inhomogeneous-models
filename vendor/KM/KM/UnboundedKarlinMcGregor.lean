module
public import KM.BoundedRateLocalization

/-! Killed Karlin--McGregor for the actual minimal killed-generator kernels
of arbitrary positive reflecting half-line rates. This identifies the
independently defined killed matrix-exhaustion kernel with the determinant.
An unbounded killed path-law interpretation is a separate obligation.

Numerical
localization makes the literal killed generator matrices equal before
comparing their actual matrix exponentials. The finite probability bounds
and nested-box comparisons are imported only for the constructed bounded
extension. `BoundedKarlinMcGregor.finiteKilled_eq_det_all` is the checked
finite algebraic determinant identity for arbitrary reflecting half-line
rates, including outside-box endpoints. Matrix determinant continuity uses
the proved finite one-particle minimal limits. `iSup_eq_of_tendsto` receives
proved monotonicity and convergence, not a desired killed-limit premise. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator
namespace KM.UnboundedKarlinMcGregor
open BoundedRateLocalization

private theorem active_birth_localized (R : Rates) (dual : Bool) (N : ℕ) (x : ℤ)
    (hx : 0 ≤ x) (hN : x+1 ≤ N) :
    (activeRates (localizedRates R N) dual).birth x = (activeRates R dual).birth x := by
  cases dual
  · exact localizedRates_birth R N x hx (by omega)
  · exact localizedRates_death R N (x+1) (by omega) hN

private theorem active_death_localized (R : Rates) (dual : Bool) (N : ℕ) (x : ℤ)
    (hx : 0 ≤ x) (hN : x+1 ≤ N) :
    (activeRates (localizedRates R N) dual).death x = (activeRates R dual).death x := by
  cases dual
  · exact localizedRates_death R N x hx (by omega)
  · exact localizedRates_birth R N x hx (by omega)

/-- Actual n-particle killed generators agree under localization, including
collision killing, box-edge loss and the dual death at the wall. -/
theorem killedGenerator_eq_localized (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B N : ℕ) (hBN : B+1 ≤ N) :
    killedGenerator R dual n B = killedGenerator (localizedRates R N) dual n B := by
  have hvalid (a : BoxConfig n B) : validConfig (localizedRates R N) (boxConfig a) ↔ validConfig R (boxConfig a) := by
    simp [validConfig,localizedRates,hL]
  ext a b
  by_cases ha : validConfig R (boxConfig a)
  · have hb (i : Fin n) : (activeRates (localizedRates R N) dual).birth (boxConfig a i) =
        (activeRates R dual).birth (boxConfig a i) := by
      have hx : 0 ≤ boxConfig a i := by simpa [InLattice,hL] using ha.2 i
      have hB : boxConfig a i ≤ (B : ℤ) := by have := (a i).isLt; dsimp [boxConfig,boxSite]; omega
      exact active_birth_localized R dual N _ hx (by omega)
    have hd (i : Fin n) : (activeRates (localizedRates R N) dual).death (boxConfig a i) =
        (activeRates R dual).death (boxConfig a i) := by
      have hx : 0 ≤ boxConfig a i := by simpa [InLattice,hL] using ha.2 i
      have hB : boxConfig a i ≤ (B : ℤ) := by have := (a i).isLt; dsimp [boxConfig,boxSite]; omega
      exact active_death_localized R dual N _ hx (by omega)
    simp only [killedGenerator,hvalid,hb,hd]
  · simp [killedGenerator,hvalid,ha]

/-- Actual coordinate-preserving transport to the reflecting half-line
chamber, with all strict inequalities retained. -/
def halfLineChamber {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ} (x : Chamber R.lattice n) :
    Chamber .halfLine n :=
  ⟨fun i => ⟨(x.val i).val,Or.inr (by simpa [InLattice,hL] using (x.val i).property)⟩,
    fun i j hij => x.property hij⟩

@[simp] theorem halfLineChamber_val {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice n) (i : Fin n) : ((halfLineChamber hL x).val i).val = (x.val i).val := rfl

/-- Exact finite killed-kernel equality with the actually constructed
bounded localization. The empty chamber is included. -/
theorem finiteKilled_eq_localized (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B N : ℕ) (hBN : B+1 ≤ N) (t : ℝ) (x y : Chamber R.lattice n) :
    finiteKilled R dual B t x y = finiteKilled (localizedRates R N) dual B t
      (halfLineChamber hL x) (halfLineChamber hL y) := by
  simp only [finiteKilled,killedGenerator_eq_localized R hL dual n B N hBN,halfLineChamber_val]

/-- Nonnegativity of every actual finite killed-generator entry, without a
global bound on the original rates. -/
theorem finiteKilled_nonneg {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    0 ≤ finiteKilled R dual B t x y := by
  rw [finiteKilled_eq_localized R hL dual n B (B+1) le_rfl]
  exact BoundedKarlinMcGregor.finiteKilled_nonneg_all (environment R hR hL (B+1)) dual n B t ht
    (halfLineChamber hL x) (halfLineChamber hL y)

theorem finiteKilled_le_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (n B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    finiteKilled R dual B t x y ≤ 1 := by
  rw [finiteKilled_eq_localized R hL dual n B (B+1) le_rfl]
  exact BoundedKarlinMcGregor.finiteKilled_le_one_all (environment R hR hL (B+1)) dual n B t ht
    (halfLineChamber hL x) (halfLineChamber hL y)

/-- Nested killed boxes compare inside one common actual bounded extension. -/
theorem finiteKilled_monotone {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    Monotone (fun B : ℕ => finiteKilled R dual B t x y) := by
  intro B C hBC
  dsimp only
  rw [finiteKilled_eq_localized R hL dual n B (C+1) (by omega),
    finiteKilled_eq_localized R hL dual n C (C+1) le_rfl]
  exact BoundedKarlinMcGregor.finiteKilled_monotone_all (environment R hR hL (C+1)) dual n t ht
    (halfLineChamber hL x) (halfLineChamber hL y) hBC

/-- Continuity of the actual finite determinant identifies the killed-entry
limit after the one-particle minimal entries have been proved finite. -/
theorem finiteKilled_tendsto {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    Tendsto (fun B : ℕ => finiteKilled R dual B t x y) atTop (𝓝 (kmDet R dual t x y)) := by
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun B i j => finiteTransition R dual B t (x.val i).val (y.val j).val
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => transition R dual t (x.val i) (y.val j)
  have hm : Tendsto A atTop (𝓝 D) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact BoundedRateLocalization.finiteTransition_tendsto hR hL dual t ht (x.val i) (y.val j)
  have hd := ((continuous_id : Continuous (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)).matrix_det.tendsto D).comp hm
  simpa only [A,D,Function.comp_def,id_eq,BoundedKarlinMcGregor.finiteKilled_eq_det_all R hL,kmDet] using hd

theorem killedMass_le_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    killedMass R dual t x y ≤ 1 := by
  apply iSup_le
  intro B
  exact ENNReal.ofReal_le_one.mpr (finiteKilled_le_one hR hL dual n B t ht x y)

                                                                         
                                                                          
                                                                            
                    
theorem killedKMIdentity {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) :
    KilledKMIdentity R := by
  intro dual n t ht x y
  have hlim := finiteKilled_tendsto hR hL dual n t ht x y
  refine ⟨ge_of_tendsto hlim (Eventually.of_forall fun B => finiteKilled_nonneg hR hL dual n B t ht x y),?_⟩
  exact iSup_eq_of_tendsto
    (fun B C hBC => ENNReal.ofReal_le_ofReal (finiteKilled_monotone hR hL dual n t ht x y hBC))
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim)

end KM.UnboundedKarlinMcGregor
