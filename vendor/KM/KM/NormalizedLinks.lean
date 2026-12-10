module

public import KM.RecursiveHarmonic

/-! Actual stochastic normalizations of both alternating interlacing links,
source §7 (75),(76). The recursive h definitions are used here; their general
polynomial identification remains separate. The zero-particle Up link is
included. No chain harmonicity or spectral existence is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.NormalizedLinks
open RecursiveHarmonic

/-- h_(n,n) at its literal particle count; the empty row has weight one. -/
def lower (R : Rates) (hL : R.lattice = .halfLine) :
    (n : ℕ) → Chamber R.lattice n → ℝ
  | 0, _ => 1
  | n + 1, y => dual R hL n y

theorem lower_pos {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (y : Chamber R.lattice n) :
    0 < lower R hL n y := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => exact (positive hR hL n).2 y

/-- The actual recursive normalization identity, including n=0. -/
theorem original_eq_up (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : Chamber R.lattice (n + 1)) :
    original R hL n x = ∑' y, linkUp R x y * lower R hL n y := by
  cases n with
  | zero =>
    let y0 : Chamber R.lattice 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    have he (y : Chamber R.lattice 0) : y = y0 := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    rw [tsum_eq_single y0 (fun y hy => (hy (he y)).elim)]
    simp [linkUp, InterlacesUp, lower]
  | succ n => exact original_succ R hL n x

def up (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) (y : Chamber R.lattice n) : ℝ :=
  linkUp R x y * lower R hL n y / original R hL n x

def same (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x y : Chamber R.lattice (n + 1)) : ℝ :=
  linkSame R x y * original R hL n y / dual R hL n x

theorem up_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) (y : Chamber R.lattice n) :
    0 ≤ up R hL x y :=
  div_nonneg (mul_nonneg (UpIntertwining.linkUp_nonneg R hR x y)
    (lower_pos hR hL n y).le) ((positive hR hL n).1 x).le

theorem same_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x y : Chamber R.lattice (n + 1)) : 0 ≤ same R hL x y :=
  div_nonneg (mul_nonneg (LinkIntertwining.linkSame_nonneg R hR x y)
    ((positive hR hL n).1 y).le) ((positive hR hL n).2 x).le

theorem up_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) : HasSum (up R hL x) 1 := by
  have h := (up_summable hL x (lower R hL n)).hasSum.div_const (original R hL n x)
  rw [← original_eq_up R hL n x, div_self ((positive hR hL n).1 x).ne'] at h
  exact h

theorem same_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) : HasSum (same R hL x) 1 := by
  have h := (same_summable hL x (original R hL n)).hasSum.div_const (dual R hL n x)
  rw [← dual_eq R hL n x, div_self ((positive hR hL n).2 x).ne'] at h
  exact h

theorem up_countingProbability {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) : DetStructures.CountingProbability (up R hL x) :=
  ⟨up_nonneg hR hL x, (up_hasSum hR hL x).summable, (up_hasSum hR hL x).tsum_eq⟩

theorem same_countingProbability {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) : DetStructures.CountingProbability (same R hL x) :=
  ⟨same_nonneg hR hL x, (same_hasSum hR hL x).summable, (same_hasSum hR hL x).tsum_eq⟩

/-- An actual probability mass function on the lower row, not a desired-law
assumption. The normalization proof is supplied above. -/
def upPMF {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice (n + 1)) : PMF (Chamber R.lattice n) :=
  ⟨fun y => ENNReal.ofReal (up R hL x y), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (up_nonneg hR hL x)
      (up_hasSum hR hL x).summable, (up_hasSum hR hL x).tsum_eq,
      ENNReal.ofReal_one]⟩

def samePMF {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice (n + 1)) : PMF (Chamber R.lattice (n + 1)) :=
  ⟨fun y => ENNReal.ofReal (same R hL x y), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (same_nonneg hR hL x)
      (same_hasSum hR hL x).summable, (same_hasSum hR hL x).tsum_eq,
      ENNReal.ofReal_one]⟩

@[simp] theorem upPMF_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice (n + 1)) (y : Chamber R.lattice n) :
    upPMF hR hL x y = ENNReal.ofReal (up R hL x y) := rfl

@[simp] theorem samePMF_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ}
    (x y : Chamber R.lattice (n + 1)) :
    samePMF hR hL x y = ENNReal.ofReal (same R hL x y) := rfl

end KM.NormalizedLinks
