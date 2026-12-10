module

public import KM.NormalizedLinks
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Actual finite alternating Gibbs laws constructed from the normalized
interlacing links. The top row may have any PMF. No identification with a
time-evolved push-block law is assumed or claimed here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.GibbsTower

/-- Rows from the bottom original singleton through an original top row. -/
def OriginalTower (R : Rates) : ℕ → Type
  | 0 => Chamber R.lattice 1
  | n + 1 => (OriginalTower R n × Chamber R.lattice (n + 1)) ×
      Chamber R.lattice (n + 2)

/-- A tower with one further same-size dual row at its top. -/
abbrev DualTower (R : Rates) (n : ℕ) := OriginalTower R n × Chamber R.lattice (n + 1)

def originalTop (R : Rates) : (n : ℕ) → OriginalTower R n → Chamber R.lattice (n + 1)
  | 0, x => x
  | _ + 1, x => x.2

def dualTop (R : Rates) (n : ℕ) (x : DualTower R n) : Chamber R.lattice (n + 1) := x.2

/-- Recursively sample lower rows using the actual normalized PMFs. -/
def originalGiven {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) :
    (n : ℕ) → Chamber R.lattice (n + 1) → PMF (OriginalTower R n)
  | 0, x => PMF.pure x
  | n + 1, x =>
    ((NormalizedLinks.upPMF hR hL x).bind fun y =>
      (((NormalizedLinks.samePMF hR hL y).bind (originalGiven hR hL n)).map
        fun p => (p, y))).map fun p => (p, x)

def dualGiven {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (x : Chamber R.lattice (n + 1)) : PMF (DualTower R n) :=
  ((NormalizedLinks.samePMF hR hL x).bind (originalGiven hR hL n)).map fun p => (p, x)

theorem originalGiven_succ {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 2)) :
    originalGiven hR hL (n + 1) x =
      ((NormalizedLinks.upPMF hR hL x).bind (dualGiven hR hL n)).map fun p => (p, x) := rfl

/-- Literal product of normalized link masses, with empty product one. -/
def originalWeight (R : Rates) (hL : R.lattice = .halfLine) :
    (n : ℕ) → OriginalTower R n → ℝ≥0∞
  | 0, _ => 1
  | n + 1, x =>
    ENNReal.ofReal (NormalizedLinks.up R hL x.2 x.1.2) *
      (ENNReal.ofReal (NormalizedLinks.same R hL x.1.2 (originalTop R n x.1.1)) *
        originalWeight R hL n x.1.1)

def dualWeight (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : DualTower R n) : ℝ≥0∞ :=
  ENNReal.ofReal (NormalizedLinks.same R hL x.2 (originalTop R n x.1)) *
    originalWeight R hL n x.1

def originalLaw {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) : PMF (OriginalTower R n) :=
  top.bind (originalGiven hR hL n)

def dualLaw {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) : PMF (DualTower R n) :=
  top.bind (dualGiven hR hL n)

/-- Appending a fixed coordinate preserves the first coordinate's exact
mass and gives zero to a different appended coordinate. -/
theorem map_pair_apply {α β : Type*} (p : PMF α) (x y : β) (a : α) :
    (p.map fun b => (b, x)) (a, y) = if y = x then p a else 0 := by
  rw [PMF.map_apply]
  by_cases h : y = x
  · subst y
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq, h]

private theorem dualGiven_apply_of {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ)
    (ho : ∀ x p, originalGiven hR hL n x p =
      if originalTop R n p = x then originalWeight R hL n p else 0)
    (x : Chamber R.lattice (n + 1)) (p : DualTower R n) :
    dualGiven hR hL n x p =
      if dualTop R n p = x then dualWeight R hL n p else 0 := by
  rcases p with ⟨p, y⟩
  rw [dualGiven, map_pair_apply]
  simp_rw [PMF.bind_apply, ho, mul_ite, mul_zero]
  simp [NormalizedLinks.samePMF_apply, dualTop, dualWeight, eq_comm]
  split_ifs with h
  · subst y
    rfl
  · rfl

/-- Exact product density for the conditional original tower sampler. -/
theorem originalGiven_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (p : OriginalTower R n) :
    originalGiven hR hL n x p =
      if originalTop R n p = x then originalWeight R hL n p else 0 := by
  induction n with
  | zero => simp [originalGiven, originalTop, originalWeight, PMF.pure_apply, eq_comm]
  | succ n ih =>
    rcases p with ⟨⟨p, y⟩, w⟩
    change (((NormalizedLinks.upPMF hR hL x).bind (dualGiven hR hL n)).map
      fun q => (q, x)) ((p, y), w) =
      if w = x then ENNReal.ofReal (NormalizedLinks.up R hL w y) *
        dualWeight R hL n (p, y) else 0
    rw [map_pair_apply]
    simp_rw [PMF.bind_apply, dualGiven_apply_of hR hL n ih, mul_ite, mul_zero]
    simp only [dualTop, NormalizedLinks.upPMF_apply]
    by_cases h : w = x
    · subst w
      simp
    · simp [h]

theorem dualGiven_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (p : DualTower R n) :
    dualGiven hR hL n x p =
      if dualTop R n p = x then dualWeight R hL n p else 0 :=
  dualGiven_apply_of hR hL n (originalGiven_apply hR hL n) x p

/-- Arbitrary-top Gibbs density is the top mass times the exact link product. -/
theorem originalLaw_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (p : OriginalTower R n) :
    originalLaw hR hL n top p = top (originalTop R n p) * originalWeight R hL n p := by
  simp [originalLaw, PMF.bind_apply, originalGiven_apply, mul_ite]

theorem dualLaw_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (p : DualTower R n) :
    dualLaw hR hL n top p = top (dualTop R n p) * dualWeight R hL n p := by
  simp [dualLaw, PMF.bind_apply, dualGiven_apply, mul_ite]

theorem originalGiven_map_top {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    (originalGiven hR hL n x).map (originalTop R n) = PMF.pure x := by
  cases n with
  | zero => simp [originalGiven, originalTop, PMF.pure_map]
  | succ n =>
    rw [originalGiven_succ, PMF.map_comp]
    exact PMF.map_const _ _

theorem dualGiven_map_top {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    (dualGiven hR hL n x).map (dualTop R n) = PMF.pure x := by
  rw [dualGiven, PMF.map_comp]
  exact PMF.map_const _ _

/-- The Gibbs law has precisely its prescribed arbitrary top marginal. -/
theorem originalLaw_map_top {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    (originalLaw hR hL n top).map (originalTop R n) = top := by
  rw [originalLaw, PMF.map_bind]
  simp_rw [originalGiven_map_top]
  exact PMF.bind_pure top

theorem dualLaw_map_top {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    (dualLaw hR hL n top).map (dualTop R n) = top := by
  rw [dualLaw, PMF.map_bind]
  simp_rw [dualGiven_map_top]
  exact PMF.bind_pure top

def OriginalAdmissible (R : Rates) : (n : ℕ) → OriginalTower R n → Prop
  | 0, _ => True
  | n + 1, p => OriginalAdmissible R n p.1.1 ∧
      InterlacesSame (originalTop R n p.1.1) p.1.2 ∧ InterlacesUp p.1.2 p.2

def DualAdmissible (R : Rates) (n : ℕ) (p : DualTower R n) : Prop :=
  OriginalAdmissible R n p.1 ∧ InterlacesSame (originalTop R n p.1) p.2

theorem up_mass_ne_zero_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ} (x : Chamber R.lattice (n + 1))
    (y : Chamber R.lattice n) :
    ENNReal.ofReal (NormalizedLinks.up R hL x y) ≠ 0 ↔ InterlacesUp y x := by
  by_cases h : InterlacesUp y x
  · have hp : 0 < NormalizedLinks.up R hL x y := by
      unfold NormalizedLinks.up
      rw [linkUp, ite_eq_left h]
      exact div_pos (mul_pos (Finset.prod_pos fun i _ => hR.dualWeight_pos (y.val i).property)
        (NormalizedLinks.lower_pos hR hL n y)) ((RecursiveHarmonic.positive hR hL n).1 x)
    exact iff_of_true (ENNReal.ofReal_pos.mpr hp).ne' h
  · simp [NormalizedLinks.up, linkUp, h]

theorem same_mass_ne_zero_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ} (x y : Chamber R.lattice (n + 1)) :
    ENNReal.ofReal (NormalizedLinks.same R hL x y) ≠ 0 ↔ InterlacesSame y x := by
  by_cases h : InterlacesSame y x
  · have hp : 0 < NormalizedLinks.same R hL x y := by
      unfold NormalizedLinks.same
      rw [linkSame, ite_eq_left h]
      exact div_pos (mul_pos (Finset.prod_pos fun i _ => hR.weight_pos (y.val i).property)
        ((RecursiveHarmonic.positive hR hL n).1 y)) ((RecursiveHarmonic.positive hR hL n).2 x)
    exact iff_of_true (ENNReal.ofReal_pos.mpr hp).ne' h
  · simp [NormalizedLinks.same, linkSame, h]

theorem originalWeight_ne_zero_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (p : OriginalTower R n) :
    originalWeight R hL n p ≠ 0 ↔ OriginalAdmissible R n p := by
  induction n with
  | zero => simp [originalWeight, OriginalAdmissible]
  | succ n ih =>
    simp only [originalWeight, ne_eq, mul_eq_zero, not_or, up_mass_ne_zero_iff hR hL,
      same_mass_ne_zero_iff hR hL, ih, OriginalAdmissible]
    tauto

theorem dualWeight_ne_zero_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (p : DualTower R n) :
    dualWeight R hL n p ≠ 0 ↔ DualAdmissible R n p := by
  simp only [dualWeight, ne_eq, mul_eq_zero, not_or, same_mass_ne_zero_iff hR hL,
    originalWeight_ne_zero_iff hR hL, DualAdmissible]
  tauto

theorem originalGiven_mem_support_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (p : OriginalTower R n) :
    p ∈ (originalGiven hR hL n x).support ↔
      originalTop R n p = x ∧ OriginalAdmissible R n p := by
  rw [PMF.mem_support_iff, originalGiven_apply]
  by_cases h : originalTop R n p = x <;>
    simp [h, originalWeight_ne_zero_iff hR hL]

theorem dualGiven_mem_support_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (p : DualTower R n) :
    p ∈ (dualGiven hR hL n x).support ↔
      dualTop R n p = x ∧ DualAdmissible R n p := by
  rw [PMF.mem_support_iff, dualGiven_apply]
  by_cases h : dualTop R n p = x <;>
    simp [h, dualWeight_ne_zero_iff hR hL]

/-- The link-product density above a fixed top is normalized. -/
theorem originalWeight_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    HasSum (fun p : OriginalTower R n =>
      if originalTop R n p = x then originalWeight R hL n p else 0) 1 := by
  convert (originalGiven hR hL n x).hasSum_coe_one using 1
  funext p
  exact (originalGiven_apply hR hL n x p).symm

theorem dualWeight_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    HasSum (fun p : DualTower R n =>
      if dualTop R n p = x then dualWeight R hL n p else 0) 1 := by
  convert (dualGiven hR hL n x).hasSum_coe_one using 1
  funext p
  exact (dualGiven_apply hR hL n x p).symm

/-- Exact admissible support, including the arbitrary top-row support. -/
theorem originalLaw_mem_support_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (p : OriginalTower R n) :
    p ∈ (originalLaw hR hL n top).support ↔
      originalTop R n p ∈ top.support ∧ OriginalAdmissible R n p := by
  rw [PMF.mem_support_iff, originalLaw_apply, mul_ne_zero_iff,
    originalWeight_ne_zero_iff hR hL]
  rfl

theorem dualLaw_mem_support_iff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1)))
    (p : DualTower R n) :
    p ∈ (dualLaw hR hL n top).support ↔
      dualTop R n p ∈ top.support ∧ DualAdmissible R n p := by
  rw [PMF.mem_support_iff, dualLaw_apply, mul_ne_zero_iff,
    dualWeight_ne_zero_iff hR hL]
  rfl

#print axioms originalGiven_apply
#print axioms dualGiven_apply
#print axioms originalLaw_map_top
#print axioms dualLaw_map_top
#print axioms originalLaw_mem_support_iff
#print axioms dualLaw_mem_support_iff

end KM.GibbsTower
