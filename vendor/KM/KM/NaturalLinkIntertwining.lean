module

public import KM.LinkIntertwining
public import KM.MinimalRealSemigroup
public import KM.UnboundedKarlinMcGregor

/-! Same-size source intertwining on the full reflecting half-line, conditional
only on actual Siegmund duality. This ports the checked countable Cauchy--Binet
proof of `KM.LinkIntertwining`; all analytic entry and chamber sums converge. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
namespace KM.NaturalLinkIntertwining
open LinkIntertwining

abbrev liveEquiv (R : Rates) (hL : R.lattice = .halfLine) :=
  RateRowSubMarkov.halfLineSiteEquiv R hL

abbrev liveSite (R : Rates) (hL : R.lattice = .halfLine) (k : ℕ) : Site R.lattice :=
  liveEquiv R hL k

theorem transition_summable (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x : Site R.lattice) :
    Summable (fun k : ℕ => transition R dual t x (liveSite R hL k)) :=
  (MinimalRealSemigroup.transition_summable hR hL dual t ht x).comp_injective
    (liveEquiv R hL).injective

theorem left_entry_summable (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    Summable (fun k : ℕ => transition R true t x (liveSite R hL k) *
      orderLink R (liveSite R hL k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (MinimalRealSemigroup.transition_nonneg R true t _ _)
      (orderLink_nonneg R hR _ _))
    (fun k => ?_)
    ((transition_summable R hR hL true t ht x).mul_right (weight R y.val))
  by_cases h : y ≤ liveSite R hL k
  · simp [orderLink, h]
  · simp only [orderLink, ite_eq_right h, mul_zero]
    exact mul_nonneg (MinimalRealSemigroup.transition_nonneg R true t _ _)
      (hR.weight_pos y.property).le

theorem right_entry_summable (R : Rates) (hL : R.lattice = .halfLine)
    (t : ℝ) (x y : Site R.lattice) :
    Summable (fun k : ℕ => orderLink R x (liveSite R hL k) *
      transition R false t (liveSite R hL k) y) := by
  obtain ⟨n, rfl⟩ := ((liveEquiv R hL).bijective).2 x
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro k hk
  have hkn : ¬ liveSite R hL k ≤ liveSite R hL n := by
    change ¬ (k : ℤ) ≤ (n : ℤ)
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [orderLink, hkn]

/-- The common one-particle convolution entry, with explicit convergence on
both sides rather than equality of divergent totalized real sums. -/
theorem oneParticle_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hS : SiegmundDuality R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    HasSum (fun k : ℕ => orderLink R x (liveSite R hL k) *
      transition R false t (liveSite R hL k) y)
      (∑' k : ℕ, transition R true t x (liveSite R hL k) *
        orderLink R (liveSite R hL k) y) := by
  have hsL := left_entry_summable R hR hL t ht x y
  have hsR := right_entry_summable R hL t x y
  have hnL (k : ℕ) : 0 ≤ transition R true t x (liveSite R hL k) *
      orderLink R (liveSite R hL k) y :=
    mul_nonneg (MinimalRealSemigroup.transition_nonneg R true t _ _)
      (orderLink_nonneg R hR _ _)
  have hnR (k : ℕ) : 0 ≤ orderLink R x (liveSite R hL k) *
      transition R false t (liveSite R hL k) y :=
    mul_nonneg (orderLink_nonneg R hR _ _)
      (MinimalRealSemigroup.transition_nonneg R false t _ _)
  apply hsR.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnR) (tsum_nonneg hnL)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hnR hsR, ENNReal.ofReal_tsum_of_nonneg hnL hsL]
  simp_rw [ENNReal.ofReal_mul (orderLink_nonneg R hR _ _),
    ENNReal.ofReal_mul (MinimalRealSemigroup.transition_nonneg R true t _ _), ofReal_orderLink]
  have hfinite := BoundedRateLocalization.transition_finite hR hL
  simp_rw [transition, ENNReal.ofReal_toReal (hfinite false t ht _ _),
    ENNReal.ofReal_toReal (hfinite true t ht _ _)]
  have h := oneParticle_link R hR hS t ht x y
  rw [← (liveEquiv R hL).tsum_eq,
    ← (liveEquiv R hL).tsum_eq] at h
  exact h.symm

abbrev NatOrdered (n : ℕ) := DetStructures.KM.CountableCauchyBinet.Ordered n

def sourceOrdered (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ} (z : NatOrdered n) :
    Chamber R.lattice n :=
  ⟨fun i => liveSite R hL (z.val i), by
    intro i j hij
    change (z.val i : ℤ) < (z.val j : ℤ)
    exact_mod_cast z.property hij⟩

theorem sourceOrdered_bijective (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    Function.Bijective (@sourceOrdered R hL n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun z : Chamber R.lattice n => (z.val i).val) h
    change (x.val i : ℤ) = (y.val i : ℤ) at hi
    exact_mod_cast hi
  · intro x
    have hnon (i : Fin n) : 0 ≤ (x.val i).val := by
      simpa [InLattice, hL] using (x.val i).property
    let z : NatOrdered n := ⟨fun i => (x.val i).val.toNat, by
      intro i j hij
      have hx : (x.val i).val < (x.val j).val := x.property hij
      have hi := hnon i
      have hj := hnon j
      dsimp
      omega⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact Int.toNat_of_nonneg (hnon i)

def sourceOrderedEquiv (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    NatOrdered n ≃ Chamber R.lattice n :=
  Equiv.ofBijective (sourceOrdered R hL) (sourceOrdered_bijective R hL n)

theorem kmDet_nonneg (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    0 ≤ kmDet R dual t x y :=
  (UnboundedKarlinMcGregor.killedKMIdentity hR hL dual n t ht x y).1

/-- Both same-size chamber convolutions converge to the same finite
one-particle convolution determinant. Nonnegative countable Cauchy--Binet
supplies all chamber summability; no limit or determinant adapter is assumed. -/
theorem same_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hS : SiegmundDuality R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : NatOrdered n => kmDet R true t x (sourceOrdered R hL z) *
        linkSame R (sourceOrdered R hL z) y) c ∧
      HasSum (fun z : NatOrdered n => linkSame R x (sourceOrdered R hL z) *
        kmDet R false t (sourceOrdered R hL z) y) c := by
  let A : Matrix (Fin n) ℕ ℝ :=
    fun i k => transition R true t (x.val i) (liveSite R hL k)
  let B : Matrix ℕ (Fin n) ℝ :=
    fun k j => orderLink R (liveSite R hL k) (y.val j)
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑' k, A i k * B k j
  let D : Matrix (Fin n) ℕ ℝ :=
    fun i k => orderLink R (x.val i) (liveSite R hL k)
  let F : Matrix ℕ (Fin n) ℝ :=
    fun k j => transition R false t (liveSite R hL k) (y.val j)
  have hentryL (i j : Fin n) : HasSum (fun k => A i k * B k j) (C i j) :=
    (left_entry_summable R hR hL t ht (x.val i) (y.val j)).hasSum
  have hentryR (i j : Fin n) : HasSum (fun k => D i k * F k j) (C i j) :=
    oneParticle_hasSum R hR hL hS t ht (x.val i) (y.val j)
  have hnL (z : NatOrdered n) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet R true t x (sourceOrdered R hL z) *
      (Matrix.of fun i j => orderLink R ((sourceOrdered R hL z).val i) (y.val j)).det
    rw [det_orderLink]
    exact mul_nonneg (kmDet_nonneg R hR hL true n t ht _ _) (linkSame_nonneg R hR _ _)
  have hnR (z : NatOrdered n) :
      0 ≤ (Matrix.of fun i j => D i (z.val j)).det *
        (Matrix.of fun i j => F (z.val i) j).det := by
    change 0 ≤ (Matrix.of fun i j => orderLink R (x.val i)
      ((sourceOrdered R hL z).val j)).det * kmDet R false t (sourceOrdered R hL z) y
    rw [det_orderLink]
    exact mul_nonneg (linkSame_nonneg R hR _ _)
      (kmDet_nonneg R hR hL false n t ht _ _)
  have hsL := DetStructures.KM.CountableCauchyBinet.determinant_comp A B C hentryL hnL
  have hsR := DetStructures.KM.CountableCauchyBinet.determinant_comp D F C hentryR hnR
  refine ⟨C.det, ?_, ?_⟩
  · convert hsL using 1
    funext z
    change _ = kmDet R true t x (sourceOrdered R hL z) *
      (Matrix.of fun i j => orderLink R ((sourceOrdered R hL z).val i) (y.val j)).det
    rw [det_orderLink]
  · convert hsR using 1
    funext z
    change _ = (Matrix.of fun i j => orderLink R (x.val i)
      ((sourceOrdered R hL z).val j)).det * kmDet R false t (sourceOrdered R hL z) y
    rw [det_orderLink]

/-- The full same-size half of source Theorem 1.1 for the explicitly named
positive half-line case, conditional on actual one-particle Siegmund duality. -/
theorem intertwiningSame (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hS : SiegmundDuality R) : IntertwiningSame R := by
  intro n t ht x y
  obtain ⟨c, hsL, hsR⟩ := same_hasSum R hR hL hS n t ht x y
  unfold compose
  rw [← (sourceOrderedEquiv R hL n).tsum_eq, ← (sourceOrderedEquiv R hL n).tsum_eq]
  have hnL (z : NatOrdered n) :
      0 ≤ kmDet R true t x (sourceOrdered R hL z) * linkSame R (sourceOrdered R hL z) y :=
    mul_nonneg (kmDet_nonneg R hR hL true n t ht _ _) (linkSame_nonneg R hR _ _)
  have hnR (z : NatOrdered n) :
      0 ≤ linkSame R x (sourceOrdered R hL z) * kmDet R false t (sourceOrdered R hL z) y :=
    mul_nonneg (linkSame_nonneg R hR _ _) (kmDet_nonneg R hR hL false n t ht _ _)
  have heL := ENNReal.ofReal_tsum_of_nonneg hnL hsL.summable
  have heR := ENNReal.ofReal_tsum_of_nonneg hnR hsR.summable
  rw [hsL.tsum_eq] at heL
  rw [hsR.tsum_eq] at heR
  simp_rw [ENNReal.ofReal_mul (kmDet_nonneg R hR hL true n t ht _ _)] at heL
  simp_rw [ENNReal.ofReal_mul (linkSame_nonneg R hR _ _)] at heR
  exact heL.symm.trans heR

#print axioms same_hasSum
#print axioms intertwiningSame
end KM.NaturalLinkIntertwining
