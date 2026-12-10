module

public import KM.Graphical.NaturalSiegmundDuality
public import KM.DoobSemigroup

                                                                          
                                                                        
                                                                      
                                                                  
                                                                       
                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.RecursiveHarmonic

theorem natural_original_zero_harmonic (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice 1) :
    (∑' y, ENNReal.ofReal (kmDet R false t x y) *
      ENNReal.ofReal (original R hL 0 y)) =
      ENNReal.ofReal (original R hL 0 x) := by
  simp only [original_zero, ENNReal.ofReal_one, mul_one]
  rw [← (LinkIntertwining.oneEquiv R.lattice).tsum_eq]
  simp_rw [LinkIntertwining.ofReal_kmDet_one R
    (BoundedRateLocalization.transition_finite hR hL) false t ht]
  exact MinimalConservativity.transitionMass_row_eq_one hR hL hN t ht (x.val 0)

/-- Both actual recursive functions are harmonic for the full natural half-line
KM determinants. Actual one-particle conservativity and both intertwinings
supply all analytic input. -/
theorem natural_harmonic (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x : Chamber R.lattice (n + 1),
      (∑' y, ENNReal.ofReal (kmDet R false t x y) *
        ENNReal.ofReal (original R hL n y)) =
        ENNReal.ofReal (original R hL n x)) ∧
    (∀ x : Chamber R.lattice (n + 1),
      (∑' y, ENNReal.ofReal (kmDet R true t x y) *
        ENNReal.ofReal (dual R hL n y)) =
        ENNReal.ofReal (dual R hL n x)) := by
  have hI := Graphical.NaturalSiegmundDuality.intertwinings R hR hL hN
  have hsame (n : ℕ)
      (ho : ∀ x : Chamber R.lattice (n + 1),
        (∑' y, ENNReal.ofReal (kmDet R false t x y) *
          ENNReal.ofReal (original R hL n y)) =
          ENNReal.ofReal (original R hL n x)) :
      ∀ x : Chamber R.lattice (n + 1),
        (∑' y, ENNReal.ofReal (kmDet R true t x y) *
          ENNReal.ofReal (dual R hL n y)) =
          ENNReal.ofReal (dual R hL n x) := by
    intro x
    simp_rw [ofReal_dual R hR hL n]
    exact intertwining_harmonic _ _ _ _ (hI.2 (n + 1) t ht) ho x
  induction n with
  | zero =>
    have ho := natural_original_zero_harmonic R hR hL hN t ht
    exact ⟨ho, hsame 0 ho⟩
  | succ n ih =>
    have ho : ∀ x : Chamber R.lattice (n + 2),
        (∑' y, ENNReal.ofReal (kmDet R false t x y) *
          ENNReal.ofReal (original R hL (n + 1) y)) =
          ENNReal.ofReal (original R hL (n + 1) x) := by
      intro x
      simp_rw [ofReal_original_succ R hR hL n]
      exact intertwining_harmonic _ _ _ _ (hI.1 (n + 1) t ht) ih.2 x
    exact ⟨ho, hsame (n + 1) ho⟩

/-- Original recursive harmonicity, separated for downstream Doob kernels. -/
theorem natural_original_harmonic (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1)) :
    (∑' y, ENNReal.ofReal (kmDet R false t x y) *
      ENNReal.ofReal (original R hL n y)) =
      ENNReal.ofReal (original R hL n x) :=
  (natural_harmonic R hR hL hN n t ht).1 x

/-- Dual recursive harmonicity, separated for downstream Doob kernels. -/
theorem natural_dual_harmonic (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1)) :
    (∑' y, ENNReal.ofReal (kmDet R true t x y) *
      ENNReal.ofReal (dual R hL n y)) =
      ENNReal.ofReal (dual R hL n x) :=
  (natural_harmonic R hR hL hN n t ht).2 x

/-- Finite real harmonic sum for the original killed KM determinant. -/
theorem natural_original_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1)) :
    HasSum (fun y => kmDet R false t x y * original R hL n y)
      (original R hL n x) := by
  apply hasSum_of_ofReal_tsum _ _
    (fun y => mul_nonneg (NaturalLinkIntertwining.kmDet_nonneg R hR hL false (n + 1) t ht x y)
      ((positive hR hL n).1 y).le)
    ((positive hR hL n).1 x).le
  simp_rw [ENNReal.ofReal_mul (NaturalLinkIntertwining.kmDet_nonneg R hR hL false (n + 1) t ht x _)]
  exact natural_original_harmonic R hR hL hN n t ht x

/-- Finite real harmonic sum for the dual killed KM determinant. -/
theorem natural_dual_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1)) :
    HasSum (fun y => kmDet R true t x y * dual R hL n y)
      (dual R hL n x) := by
  apply hasSum_of_ofReal_tsum _ _
    (fun y => mul_nonneg (NaturalLinkIntertwining.kmDet_nonneg R hR hL true (n + 1) t ht x y)
      ((positive hR hL n).2 y).le)
    ((positive hR hL n).2 x).le
  simp_rw [ENNReal.ofReal_mul (NaturalLinkIntertwining.kmDet_nonneg R hR hL true (n + 1) t ht x _)]
  exact natural_dual_harmonic R hR hL hN n t ht x

/-- The original identity also holds for the independently defined killed
mass, using the checked unbounded Karlin--McGregor identification. -/
theorem natural_killed_original_harmonic (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1)) :
    (∑' y, killedMass R false t x y *
      ENNReal.ofReal (original R hL n y)) =
      ENNReal.ofReal (original R hL n x) := by
  convert natural_original_harmonic R hR hL hN n t ht x using 1
  apply tsum_congr
  intro y
  rw [(UnboundedKarlinMcGregor.killedKMIdentity hR hL false (n + 1) t ht x y).2]

/-- Dual counterpart, including absorption at the half-line cemetery. -/
theorem natural_killed_dual_harmonic (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1)) :
    (∑' y, killedMass R true t x y *
      ENNReal.ofReal (dual R hL n y)) =
      ENNReal.ofReal (dual R hL n x) := by
  convert natural_dual_harmonic R hR hL hN n t ht x using 1
  apply tsum_congr
  intro y
  rw [(UnboundedKarlinMcGregor.killedKMIdentity hR hL true (n + 1) t ht x y).2]

#print axioms natural_harmonic
#print axioms natural_original_hasSum
#print axioms natural_dual_hasSum
end KM.RecursiveHarmonic

namespace KM.KilledSemigroup

/-- Reindex genuine one-particle real Chapman--Kolmogorov onto the actual
natural coordinates, for either minimal parity, without natural boundaries. -/
theorem halfLine_transition_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Site R.lattice) :
    HasSum (fun k : ℕ =>
      transition R dual s x (NaturalLinkIntertwining.liveSite R hL k) *
      transition R dual t (NaturalLinkIntertwining.liveSite R hL k) y)
      (transition R dual (s+t) x y) :=
  (NaturalLinkIntertwining.liveEquiv R hL).hasSum_iff.mpr
    (MinimalRealSemigroup.transition_comp_hasSum hR hL dual s t hs ht x y)

theorem halfLine_kmDet_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber R.lattice n) :
    HasSum (fun z : Chamber R.lattice n =>
      kmDet R dual s x z * kmDet R dual t z y)
      (kmDet R dual (s + t) x y) := by
  let A : Matrix (Fin n) ℕ ℝ :=
    fun i k => transition R dual s (x.val i) (NaturalLinkIntertwining.liveSite R hL k)
  let B : Matrix ℕ (Fin n) ℝ :=
    fun k j => transition R dual t (NaturalLinkIntertwining.liveSite R hL k) (y.val j)
  let C : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => transition R dual (s + t) (x.val i) (y.val j)
  have hentry (i j : Fin n) : HasSum (fun k => A i k * B k j) (C i j) :=
    halfLine_transition_hasSum R hR hL dual s t hs ht (x.val i) (y.val j)
  have hn (z : NaturalLinkIntertwining.NatOrdered n) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet R dual s x (NaturalLinkIntertwining.sourceOrdered R hL z) *
      kmDet R dual t (NaturalLinkIntertwining.sourceOrdered R hL z) y
    exact mul_nonneg (NaturalLinkIntertwining.kmDet_nonneg R hR hL dual n s hs _ _)
      (NaturalLinkIntertwining.kmDet_nonneg R hR hL dual n t ht _ _)
  have h := DetStructures.KM.CountableCauchyBinet.determinant_comp A B C hentry hn
  apply (NaturalLinkIntertwining.sourceOrderedEquiv R hL n).hasSum_iff.mp
  exact h

theorem halfLine_kmDet_add (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber R.lattice n) :
    kmDet R dual (s + t) x y =
      ∑' z, kmDet R dual s x z * kmDet R dual t z y :=
  (halfLine_kmDet_hasSum R hR hL dual n s t hs ht x y).tsum_eq.symm

theorem halfLine_kmDet_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (x y : Chamber R.lattice n) :
    kmDet R dual 0 x y = DetStructures.delta x y := by
  unfold kmDet
  simp_rw [MinimalRealSemigroup.transition_zero hR hL]
  rw [FiniteKarlinMcGregor.det_delta_ordered _ _ x.property y.property]
  simp [FiniteKarlinMcGregor.delta, DetStructures.delta, Subtype.val_injective.eq_iff]

/-- Positive-kernel Chapman--Kolmogorov for the actual KM determinant. -/
theorem halfLine_kmDet_comp (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber R.lattice n) :
    (∑' z, ENNReal.ofReal (kmDet R dual s x z) *
      ENNReal.ofReal (kmDet R dual t z y)) =
      ENNReal.ofReal (kmDet R dual (s + t) x y) := by
  have h := halfLine_kmDet_hasSum R hR hL dual n s t hs ht x y
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun z => mul_nonneg (NaturalLinkIntertwining.kmDet_nonneg R hR hL dual n s hs x z)
      (NaturalLinkIntertwining.kmDet_nonneg R hR hL dual n t ht z y)) h.summable]
  apply tsum_congr
  intro z
  exact (ENNReal.ofReal_mul (NaturalLinkIntertwining.kmDet_nonneg R hR hL dual n s hs x z)).symm

/-- Chapman--Kolmogorov for the independent killed kernel, transported
through the checked killed Karlin--McGregor equality. -/
theorem halfLine_killedMass_comp (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber R.lattice n) :
    (∑' z, killedMass R dual s x z * killedMass R dual t z y) =
      killedMass R dual (s + t) x y := by
  rw [(UnboundedKarlinMcGregor.killedKMIdentity hR hL dual n (s + t) (add_nonneg hs ht) x y).2]
  convert halfLine_kmDet_comp R hR hL dual n s t hs ht x y using 1
  apply tsum_congr
  intro z
  rw [(UnboundedKarlinMcGregor.killedKMIdentity hR hL dual n s hs x z).2,
    (UnboundedKarlinMcGregor.killedKMIdentity hR hL dual n t ht z y).2]

theorem halfLine_killedMass_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (x y : Chamber R.lattice n) :
    killedMass R dual 0 x y = ENNReal.ofReal (DetStructures.delta x y) := by
  rw [(UnboundedKarlinMcGregor.killedKMIdentity hR hL dual n 0 le_rfl x y).2,
    halfLine_kmDet_zero R hR hL]

#print axioms halfLine_kmDet_hasSum
#print axioms halfLine_kmDet_zero
#print axioms halfLine_killedMass_comp
end KM.KilledSemigroup

namespace KM.DoobTransform

theorem natural_original_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x y : Chamber R.lattice (n + 1)) : 0 ≤ original R hL n t x y :=
  scale_nonneg _ _ _ (NaturalLinkIntertwining.kmDet_nonneg R hR hL false (n + 1) t ht)
    (RecursiveHarmonic.positive hR hL n).1
    (RecursiveHarmonic.positive hR hL n).1 x y

theorem natural_lower_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x y : Chamber R.lattice n) : 0 ≤ lower R hL n t x y :=
  scale_nonneg _ _ _ (NaturalLinkIntertwining.kmDet_nonneg R hR hL true n t ht)
    (NormalizedLinks.lower_pos hR hL n)
    (NormalizedLinks.lower_pos hR hL n) x y

theorem natural_original_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber R.lattice (n + 1)) : HasSum (original R hL n t x) 1 := by
  have h := (RecursiveHarmonic.natural_original_hasSum R hR hL hN n t ht x).div_const
    (RecursiveHarmonic.original R hL n x)
  rw [div_self ((RecursiveHarmonic.positive hR hL n).1 x).ne'] at h
  exact h

theorem natural_dual_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber R.lattice (n + 1)) : HasSum (dual R hL n t x) 1 := by
  have h := (RecursiveHarmonic.natural_dual_hasSum R hR hL hN n t ht x).div_const
    (RecursiveHarmonic.dual R hL n x)
  rw [div_self ((RecursiveHarmonic.positive hR hL n).2 x).ne'] at h
  exact h

theorem natural_lower_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber R.lattice n) : HasSum (lower R hL n t x) 1 := by
  cases n with
  | zero =>
    convert hasSum_ite_eq x (1 : ℝ) using 1
    funext y
    have hy : y = x := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    subst y
    simp [lower, scale, kmDet, NormalizedLinks.lower]
  | succ n => exact natural_dual_hasSum R hR hL hN n t ht x

theorem natural_original_countingProbability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice (n + 1)) :
    DetStructures.CountingProbability (original R hL n t x) :=
  ⟨natural_original_nonneg R hR hL n t ht x, (natural_original_hasSum R hR hL hN n t ht x).summable,
    (natural_original_hasSum R hR hL hN n t ht x).tsum_eq⟩

theorem natural_lower_countingProbability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber R.lattice n) :
    DetStructures.CountingProbability (lower R hL n t x) :=
  ⟨natural_lower_nonneg R hR hL n t ht x, (natural_lower_hasSum R hR hL hN n t ht x).summable,
    (natural_lower_hasSum R hR hL hN n t ht x).tsum_eq⟩

/-- Source (77), for recursive h, with the empty lower row included. -/
theorem natural_intertwiningUp (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : Chamber R.lattice (n + 1)) (z : Chamber R.lattice n) :
    compose (fun x y => ENNReal.ofReal (original R hL n t x y))
      (fun x y => ENNReal.ofReal (NormalizedLinks.up R hL x y)) x z =
    compose (fun x y => ENNReal.ofReal (NormalizedLinks.up R hL x y))
      (fun x y => ENNReal.ofReal (lower R hL n t x y)) x z :=
  scale_intertwining _ _ _ _ _
    (NaturalLinkIntertwining.kmDet_nonneg R hR hL false (n + 1) t ht)
    (NaturalLinkIntertwining.kmDet_nonneg R hR hL true n t ht)
    (UpIntertwining.linkUp_nonneg R hR)
    (RecursiveHarmonic.positive hR hL n).1
    (NormalizedLinks.lower_pos hR hL n)
    ((Graphical.NaturalSiegmundDuality.intertwinings R hR hL hN).1 n t ht) x z

/-- Source (78), for the actual recursively defined positive h. -/
theorem natural_intertwiningSame (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x z : Chamber R.lattice (n + 1)) :
    compose (fun x y => ENNReal.ofReal (dual R hL n t x y))
      (fun x y => ENNReal.ofReal (NormalizedLinks.same R hL x y)) x z =
    compose (fun x y => ENNReal.ofReal (NormalizedLinks.same R hL x y))
      (fun x y => ENNReal.ofReal (original R hL n t x y)) x z :=
  scale_intertwining _ _ _ _ _
    (NaturalLinkIntertwining.kmDet_nonneg R hR hL true (n + 1) t ht)
    (NaturalLinkIntertwining.kmDet_nonneg R hR hL false (n + 1) t ht)
    (LinkIntertwining.linkSame_nonneg R hR)
    (RecursiveHarmonic.positive hR hL n).2
    (RecursiveHarmonic.positive hR hL n).1
    ((Graphical.NaturalSiegmundDuality.intertwinings R hR hL hN).2 (n + 1) t ht) x z

theorem natural_original_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ)
    (x y : Chamber R.lattice (n + 1)) :
    original R hL n 0 x y = DetStructures.delta x y :=
  scale_zero _ _ (fun x => ((RecursiveHarmonic.positive hR hL n).1 x).ne')
    (KilledSemigroup.halfLine_kmDet_zero R hR hL false (n + 1)) x y

theorem natural_lower_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ)
    (x y : Chamber R.lattice n) :
    lower R hL n 0 x y = DetStructures.delta x y :=
  scale_zero _ _ (fun x => (NormalizedLinks.lower_pos hR hL n x).ne')
    (KilledSemigroup.halfLine_kmDet_zero R hR hL true n) x y

theorem natural_original_add_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Chamber R.lattice (n + 1)) :
    HasSum (fun z => original R hL n s x z * original R hL n t z y)
      (original R hL n (s + t) x y) :=
  scale_add_hasSum _ _
    (fun x => ((RecursiveHarmonic.positive hR hL n).1 x).ne') s t x y
    (KilledSemigroup.halfLine_kmDet_hasSum R hR hL false (n + 1) s t hs ht x y)

theorem natural_lower_add_hasSum (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Chamber R.lattice n) :
    HasSum (fun z => lower R hL n s x z * lower R hL n t z y)
      (lower R hL n (s + t) x y) :=
  scale_add_hasSum _ _
    (fun x => (NormalizedLinks.lower_pos hR hL n x).ne') s t x y
    (KilledSemigroup.halfLine_kmDet_hasSum R hR hL true n s t hs ht x y)

theorem natural_original_stochasticSemigroup (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) :
    DetStructures.StochasticSemigroup (original R hL n) := by
  refine ⟨natural_original_nonneg R hR hL n, ?_, natural_original_zero R hR hL n, ?_⟩
  · intro t ht x
    exact ⟨(natural_original_hasSum R hR hL hN n t ht x).summable, (natural_original_hasSum R hR hL hN n t ht x).tsum_eq⟩
  · intro s t hs ht x y
    exact ⟨(natural_original_add_hasSum R hR hL n s t hs ht x y).summable,
      (natural_original_add_hasSum R hR hL n s t hs ht x y).tsum_eq.symm⟩

theorem natural_lower_stochasticSemigroup (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) :
    DetStructures.StochasticSemigroup (lower R hL n) := by
  refine ⟨natural_lower_nonneg R hR hL n, ?_, natural_lower_zero R hR hL n, ?_⟩
  · intro t ht x
    exact ⟨(natural_lower_hasSum R hR hL hN n t ht x).summable, (natural_lower_hasSum R hR hL hN n t ht x).tsum_eq⟩
  · intro s t hs ht x y
    exact ⟨(natural_lower_add_hasSum R hR hL n s t hs ht x y).summable,
      (natural_lower_add_hasSum R hR hL n s t hs ht x y).tsum_eq.symm⟩

theorem natural_dual_stochasticSemigroup (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) :
    DetStructures.StochasticSemigroup (dual R hL n) :=
  natural_lower_stochasticSemigroup R hR hL hN (n + 1)

#print axioms natural_intertwiningUp
#print axioms natural_intertwiningSame
#print axioms natural_original_stochasticSemigroup
#print axioms natural_lower_stochasticSemigroup
#print axioms natural_dual_stochasticSemigroup
end KM.DoobTransform
