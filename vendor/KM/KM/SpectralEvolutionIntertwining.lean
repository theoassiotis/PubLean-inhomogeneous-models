module

public import KM.SpectralEvolutionIntertwiningScalar
public import KM.SignedCountableCauchyBinet
public import KM.NormalizedLinks

/-! Proposition 9.5 for the actual alternating evolution operators. Both
compositions have unordered real sums. The Up link uses its actual
virtual column, with the value of the multiplier at zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators

namespace KM.SpectralEvolution
open ConcreteSpectralTails (testFunction)
open CoherentSpectralMass (harmonic)
open HalfLineChambers
open LinkIntertwining (NatOrdered orderLink det_orderLink)
open UpIntertwining (upperLink upMatrix linkUp_eq_det)

private theorem orderedSite {R : Rates} (hL : R.lattice = .halfLine) {k : ℕ}
    (x : Chamber R.lattice k) (i : Fin k) :
    natSite R hL ((toNatOrdered R hL x).val i) = x.val i :=
  congrArg (fun z : Chamber R.lattice k => z.val i) (sourceOrdered_toNatOrdered R hL x)

private def chamberEntryDet {R : Rates} (hL : R.lattice = .halfLine) (dual : Bool)
    (w : Measure ℝ) (ψ : ℝ → ℝ) {k : ℕ} (x y : Chamber R.lattice k) : ℝ :=
  (entryMatrix R dual w ψ (toNatOrdered R hL x).val (toNatOrdered R hL y).val).det

private theorem same_det_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) {n : ℕ}
    (x y : Chamber R.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : Chamber R.lattice n => chamberEntryDet hL true w (testFunction t p) x z *
        linkSame R z y) c ∧
      HasSum (fun z : Chamber R.lattice n => linkSame R x z *
        chamberEntryDet hL false w (testFunction t p) z y) c := by
  let a := toNatOrdered R hL x
  let b := toNatOrdered R hL y
  let A : Matrix (Fin n) ℕ ℝ := fun i k => spectralEntry R true w (testFunction t p) (a.val i) k
  let B : Matrix ℕ (Fin n) ℝ := fun k j => orderLink R (natSite R hL k) (y.val j)
  let D : Matrix (Fin n) ℕ ℝ := fun i k => orderLink R (x.val i) (natSite R hL k)
  let F : Matrix ℕ (Fin n) ℝ := fun k j => spectralEntry R false w (testFunction t p) k (b.val j)
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    weight R (b.val j) * crossPairing R w t p (b.val j) (a.val i)
  have heL (i j : Fin n) : HasSum (fun k => A i k * B k j) (C i j) := by
    simpa only [A, B, C, a, b, orderedSite hL] using
      (sameLinkEntry_hasSum hL hA hw t ht p (a.val i) (b.val j)).1
  have heR (i j : Fin n) : HasSum (fun k => D i k * F k j) (C i j) := by
    simpa only [D, F, C, a, b, orderedSite hL] using
      (sameLinkEntry_hasSum hL hA hw t ht p (a.val i) (b.val j)).2
  refine ⟨C.det, ?_, ?_⟩
  · apply (sourceOrderedEquiv R hL n).hasSum_iff.mp
    apply (SignedCountableCauchyBinet.determinant_comp A B C heL).congr_fun
    intro z
    change chamberEntryDet hL true w (testFunction t p) x (sourceOrdered R hL z) *
        linkSame R (sourceOrdered R hL z) y =
      (entryMatrix R true w (testFunction t p) a.val z.val).det *
        (Matrix.of fun i j => orderLink R ((sourceOrdered R hL z).val i) (y.val j)).det
    rw [det_orderLink, chamberEntryDet, toNatOrdered_sourceOrdered]
  · apply (sourceOrderedEquiv R hL n).hasSum_iff.mp
    apply (SignedCountableCauchyBinet.determinant_comp D F C heR).congr_fun
    intro z
    change linkSame R x (sourceOrdered R hL z) *
        chamberEntryDet hL false w (testFunction t p) (sourceOrdered R hL z) y =
      (Matrix.of fun i j => orderLink R (x.val i) ((sourceOrdered R hL z).val j)).det *
        (entryMatrix R false w (testFunction t p) z.val b.val).det
    rw [det_orderLink, chamberEntryDet, toNatOrdered_sourceOrdered]

private theorem up_det_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 = 1) {n : ℕ}
    (x : Chamber R.lattice (n+1)) (y : Chamber R.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : Chamber R.lattice (n+1) => chamberEntryDet hL false w (testFunction t p) x z *
        linkUp R z y) c ∧
      HasSum (fun z : Chamber R.lattice n => linkUp R x z *
        chamberEntryDet hL true w (testFunction t p) z y) c := by
  let a := toNatOrdered R hL x
  let b := toNatOrdered R hL y
  let A : Matrix (Fin (n+1)) ℕ ℝ := fun i k => spectralEntry R false w (testFunction t p) (a.val i) k
  let B : Matrix ℕ (Fin (n+1)) ℝ := fun k j => Fin.lastCases 1
    (fun j => upperLink R (natSite R hL k) (y.val j)) j
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => Fin.lastCases 1
    (fun j => dualWeight R (b.val j) * crossPairing R w t p (a.val i) (b.val j)) j
  have heL (i j : Fin (n+1)) : HasSum (fun k => A i k * B k j) (C i j) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [A, B, C, Fin.lastCases_last, mul_one, hp] using
        original_virtualColumn_hasSum hL hA hw t ht p (a.val i)
    · simpa only [A, B, C, Fin.lastCases_castSucc, b, orderedSite hL] using
        (upLinkEntry_hasSum hL hA hw t ht p (a.val i) (b.val j)).1
  let D (j : Fin (n+1)) : Matrix (Fin n) ℕ ℝ := fun i k =>
    upperLink R (x.val (j.succAbove i)) (natSite R hL k)
  let F : Matrix ℕ (Fin n) ℝ := fun k j => spectralEntry R true w (testFunction t p) k (b.val j)
  let Cminor (j : Fin (n+1)) := C.submatrix j.succAbove Fin.castSucc
  let linkMinor (j : Fin (n+1)) (z : NatOrdered n) : ℝ :=
    (Matrix.of fun i k => D j i (z.val k)).det
  have heR (j : Fin (n+1)) (i k : Fin n) :
      HasSum (fun u => D j i u * F u k) (Cminor j i k) := by
    simpa only [D, F, Cminor, C, Matrix.submatrix_apply, Fin.lastCases_castSucc,
      a, orderedSite hL] using (upLinkEntry_hasSum hL hA hw t ht p
        (a.val (j.succAbove i)) (b.val k)).2
  have hminor (j : Fin (n+1)) : HasSum (fun z : NatOrdered n => linkMinor j z *
      chamberEntryDet hL true w (testFunction t p) (sourceOrdered R hL z) y) (Cminor j).det := by
    apply (SignedCountableCauchyBinet.determinant_comp (D j) F (Cminor j) (heR j)).congr_fun
    intro z
    change linkMinor j z *
        chamberEntryDet hL true w (testFunction t p) (sourceOrdered R hL z) y =
      linkMinor j z * (entryMatrix R true w (testFunction t p) z.val b.val).det
    rw [chamberEntryDet, toNatOrdered_sourceOrdered]
  have hexpand (z : NatOrdered n) : linkUp R x (sourceOrdered R hL z) =
      ∑ j : Fin (n+1), (-1 : ℝ)^(j.val+n) * linkMinor j z := by
    rw [linkUp_eq_det, Matrix.det_succ_column _ (Fin.last n)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [upMatrix, Fin.lastCases_last, Fin.val_last, mul_one, Fin.succAbove_last]
    congr 1
    congr 1
    funext i k
    simp only [Matrix.submatrix_apply, D, upMatrix, Fin.lastCases_castSucc, sourceOrdered_apply,
      Matrix.of_apply]
  refine ⟨C.det, ?_, ?_⟩
  · apply (sourceOrderedEquiv R hL (n+1)).hasSum_iff.mp
    apply (SignedCountableCauchyBinet.determinant_comp A B C heL).congr_fun
    intro z
    change chamberEntryDet hL false w (testFunction t p) x (sourceOrdered R hL z) *
        linkUp R (sourceOrdered R hL z) y =
      (entryMatrix R false w (testFunction t p) a.val z.val).det *
        (upMatrix R (sourceOrdered R hL z) y).det
    rw [linkUp_eq_det, chamberEntryDet, toNatOrdered_sourceOrdered]
  · apply (sourceOrderedEquiv R hL n).hasSum_iff.mp
    have hsum := hasSum_sum (s := Finset.univ) fun (j : Fin (n+1)) _ =>
      (hminor j).mul_left ((-1 : ℝ)^(j.val+n))
    convert hsum using 1
    · funext z
      change linkUp R x (sourceOrdered R hL z) * _ = _
      rw [hexpand, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_assoc _ _ _
    · rw [Matrix.det_succ_column _ (Fin.last n)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [C, Cminor, Fin.lastCases_last, Fin.val_last, mul_one, Fin.succAbove_last]

/-- Proposition 9.5 in the Same direction for every fixed initial dual
row and final original row of the same size. Both sums have the same value
for every exponential-polynomial multiplier. -/
theorem proposition95_same_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ)
    (x y : Chamber R.lattice (n+1)) :
    ∃ c : ℝ,
      HasSum (fun z : Chamber R.lattice (n+1) => evolution R hL true w (testFunction t p) n x z *
        NormalizedLinks.same R hL z y) c ∧
      HasSum (fun z : Chamber R.lattice (n+1) => NormalizedLinks.same R hL x z *
        evolution R hL false w (testFunction t p) n z y) c := by
  obtain ⟨c, hleft, hright⟩ := same_det_hasSum hL hA hw t ht p x y
  let f := RecursiveHarmonic.original R hL n y / RecursiveHarmonic.dual R hL n x
  refine ⟨f*c, (hleft.mul_left f).congr_fun ?_, (hright.mul_left f).congr_fun ?_⟩
  · intro z
    have hz := ((RecursiveHarmonic.positive hA.1 hL n).2 z).ne'
    simp only [f, evolution, NormalizedLinks.same, harmonic, ite_true, chamberEntryDet]
    field_simp [hz]
  · intro z
    have hz := ((RecursiveHarmonic.positive hA.1 hL n).1 z).ne'
    simp only [f, evolution, NormalizedLinks.same, harmonic, Bool.false_eq_true, ite_false, chamberEntryDet]
    field_simp [hz]

/-- Proposition 9.5 in the Up direction. An original row of size `n+2`
projects to the actual dual row of size `n+1`. The summation is unordered
in both chambers, including for signed evolution kernels. -/
theorem proposition95_up_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 = 1) (n : ℕ)
    (x : Chamber R.lattice (n+2)) (y : Chamber R.lattice (n+1)) :
    ∃ c : ℝ,
      HasSum (fun z : Chamber R.lattice (n+2) => evolution R hL false w (testFunction t p) (n+1) x z *
        NormalizedLinks.up R hL z y) c ∧
      HasSum (fun z : Chamber R.lattice (n+1) => NormalizedLinks.up R hL x z *
        evolution R hL true w (testFunction t p) n z y) c := by
  obtain ⟨c, hleft, hright⟩ := up_det_hasSum hL hA hw t ht p hp x y
  let f := RecursiveHarmonic.dual R hL n y / RecursiveHarmonic.original R hL (n+1) x
  refine ⟨f*c, (hleft.mul_left f).congr_fun ?_, (hright.mul_left f).congr_fun ?_⟩
  · intro z
    have hz := ((RecursiveHarmonic.positive hA.1 hL (n+1)).1 z).ne'
    simp only [f, evolution, NormalizedLinks.up, NormalizedLinks.lower, harmonic,
      Bool.false_eq_true, ite_false, chamberEntryDet]
    field_simp [hz]
  · intro z
    have hz := ((RecursiveHarmonic.positive hA.1 hL n).2 z).ne'
    simp only [f, evolution, NormalizedLinks.up, NormalizedLinks.lower, harmonic,
      ite_true, chamberEntryDet]
    field_simp [hz]

/-- The Up link from a one-particle original row to the empty row gives
one under the same normalization at zero. -/
theorem proposition95_up_empty_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 = 1)
    (x : Chamber R.lattice 1) (y : Chamber R.lattice 0) :
    HasSum (fun z : Chamber R.lattice 1 => evolution R hL false w (testFunction t p) 0 x z *
      NormalizedLinks.up R hL z y) 1 := by
  classical
  have hlink (a : Chamber R.lattice 1) (b : Chamber R.lattice 0) : linkUp R a b = 1 := by
    simp [linkUp, InterlacesUp]
  obtain ⟨c, hleft, hright⟩ := up_det_hasSum hL hA hw t ht p hp x y
  have hone : HasSum (fun _ : Chamber R.lattice 0 => (1 : ℝ)) 1 := by
    apply (hasSum_ite_eq y (1 : ℝ)).congr_fun
    intro z
    have hz : z = y := Subtype.ext (funext fun i => Fin.elim0 i)
    simp [hz]
  have hc : c = 1 := (show HasSum (fun _ : Chamber R.lattice 0 => (1 : ℝ)) c by
    simpa only [hlink, chamberEntryDet, Matrix.det_fin_zero, mul_one] using hright).unique hone
  rw [hc] at hleft
  simpa only [hlink, evolution, NormalizedLinks.up, NormalizedLinks.lower, harmonic,
    Bool.false_eq_true, ite_false, RecursiveHarmonic.original_zero, div_one, one_mul,
    mul_one, chamberEntryDet] using hleft

/-- The two kernel composition equalities of Proposition 9.5 for the
exponential-polynomial class. The `HasSum` theorems give the separate
convergence assertions for these products. -/
theorem proposition95 {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 = 1) :
    (∀ (n : ℕ) (x : Chamber R.lattice (n+2)) (y : Chamber R.lattice (n+1)),
      (∑' z, evolution R hL false w (testFunction t p) (n+1) x z * NormalizedLinks.up R hL z y) =
        ∑' z, NormalizedLinks.up R hL x z * evolution R hL true w (testFunction t p) n z y) ∧
    (∀ (n : ℕ) (x y : Chamber R.lattice (n+1)),
      (∑' z, evolution R hL true w (testFunction t p) n x z * NormalizedLinks.same R hL z y) =
        ∑' z, NormalizedLinks.same R hL x z * evolution R hL false w (testFunction t p) n z y) := by
  constructor
  · intro n x y
    obtain ⟨_, hleft, hright⟩ := proposition95_up_hasSum hL hA hw t ht p hp n x y
    exact hleft.tsum_eq.trans hright.tsum_eq.symm
  · intro n x y
    obtain ⟨_, hleft, hright⟩ := proposition95_same_hasSum hL hA hw t ht p n x y
    exact hleft.tsum_eq.trans hright.tsum_eq.symm

end KM.SpectralEvolution
