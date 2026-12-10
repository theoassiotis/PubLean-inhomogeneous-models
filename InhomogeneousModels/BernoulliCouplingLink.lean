module

public import InhomogeneousModels.BernoulliCouplingBlock
public import InhomogeneousModels.RowGibbs
public import DetStructures.TwoLevel.Marginals

   
                                                                          
                                                                      
                                                                     
                                                                        
                                                                  
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

private def linkUpperBlock (K : ℕ → ℕ → ℝ) {n : ℕ} (y y' : Row (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => K (y i) (y' j)

private def linkRightBlock (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (y : Row (n + 1)) (x' : Row n) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j => bEntry a K (y i) (x' j) (if i.val ≤ j.val then 1 else 0)

private def linkLowerRow (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (y' : Row (n + 1)) (x' : Row n) (k : ℕ) : Index n → ℝ :=
  Sum.elim (fun j => cEntry a K k (y' j)) (fun j => K k (x' j))

private def linkIntegratedRight (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (y : Row (n + 1)) (x' : Row n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (a.atSite (x' j))⁻¹ *
    (cumulative K (y i.castSucc) (x' j) - cumulative K (y i.succ) (x' j))

/-- The scalar D-row sum in the proof of (66). -/
theorem PrefixDual.interval_sum {a : Rates} {K : ℕ → ℕ → ℝ} (hK : PrefixDual a K)
    (u v z : ℕ) (huv : u ≤ v) :
    (∑ k ∈ Finset.Ico u v, (a.atSite k)⁻¹ * K k z) =
      (a.atSite z)⁻¹ * (cumulative K u z - cumulative K v z) := by
  have hstep (k : ℕ) : (a.atSite k)⁻¹ * K k z =
      -(a.atSite z)⁻¹ * (cumulative K (k + 1) z - cumulative K k z) := by
    have hk : a.atSite k ≠ 0 := (a.atSite_pos k).ne'
    have hz : a.atSite z ≠ 0 := (a.atSite_pos z).ne'
    have h := hK k z
    field_simp
    linear_combination -h
  simp_rw [hstep]
  rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun k => cumulative K k z) huv]
  ring

private theorem linkIntegratedRight_eq (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (y : Row (n + 1)) (x' : Row n) :
    linkIntegratedRight a K y x' =
      DetStructures.TL.adjacentDifference n * linkRightBlock a K y x' +
        Matrix.diagonal (fun j => (a.atSite (x' j))⁻¹) := by
  ext i j
  rw [Matrix.add_apply, DetStructures.TL.adjacentDifference_mul]
  simp only [linkIntegratedRight, linkRightBlock, bEntry, Matrix.diagonal_apply]
  have hi := DetStructures.TL.indicator_adjacent n i j
  have hi' := congrArg (fun r : ℝ => (a.atSite (x' j))⁻¹ * r) hi
  by_cases hij : i = j
  · subst j
    simp at hi ⊢
    ring
  · simp only [hij, ite_false] at hi ⊢
    simp only [hij, ite_false, mul_zero] at hi'
    nlinarith [hi']

private theorem linkIntegratedLowerRow {a : Rates} {K : ℕ → ℕ → ℝ}
    (hK : PrefixDual a K) {n : ℕ} (y : W (n + 1))
    (y' : Row (n + 1)) (x' : Row n) (i : Fin n) :
    (∑ k ∈ Finset.Ico (y.val i.castSucc) (y.val i.succ),
      (a.atSite k)⁻¹ • linkLowerRow a K y' x' k) =
      Sum.elim ((DetStructures.TL.adjacentDifference n * linkUpperBlock K y.val y') i)
        (linkIntegratedRight a K y.val x' i) := by
  funext j
  have hab := y.property.monotone (Fin.castSucc_le_succ i)
  cases j with
  | inl j =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linkLowerRow, Sum.elim_inl,
      cEntry]
    rw [DetStructures.TL.adjacentDifference_mul]
    have hstep (k : ℕ) :
        (a.atSite k)⁻¹ * (-a.atSite k * (K (k + 1) (y' j) - K k (y' j))) =
          -(K (k + 1) (y' j) - K k (y' j)) := by
      have hk : a.atSite k ≠ 0 := (a.atSite_pos k).ne'
      field_simp
    simp_rw [hstep]
    rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub (fun k => K k (y' j)) hab]
    dsimp only [linkUpperBlock]
    ring
  | inr j =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linkLowerRow,
      Sum.elim_inr, linkIntegratedRight]
    exact hK.interval_sum _ _ _ hab

private def linkLowerDet (a : Rates) (K : ℕ → ℕ → ℝ) {n : ℕ}
    (y y' : Row (n + 1)) (x' : Row n) :
    MultilinearMap ℝ (fun _ : Fin n => Index n → ℝ) ℝ :=
  (Matrix.detRowAlternating.toMultilinearMap.currySum)
    (fun i => Sum.elim (linkUpperBlock K y y' i) (linkRightBlock a K y x' i))

/-- Row multilinearity, telescoping, and a block shear prove the finite algebra
underlying (66). No positivity or time-step restrictions enter this identity. -/
theorem blockKernel_link_finite_sum {a : Rates} {K : ℕ → ℕ → ℝ}
    (hK : PrefixDual a K) {n : ℕ} (y : W (n + 1))
    (y' : Row (n + 1)) (x' : Row n) :
    (∑ x ∈ DetStructures.interlacingRows y.val,
      (∏ i, (a.atSite (x i))⁻¹) * blockKernel a K x x' y.val y') =
      (Matrix.of (fun i j => K (y.val i) (y' j))).det *
        (∏ j, (a.atSite (x' j))⁻¹) := by
  let L := linkLowerDet a K y.val y' x'
  have hexpand : L (fun i => ∑ k ∈ Finset.Ico (y.val i.castSucc) (y.val i.succ),
      (a.atSite k)⁻¹ • linkLowerRow a K y' x' k) =
      ∑ x ∈ DetStructures.interlacingRows y.val,
        (∏ i, (a.atSite (x i))⁻¹) * blockKernel a K x x' y.val y' := by
    rw [L.map_sum_finset]
    apply Finset.sum_congr rfl
    intro x _
    rw [L.map_smul_univ]
    rfl
  rw [← hexpand]
  have hrows : (fun i => ∑ k ∈ Finset.Ico (y.val i.castSucc) (y.val i.succ),
      (a.atSite k)⁻¹ • linkLowerRow a K y' x' k) =
      (fun i => Sum.elim
        ((DetStructures.TL.adjacentDifference n * linkUpperBlock K y.val y') i)
        (linkIntegratedRight a K y.val x' i)) := by
    funext i
    exact linkIntegratedLowerRow hK y y' x' i
  rw [hrows]
  change (Matrix.fromBlocks (linkUpperBlock K y.val y') (linkRightBlock a K y.val x')
    (DetStructures.TL.adjacentDifference n * linkUpperBlock K y.val y')
    (linkIntegratedRight a K y.val x')).det = _
  rw [linkIntegratedRight_eq, DetStructures.TL.det_fromBlocks_shear, Matrix.det_diagonal]
  rfl

/-- Proposition 5.7, (66), with explicit convergence over the initial lower row. -/
theorem blockKernel_link_hasSum {a : Rates} {K : ℕ → ℕ → ℝ} (hK : PrefixDual a K)
    {n : ℕ} (y y' : W (n + 1)) (x' : W n) (hxy' : Interlaces x'.val y'.val) :
    HasSum (fun x : W n => weightedLink a y x * blockKernel a K x.val x'.val y.val y'.val)
      ((Matrix.of (fun i j => K (y.val i) (y'.val j))).det * weightedLink a y' x') := by
  have h := DetStructures.TL.link_weighted_hasSum a.toDetEnvironment y
    (fun x => blockKernel a K x x'.val y.val y'.val)
  change HasSum (fun x : W n => weightedLink a y x *
    blockKernel a K x.val x'.val y.val y'.val)
    (∑ x ∈ DetStructures.interlacingRows y.val,
      (∏ i, (a.atSite (x i))⁻¹) * blockKernel a K x x'.val y.val y'.val) at h
  rw [blockKernel_link_finite_sum hK] at h
  simpa only [weightedLink, hxy', ite_true] using h

/-- Equation (66) for every finite Bernoulli schedule. -/
theorem Q_link_hasSum (a : Rates) (steps : List ℝ)
    {n : ℕ} (y y' : W (n + 1)) (x' : W n) (hxy' : Interlaces x'.val y'.val) :
    HasSum (fun x : W n => weightedLink a y x * Q a steps x.val x'.val y.val y'.val)
      ((Matrix.of (fun i j => scalarKernel a steps (y.val i) (y'.val j))).det *
        weightedLink a y' x') :=
  blockKernel_link_hasSum (scalarKernel_prefixDual a steps) y y' x' hxy'

/-- The same finite identity on the project's chamber-valued enumeration. -/
theorem blockKernel_link_chamber_sum {a : Rates} {K : ℕ → ℕ → ℝ}
    (hK : PrefixDual a K) {n : ℕ} (y y' : W (n + 1))
    (x' : W n) (hxy' : Interlaces x'.val y'.val) :
    (∑ x ∈ interlacingRows y,
      weightedLink a y x * blockKernel a K x.val x'.val y.val y'.val) =
      (Matrix.of (fun i j => K (y.val i) (y'.val j))).det * weightedLink a y' x' := by
  rw [← (blockKernel_link_hasSum hK y y' x' hxy').tsum_eq]
  symm
  apply tsum_eq_sum
  intro x hx
  simp [weightedLink, (mem_interlacingRows y x).not.mp hx]

/-- The upper intertwining (69) of Proposition 5.9 follows by cancelling
strictly positive h factors in (66). -/
theorem blockKernel_rowLink_hasSum {a : Rates} {K : ℕ → ℕ → ℝ}
    (hK : PrefixDual a K) {n : ℕ} (y y' : W (n + 1))
    (x' : W n) (hxy' : Interlaces x'.val y'.val) :
    HasSum (fun x : W n => rowLink a y x *
      (rowH a n x' / rowH a n x * blockKernel a K x.val x'.val y.val y'.val))
      ((rowH a (n + 1) y' / rowH a (n + 1) y *
        (Matrix.of (fun i j => K (y.val i) (y'.val j))).det) * rowLink a y' x') := by
  have h := (blockKernel_link_hasSum hK y y' x' hxy').mul_left
    (rowH a n x' / rowH a (n + 1) y)
  convert h using 1
  · funext x
    unfold rowLink
    field_simp [rowH_ne_zero a x, rowH_ne_zero a y]
  · unfold rowLink
    field_simp [rowH_ne_zero a y, rowH_ne_zero a y']

/-- The upper Markov intertwining (69) for a finite Bernoulli schedule. -/
theorem Q_rowLink_hasSum (a : Rates) (steps : List ℝ)
    {n : ℕ} (y y' : W (n + 1)) (x' : W n) (hxy' : Interlaces x'.val y'.val) :
    HasSum (fun x : W n => rowLink a y x *
      (rowH a n x' / rowH a n x * Q a steps x.val x'.val y.val y'.val))
      ((rowH a (n + 1) y' / rowH a (n + 1) y *
        (Matrix.of (fun i j => scalarKernel a steps (y.val i) (y'.val j))).det) *
        rowLink a y' x') :=
  blockKernel_rowLink_hasSum (scalarKernel_prefixDual a steps) y y' x' hxy'

end BernoulliCoupling
end InhomogeneousModels
