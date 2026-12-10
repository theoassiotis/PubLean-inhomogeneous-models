module

public import KM.PolynomialLemmas
public import KM.BoundedPaths
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

                                                              
                                                               
                                                                         
                                                                      

                                                                            
                                                                             
                                                                               
                                                                               
                                               
                                                                            
                                                                          
                                                                          
                                                                           
                                                          
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Matrix
open scoped BigOperators ENNReal RealInnerProductSpace
namespace KM.JacobiSpectral

/-- Upper bidiagonal incidence factor on sites 0,...,B. -/
def factor (R : Rates) (B : ℕ) : Matrix (Fin (B + 1)) (Fin (B + 1)) ℝ :=
  fun i j => if i = j then Real.sqrt (R.birth i.val)
    else if i.val + 1 = j.val then -Real.sqrt (R.death j.val) else 0

/-- Actual killed finite Jacobi matrix, in Gram form. -/
def jacobi (R : Rates) (B : ℕ) : Matrix (Fin (B + 1)) (Fin (B + 1)) ℝ :=
  (factor R B)ᴴ * factor R B

theorem jacobi_posSemidef (R : Rates) (B : ℕ) : (jacobi R B).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem jacobi_isHermitian (R : Rates) (B : ℕ) : (jacobi R B).IsHermitian :=
  (jacobi_posSemidef R B).isHermitian

private theorem death_nat_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) : 0 ≤ R.death n := by
  cases n with
  | zero => simp [hR.2.2 hL]
  | succ n => simpa using (hR.death_nat_succ_pos n).le

/-- Diagonal entries have the original total jump rate, including the final
birth as upper-boundary killing. -/
theorem jacobi_diagonal {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (i : Fin (B + 1)) :
    jacobi R B i i = R.birth i.val + R.death i.val := by
  simp only [jacobi, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  by_cases hi : i.val = 0
  · have hb0 : 0 ≤ R.birth 0 := by simpa using (hR.birth_nat_pos 0).le
    rw [Finset.sum_eq_single i]
    · simp [factor, ← sq, hi, hR.2.2 hL, Real.sq_sqrt hb0]
    · intro k hk hki
      have hnext : ¬ k.val + 1 = i.val := by omega
      simp [factor, hki, hnext]
    · simp
  · let p : Fin (B + 1) := ⟨i.val - 1, by omega⟩
    have hpi : p ≠ i := by intro h; have := congrArg Fin.val h; dsimp [p] at this; omega
    have hnext : p.val + 1 = i.val := by dsimp [p]; omega
    have hsum : (∑ k : Fin (B + 1), factor R B k i * factor R B k i) =
        ∑ k ∈ ({i, p} : Finset (Fin (B + 1))), factor R B k i * factor R B k i := by
      symm
      apply Finset.sum_subset (by simp)
      intro k hk hnot
      have hn : k ≠ i ∧ k ≠ p := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
      have hki := hn.1
      have hkp := hn.2
      have hkstep : ¬ k.val + 1 = i.val := by
        intro he
        apply hkp
        apply Fin.ext
        dsimp [p]
        omega
      simp [factor, hki, hkstep]
    rw [hsum]
    simp [factor, hpi, hpi.symm, hnext, ← sq,
      Real.sq_sqrt (hR.birth_nat_pos i.val).le,
      Real.sq_sqrt (death_nat_nonneg hR hL i.val)]

/-- Adjacent off-diagonal entries are negative square-root conductances. -/
theorem jacobi_superdiagonal {R : Rates} (hR : PositiveRates R)
    (B : ℕ) (i j : Fin (B + 1)) (hij : i.val + 1 = j.val) :
    jacobi R B i j = -Real.sqrt (R.birth i.val * R.death j.val) := by
  have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
  simp only [jacobi, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  rw [Finset.sum_eq_single i]
  · simp [factor, hne, hij, Real.sqrt_mul (hR.birth_nat_pos i.val).le]
  · intro k hk hki
    have hkj : k ≠ j ∨ ¬ k.val + 1 = i.val := by
      by_cases hkj : k = j
      · exact Or.inr (by subst k; omega)
      · exact Or.inl hkj
    simp only [factor, ite_eq_right hki]
    split_ifs with hstep hki' hstep'
    all_goals simp_all
  · simp

theorem jacobi_symmetric (R : Rates) (B : ℕ) (i j : Fin (B + 1)) :
    jacobi R B i j = jacobi R B j i := by
  simpa only [star_trivial] using (jacobi_isHermitian R B).apply j i

theorem jacobi_zero_of_nonadjacent (R : Rates) (B : ℕ) (i j : Fin (B + 1))
    (hne : i ≠ j) (hij : ¬ i.val + 1 = j.val) (hji : ¬ j.val + 1 = i.val) :
    jacobi R B i j = 0 := by
  have hneval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  simp only [jacobi, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [factor]
  split_ifs <;> simp_all

/-- Full tridiagonal entry formula identifying the Gram construction with
the killed source Jacobi matrix. -/
theorem jacobi_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (i j : Fin (B + 1)) :
    jacobi R B i j = if i = j then R.birth i.val + R.death i.val
      else if i.val + 1 = j.val then -Real.sqrt (R.birth i.val * R.death j.val)
      else if j.val + 1 = i.val then -Real.sqrt (R.birth j.val * R.death i.val) else 0 := by
  split_ifs with he hij hji
  · subst j; exact jacobi_diagonal hR hL B i
  · exact jacobi_superdiagonal hR B i j hij
  · rw [jacobi_symmetric]; exact jacobi_superdiagonal hR B j i hji
  · exact jacobi_zero_of_nonadjacent R B i j he hij hji

/-- Coordinate formula for an interior row, retaining both neighboring
coordinates and the actual source rates. -/
theorem jacobi_mulVec_interior {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B n : ℕ) (hn0 : 0 < n) (hnB : n < B)
    (v : Fin (B + 1) → ℝ) :
    (jacobi R B *ᵥ v) ⟨n, by omega⟩ =
      (R.birth n + R.death n) * v ⟨n, by omega⟩ -
        Real.sqrt (R.birth ((n - 1 : ℕ) : ℤ) * R.death n) * v ⟨n - 1, by omega⟩ -
        Real.sqrt (R.birth n * R.death (n + 1)) * v ⟨n + 1, by omega⟩ := by
  let i : Fin (B + 1) := ⟨n, by omega⟩
  let p : Fin (B + 1) := ⟨n - 1, by omega⟩
  let q : Fin (B + 1) := ⟨n + 1, by omega⟩
  have hip : i ≠ p := by intro h; have := congrArg Fin.val h; dsimp [i,p] at this; omega
  have hiq : i ≠ q := by intro h; have := congrArg Fin.val h; dsimp [i,q] at this; omega
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; dsimp [p,q] at this; omega
  change (∑ k, jacobi R B i k * v k) = _
  have hsum : (∑ k, jacobi R B i k * v k) =
      ∑ k ∈ ({i, p, q} : Finset (Fin (B + 1))), jacobi R B i k * v k := by
    symm
    apply Finset.sum_subset (by simp)
    intro k hk hnot
    have hne : i ≠ k := by intro he; subst k; simp at hnot
    have hnext : ¬ i.val + 1 = k.val := by
      intro he; have hek : k = q := by apply Fin.ext; dsimp [i,q] at *; omega
      subst k; simp at hnot
    have hprev : ¬ k.val + 1 = i.val := by
      intro he; have hek : k = p := by apply Fin.ext; dsimp [i,p] at *; omega
      subst k; simp at hnot
    rw [jacobi_zero_of_nonadjacent R B i k hne hnext hprev, zero_mul]
  rw [hsum]
  rw [Finset.sum_insert (show i ∉ ({p,q} : Finset _) by simp [hip,hiq]),
    Finset.sum_insert (show p ∉ ({q} : Finset _) by simp [hpq]), Finset.sum_singleton]
  rw [jacobi_diagonal hR hL,
    jacobi_symmetric R B i p, jacobi_superdiagonal hR B p i (by dsimp [i,p]; omega),
    jacobi_superdiagonal hR B i q (by rfl)]
  dsimp [i,p,q]
  ring

/-- Initial row of the reflecting finite Jacobi matrix. -/
theorem jacobi_mulVec_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (hB : 0 < B) (v : Fin (B + 1) → ℝ) :
    (jacobi R B *ᵥ v) 0 = R.birth 0 * v 0 -
      Real.sqrt (R.birth 0 * R.death 1) * v ⟨1, by omega⟩ := by
  let q : Fin (B + 1) := ⟨1, by omega⟩
  have h0q : (0 : Fin (B + 1)) ≠ q := by intro h; have := congrArg Fin.val h; dsimp [q] at this; simp at this
  change (∑ k, jacobi R B 0 k * v k) = _
  have hsum : (∑ k, jacobi R B 0 k * v k) =
      ∑ k ∈ ({0, q} : Finset (Fin (B + 1))), jacobi R B 0 k * v k := by
    symm
    apply Finset.sum_subset (by simp)
    intro k hk hnot
    have hne : (0 : Fin (B + 1)) ≠ k := by intro he; subst k; simp at hnot
    have hnext : ¬ (0 : Fin (B + 1)).val + 1 = k.val := by
      intro he; have hek : k = q := by apply Fin.ext; dsimp [q] at *; simpa using he.symm
      subst k; simp at hnot
    rw [jacobi_zero_of_nonadjacent R B 0 k hne hnext (by simp), zero_mul]
  rw [hsum]
  rw [Finset.sum_insert (show (0 : Fin (B + 1)) ∉ ({q} : Finset _) by simp [h0q]),
    Finset.sum_singleton]
  rw [jacobi_diagonal hR hL, jacobi_superdiagonal hR B 0 q (by rfl)]
  simp [q, hR.2.2 hL]
  ring

/-- Positive off-diagonal conductance magnitude. -/
def edge (R : Rates) (n : ℕ) : ℝ :=
  Real.sqrt (R.birth n * R.death ((n : ℤ) + 1))

theorem edge_pos {R : Rates} (hR : PositiveRates R) (n : ℕ) : 0 < edge R n :=
  Real.sqrt_pos.mpr (mul_pos (hR.birth_nat_pos n) (hR.death_nat_succ_pos n))

private theorem sqrt_balance {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    Real.sqrt (R.birth n) * Real.sqrt (weight R n) =
      Real.sqrt (R.death ((n : ℤ) + 1)) * Real.sqrt (weight R (n + 1)) := by
  rw [← Real.sqrt_mul (hR.birth_nat_pos n).le,
    ← Real.sqrt_mul (hR.death_nat_succ_pos n).le]
  congr 1
  have h := hR.weight_nat_detailed_balance n
  simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h

/-- The normalized upper recurrence coefficient is the original birth rate. -/
theorem edge_mul_sqrt_weight_succ {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    edge R n * Real.sqrt (weight R (n + 1)) = R.birth n * Real.sqrt (weight R n) := by
  rw [edge, Real.sqrt_mul (hR.birth_nat_pos n).le, mul_assoc, ← sqrt_balance hR n,
    ← mul_assoc, ← sq, Real.sq_sqrt (hR.birth_nat_pos n).le]

/-- The normalized lower recurrence coefficient is the original death rate. -/
theorem edge_mul_sqrt_weight {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    edge R n * Real.sqrt (weight R n) =
      R.death ((n : ℤ) + 1) * Real.sqrt (weight R (n + 1)) := by
  rw [edge, Real.sqrt_mul (hR.birth_nat_pos n).le]
  calc
    (Real.sqrt (R.birth n) * Real.sqrt (R.death ((n : ℤ) + 1))) *
        Real.sqrt (weight R n) = Real.sqrt (R.death ((n : ℤ) + 1)) *
          (Real.sqrt (R.birth n) * Real.sqrt (weight R n)) := by ring
    _ = Real.sqrt (R.death ((n : ℤ) + 1)) *
        (Real.sqrt (R.death ((n : ℤ) + 1)) * Real.sqrt (weight R (n + 1))) := by
      rw [sqrt_balance hR n]
    _ = _ := by rw [← mul_assoc, ← sq, Real.sq_sqrt (hR.death_nat_succ_pos n).le]

theorem normalizedQ_initial {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (t : ℝ) :
    edge R 0 * (Real.sqrt (weight R 1) * (Q R false 1).eval t) = R.birth 0 - t := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval t) (Q_false_initial hR hL)
  simp only [eval_mul, eval_C, eval_sub, eval_X] at h
  have hu := edge_mul_sqrt_weight_succ hR 0
  simp only [Nat.cast_zero, zero_add, weight_zero, Real.sqrt_one, mul_one] at hu
  rw [← mul_assoc, hu]
  exact h

theorem normalizedQ_recurrence {R : Rates} (hR : PositiveRates R) (n : ℕ) (t : ℝ) :
    edge R (n + 1) * (Real.sqrt (weight R (n + 2)) * (Q R false (n + 2)).eval t) =
      (R.birth (n + 1) + R.death (n + 1) - t) *
        (Real.sqrt (weight R (n + 1)) * (Q R false (n + 1)).eval t) -
      edge R n * (Real.sqrt (weight R n) * (Q R false n).eval t) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval t) (Q_false_recurrence hR n)
  simp only [eval_mul, eval_C, eval_sub, eval_X] at h
  have hu := edge_mul_sqrt_weight_succ hR (n + 1)
  have hl := edge_mul_sqrt_weight hR n
  simp only [Nat.cast_add, Nat.cast_one] at hu hl ⊢
  have hn : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
  rw [hn] at hu
  rw [← mul_assoc, hu, ← mul_assoc (edge R n), hl]
  linear_combination Real.sqrt (weight R ((n : ℤ) + 1)) * h

/-- Every actual eigenvector has the source polynomial coordinates, up to
its zero coordinate. This establishes the finite recurrence correspondence. -/
theorem eigenvector_coordinate {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (v : Fin (B + 1) → ℝ) (t : ℝ)
    (heig : jacobi R B *ᵥ v = t • v) (n : ℕ) (hn : n ≤ B) :
    v ⟨n, by omega⟩ = Real.sqrt (weight R n) * (Q R false n).eval t * v 0 := by
  revert hn
  induction n using Nat.twoStepInduction with
  | zero => intro hn; simp
  | one =>
    intro hn
    have he := congrFun heig 0
    rw [jacobi_mulVec_zero hR hL B (by omega)] at he
    simp only [Pi.smul_apply, smul_eq_mul] at he
    have hp := normalizedQ_initial hR hL t
    apply mul_left_cancel₀ (edge_pos hR 0).ne'
    simp only [edge, Nat.cast_zero, zero_add] at hp ⊢
    linear_combination -he - v 0 * hp
  | more n ih ih1 =>
    intro hn
    have he := congrFun heig (⟨n + 1, by omega⟩ : Fin (B + 1))
    rw [jacobi_mulVec_interior hR hL B (n + 1) (by omega) (by omega)] at he
    simp only [Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel] at he
    rw [ih (by omega), ih1 (by omega)] at he
    have hp := normalizedQ_recurrence hR n t
    apply mul_left_cancel₀ (edge_pos hR (n + 1)).ne'
    simp only [edge, Nat.cast_add, Nat.cast_one] at hp ⊢
    have hn : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    rw [hn] at hp ⊢
    simp only [Nat.cast_add, Nat.cast_one] at he
    rw [hn] at he
    linear_combination -he - v 0 * hp

/-- Constructed spectral point list of the actual finite matrix. -/
def eigenvalue (R : Rates) (B : ℕ) : Fin (B + 1) → ℝ :=
  (jacobi_isHermitian R B).eigenvalues

/-- Constructed orthonormal eigenbasis of the actual finite matrix. -/
def eigenbasis (R : Rates) (B : ℕ) :
    OrthonormalBasis (Fin (B + 1)) ℝ (EuclideanSpace ℝ (Fin (B + 1))) :=
  (jacobi_isHermitian R B).eigenvectorBasis

/-- Spectral mass at the reflecting endpoint: square of the eigenvector's
zero coordinate. Repeated spectral points are automatically combined by the
sum of Dirac measures. -/
def mass (R : Rates) (B : ℕ) (i : Fin (B + 1)) : ℝ :=
  (eigenbasis R B i 0) ^ 2

/-- Actual finite atomic measure, not an object specified by orthogonality. -/
def measure (R : Rates) (B : ℕ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (mass R B i) • Measure.dirac (eigenvalue R B i)

theorem mass_nonneg (R : Rates) (B : ℕ) (i : Fin (B + 1)) : 0 ≤ mass R B i :=
  sq_nonneg _

theorem sum_mass (R : Rates) (B : ℕ) : ∑ i, mass R B i = 1 := by
  have h := (eigenbasis R B).sum_sq_inner_right
    (EuclideanSpace.single (0 : Fin (B + 1)) (1 : ℝ))
  simpa only [mass, EuclideanSpace.inner_single_right, map_one, one_mul,
    starRingEnd_apply, star_trivial, PiLp.norm_single, norm_one, one_pow] using h

theorem measure_univ (R : Rates) (B : ℕ) : measure R B Set.univ = 1 := by
  simp only [measure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mass_nonneg R B i), sum_mass]
  simp

instance measure_probability (R : Rates) (B : ℕ) : IsProbabilityMeasure (measure R B) :=
  ⟨measure_univ R B⟩

theorem eigenvalue_nonneg (R : Rates) (B : ℕ) (i : Fin (B + 1)) :
    0 ≤ eigenvalue R B i :=
  (jacobi_posSemidef R B).eigenvalues_nonneg i

/-- Every real-valued function is integrable for this actual finite atomic
measure; no global continuity or growth condition is needed. -/
theorem integrable_measure (R : Rates) (B : ℕ) (f : ℝ → ℝ) :
    Integrable f (measure R B) := by
  apply integrable_finsetSum_measure.2
  intro i hi
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Integration is the actual finite spectral quadrature. -/
theorem integral_measure (R : Rates) (B : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂measure R B) = ∑ i, mass R B i * f (eigenvalue R B i) := by
  rw [measure, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (mass_nonneg R B _), smul_eq_mul]
  · intro i hi
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The measure is concentrated on the finite constructed eigenvalue list. -/
theorem support_subset_range_eigenvalue (R : Rates) (B : ℕ) :
    (measure R B).support ⊆ Set.range (eigenvalue R B) := by
  apply (measure R B).support_subset_of_isClosed (Set.finite_range _).isClosed
  change measure R B (Set.range (eigenvalue R B))ᶜ = 0
  simp only [measure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Measure.dirac_apply' _ (Set.Finite.measurableSet (Set.finite_range _)).compl]
  simp

theorem isCompact_support_measure (R : Rates) (B : ℕ) : IsCompact (measure R B).support :=
  (Set.finite_range (eigenvalue R B)).isCompact.of_isClosed_subset
    (measure R B).isClosed_support (support_subset_range_eigenvalue R B)

theorem support_measure_nonneg (R : Rates) (B : ℕ) :
    (measure R B).support ⊆ Set.Ici 0 := by
  intro x hx
  obtain ⟨i, rfl⟩ := support_subset_range_eigenvalue R B hx
  exact eigenvalue_nonneg R B i

/-- Row orthogonality of the actual eigenvector matrix, by Parseval. -/
theorem sum_eigenbasis_coordinates (R : Rates) (B : ℕ) (i j : Fin (B + 1)) :
    (∑ k, eigenbasis R B k i * eigenbasis R B k j) = if i = j then 1 else 0 := by
  have h := (eigenbasis R B).sum_inner_mul_inner
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, starRingEnd_apply, star_trivial, one_mul, PiLp.single_apply,
    ite_mul, one_mul, zero_mul, eq_comm] using h

/-- Checked source recurrence coordinates of the constructed eigenbasis. -/
theorem eigenbasis_coordinate {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B : ℕ) (k : Fin (B + 1)) (n : ℕ) (hn : n ≤ B) :
    eigenbasis R B k ⟨n, by omega⟩ =
      Real.sqrt (weight R n) * (Q R false n).eval (eigenvalue R B k) * eigenbasis R B k 0 :=
  eigenvector_coordinate hR hL B (eigenbasis R B k) (eigenvalue R B k)
    ((jacobi_isHermitian R B).mulVec_eigenvectorBasis k) n hn

/-- Finite Jacobi spectral quadrature has exactly the original orthogonality
for all recurrence indices supported by the finite matrix. -/
theorem integral_Q_product {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B i j : ℕ) (hi : i ≤ B) (hj : j ≤ B) :
    (∫ x, (Q R false i).eval x * (Q R false j).eval x ∂measure R B) =
      if i = j then (weight R j)⁻¹ else 0 := by
  have his := Real.sqrt_pos.mpr (hR.weight_nat_pos i)
  have hjs := Real.sqrt_pos.mpr (hR.weight_nat_pos j)
  have hscaled : Real.sqrt (weight R i) * Real.sqrt (weight R j) *
      (∫ x, (Q R false i).eval x * (Q R false j).eval x ∂measure R B) =
        if i = j then 1 else 0 := by
    calc
      _ = ∑ k, eigenbasis R B k ⟨i, by omega⟩ * eigenbasis R B k ⟨j, by omega⟩ := by
        rw [integral_measure, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [eigenbasis_coordinate hR hL B k i hi, eigenbasis_coordinate hR hL B k j hj]
        simp only [mass]
        ring
      _ = _ := by
        have hs := sum_eigenbasis_coordinates R B (⟨i, by omega⟩ : Fin (B + 1)) ⟨j, by omega⟩
        simpa only [Fin.mk.injEq] using hs
  by_cases hij : i = j
  · subst j
    simp only [ite_true, ← sq, Real.sq_sqrt (hR.weight_nat_pos i).le] at hscaled ⊢
    apply mul_left_cancel₀ (hR.weight_nat_pos i).ne'
    rw [mul_inv_cancel₀ (hR.weight_nat_pos i).ne']
    exact hscaled
  · simp only [hij, ite_false] at hscaled ⊢
    exact (mul_eq_zero.mp hscaled).resolve_left (mul_ne_zero his.ne' hjs.ne')

private theorem birth_le_clock (E : BoundedPaths.Environment) (n : ℕ) :
    E.rates.birth n ≤ E.clock := by
  linarith [E.original_bound n, BoundedPaths.original_death_nonneg E n]

private theorem death_le_clock (E : BoundedPaths.Environment) (n : ℕ) :
    E.rates.death n ≤ E.clock := by
  linarith [E.original_bound n, (E.positive.birth_nat_pos n).le]

private theorem sqrt_rate_product_le_clock (E : BoundedPaths.Environment) (i j : ℕ) :
    Real.sqrt (E.rates.birth i * E.rates.death j) ≤ E.clock := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨E.clock_pos.le, ?_⟩
  have h := mul_le_mul (birth_le_clock E i) (death_le_clock E j)
    (BoundedPaths.original_death_nonneg E j) E.clock_pos.le
  simpa only [sq] using h

private theorem sum_indicator_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → Prop) [DecidablePred p] {c : ℝ} (hc : 0 ≤ c)
    (hunique : ∀ a b, p a → p b → a = b) :
    (∑ j ∈ s, if p j then c else 0) ≤ c := by
  by_cases hex : ∃ a ∈ s, p a
  · obtain ⟨a, ha, hpa⟩ := hex
    have heq (j : ι) : p j ↔ j = a :=
      ⟨fun hpj => hunique j a hpj hpa, fun hj => hj ▸ hpa⟩
    simp_rw [heq]
    simp [ha]
  · have hzero : (∑ j ∈ s, if p j then c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [ite_eq_right_iff]
      intro hpj
      exact False.elim (hex ⟨j, hj, hpj⟩)
    rw [hzero]
    exact hc

/-- Each bounded Jacobi row has at most two off-diagonal entries, and their
absolute row sum is bounded independently of the truncation size. -/
theorem sum_offdiagonal_norm_le (E : BoundedPaths.Environment) (B : ℕ) (i : Fin (B + 1)) :
    (∑ j ∈ Finset.univ.erase i, ‖jacobi E.rates B i j‖) ≤ 2 * E.clock := by
  have hterm (j : Fin (B + 1)) (hj : j ∈ Finset.univ.erase i) :
      ‖jacobi E.rates B i j‖ ≤
        (if i.val + 1 = j.val then E.clock else 0) +
          (if j.val + 1 = i.val then E.clock else 0) := by
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases hu : i.val + 1 = j.val
    · have hl : ¬ j.val + 1 = i.val := by omega
      simpa only [jacobi_apply E.positive E.halfLine, ite_eq_right hne, ite_eq_left hu,
        ite_eq_right hl, add_zero, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)] using sqrt_rate_product_le_clock E i.val j.val
    · by_cases hl : j.val + 1 = i.val
      · simpa only [jacobi_apply E.positive E.halfLine, ite_eq_right hne, ite_eq_right hu,
          ite_eq_left hl, zero_add, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)] using sqrt_rate_product_le_clock E j.val i.val
      · simp only [jacobi_apply E.positive E.halfLine, ite_eq_right hne, ite_eq_right hu,
          ite_eq_right hl, norm_zero, add_zero, le_refl]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i,
        ((if i.val + 1 = j.val then E.clock else 0) +
          (if j.val + 1 = i.val then E.clock else 0)) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.univ.erase i, if i.val + 1 = j.val then E.clock else 0) +
        ∑ j ∈ Finset.univ.erase i, if j.val + 1 = i.val then E.clock else 0 :=
      Finset.sum_add_distrib
    _ ≤ E.clock + E.clock := add_le_add
      (sum_indicator_le _ _ E.clock_pos.le (by intro a b ha hb; apply Fin.ext; omega))
      (sum_indicator_le _ _ E.clock_pos.le (by intro a b ha hb; apply Fin.ext; omega))
    _ = _ := by ring

/-- Gershgorin's theorem gives a common spectral enclosure for every finite
truncation; the constant does not depend on B. -/
theorem eigenvalue_le_three_clock (E : BoundedPaths.Environment) (B : ℕ) (k : Fin (B + 1)) :
    eigenvalue E.rates B k ≤ 3 * E.clock := by
  have he : Module.End.HasEigenvalue (Matrix.toLin' (jacobi E.rates B))
      (eigenvalue E.rates B k) := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    rw [Matrix.spectrum_toLin']
    exact (jacobi_isHermitian E.rates B).eigenvalues_mem_spectrum_real k
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  have hrow := sum_offdiagonal_norm_le E B i
  have hdiag : jacobi E.rates B i i ≤ E.clock := by
    rw [jacobi_diagonal E.positive E.halfLine]
    exact E.original_bound i.val
  have hdiff := (le_abs_self (eigenvalue E.rates B k - jacobi E.rates B i i)).trans
    (hi.trans hrow)
  linarith

/-- Uniform bounded-rate support enclosure of the actual finite measures. -/
theorem support_measure_subset_Icc (E : BoundedPaths.Environment) (B : ℕ) :
    (measure E.rates B).support ⊆ Set.Icc 0 (3 * E.clock) := by
  intro x hx
  obtain ⟨i, rfl⟩ := support_subset_range_eigenvalue E.rates B hx
  exact ⟨eigenvalue_nonneg E.rates B i, eigenvalue_le_three_clock E B i⟩

/-- The common closed interval carries full mass, in the form needed for
compactness of the probability-measure approximation family. -/
theorem measure_compl_Icc_eq_zero (E : BoundedPaths.Environment) (B : ℕ) :
    measure E.rates B (Set.Icc 0 (3 * E.clock))ᶜ = 0 := by
  have hae : Set.Icc 0 (3 * E.clock) ∈ ae (measure E.rates B) :=
    Filter.mem_of_superset (measure E.rates B).support_mem_ae (support_measure_subset_Icc E B)
  exact hae

end KM.JacobiSpectral
