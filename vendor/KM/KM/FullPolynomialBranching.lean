module

public import KM.PolynomialBranching

   
                                 

                                                                     
                                                                       
                                                                         
                                                                           
                                                                     

                                                                           
                                                                        
                                                                          
  
@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace KM.FullPolynomialBranching
open PolynomialBranching MultivariatePolynomial

/-- The row difference determinant operation works over any commutative ring. -/
theorem determinant_row_differences {A : Type*} [CommRing A] {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) A) (hc : ∀ i, M i 0 = 1) :
    M.det = (Matrix.of fun i j : Fin k => M i.succ j.succ - M i.castSucc j.succ).det := by
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
    fun i => Fin.cases (M 0) (fun l j => M l.succ j - M l.castSucc j) i
  calc
    M.det = N.det := Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun _ => rfl) (fun i j => by simp [N])
    _ = (N.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [N, hc]
    _ = _ := rfl

/-- Finite row multilinearity over the polynomial coefficient ring. -/
theorem determinant_row_sums {A : Type*} [CommRing A] {k : ℕ}
    (s : Fin k → Finset ℕ) (w : ℕ → A) (g : ℕ → Fin k → A) :
    (Matrix.of fun i j : Fin k => ∑ z ∈ s i, w z * g z j).det =
      ∑ y ∈ Fintype.piFinset s, (∏ i : Fin k, w (y i)) *
        (Matrix.of fun i j : Fin k => g (y i) j).det := by
  let D := (Matrix.detRowAlternating : (Fin k → A) [⋀^Fin k]→ₗ[A] A).toMultilinearMap
  have he : (Matrix.of fun i j : Fin k => ∑ z ∈ s i, w z * g z j) =
      (fun i => ∑ z ∈ s i, w z • g z) := by
    ext i j
    simp [Finset.sum_apply]
  rw [he]
  change D (fun i => ∑ z ∈ s i, w z • g z) = _
  rw [D.map_sum_finset]
  apply Finset.sum_congr rfl
  intro y _
  exact D.map_smul_univ (fun i => w (y i)) (fun i => g (y i))

/-- The same-size determinant branching identity before cancellation of the
Vandermonde, valid after evaluation into any commutative ring. -/
theorem same_evaluation_determinant {A : Type*} [CommRing A]
    {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν)
    (f : ℝ →+* A) (x : Fin (k + 1) → A) :
    (Matrix.of fun i j : Fin (k + 1) => (Q R true (ν i)).eval₂ f (x j)).det =
      ∑ y ∈ sameRows ν, (∏ i : Fin (k + 1), f (weight R (y i))) *
        (Matrix.of fun i j : Fin (k + 1) => (Q R false (y i)).eval₂ f (x j)).det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
    Matrix.of fun i j => (Q R true (ν i)).eval₂ f (x j)
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
    fun i => Fin.cases (M 0) (fun l j => M l.succ j - M l.castSucc j) i
  have hMN : M.det = N.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun _ => rfl) (fun i j => by simp [N])
  have he : N = (Matrix.of fun i j : Fin (k + 1) =>
      ∑ z ∈ Finset.Ico (sameLower ν i) (ν i + 1),
        f (weight R z) * (Q R false z).eval₂ f (x j)) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := congrArg (fun p : Polynomial ℝ => p.eval₂ f (x j))
        (Q_weighted_sum hR hL (ν 0))
      simpa only [N, M, Matrix.of_apply, Fin.cases_zero, sameLower, Fin.cons_zero,
        Nat.Ico_zero_eq_range, eval₂_finsetSum, eval₂_mul, eval₂_C] using h.symm
    · have h := congrArg (fun p : Polynomial ℝ => p.eval₂ f (x j))
        (Q_true_gap hR hL (ν i.castSucc) (ν i.succ)
          (hν.monotone (Fin.castSucc_le_succ i)))
      simpa only [N, M, Matrix.of_apply, Fin.cases_succ, sameLower, Fin.cons_succ,
        eval₂_sub, eval₂_finsetSum, eval₂_mul, eval₂_C] using h
  change M.det = _
  rw [hMN, he, determinant_row_sums]
  rfl

/-- The original-to-dual determinant branching identity, with endpoint and
spectral factors displayed explicitly rather than divided out. -/
theorem up_evaluation_determinant {A : Type*} [CommRing A]
    {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν)
    (f : ℝ →+* A) (x : Fin k → A) :
    (-f (R.birth 0)) ^ k *
      (Matrix.of fun i j : Fin (k + 1) =>
        (Q R false (ν i)).eval₂ f ((Fin.cons (0 : A) x : Fin (k + 1) → A) j)).det =
      (∏ j : Fin k, x j) * ∑ y ∈ upRows ν,
        (∏ i : Fin k, f (dualWeight R (y i))) *
          (Matrix.of fun i j : Fin k => (Q R true (y i)).eval₂ f (x j)).det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
    Matrix.of fun i j => (Q R false (ν i)).eval₂ f
      ((Fin.cons (0 : A) x : Fin (k + 1) → A) j)
  have hc : ∀ i, M i 0 = 1 := by
    intro i
    change (Q R false (ν i)).eval₂ f 0 = 1
    rw [eval₂_at_zero, coeff_zero_eq_eval_zero, Q_false_eval_zero hR hL, map_one]
  have hd := determinant_row_differences M hc
  have hs := Matrix.det_mul_column (fun _ : Fin k => -f (R.birth 0))
    (fun i j : Fin k => M i.succ j.succ - M i.castSucc j.succ)
  simp only [Finset.prod_const, Finset.card_fin] at hs
  have he : (Matrix.of fun i j : Fin k =>
      (-f (R.birth 0)) * (M i.succ j.succ - M i.castSucc j.succ)) =
      (Matrix.of fun i j : Fin k => x j *
        ∑ z ∈ Finset.Ico (ν i.castSucc) (ν i.succ),
          f (dualWeight R z) * (Q R true z).eval₂ f (x j)) := by
    ext i j
    have h := congrArg (fun p : Polynomial ℝ => p.eval₂ f (x j))
      (Q_false_gap hR hL (ν i.castSucc) (ν i.succ)
        (hν.monotone (Fin.castSucc_le_succ i)))
    simp only [eval₂_mul, eval₂_C, eval₂_sub, eval₂_neg, eval₂_X, eval₂_finsetSum] at h
    simp only [Matrix.of_apply]
    change (-f (R.birth 0)) *
      ((Q R false (ν i.succ)).eval₂ f (x j) -
        (Q R false (ν i.castSucc)).eval₂ f (x j)) = _
    linear_combination -h
  change (-f (R.birth 0)) ^ k * M.det = _
  rw [hd]
  calc
    _ = (Matrix.of fun i j : Fin k =>
        (-f (R.birth 0)) * (M i.succ j.succ - M i.castSucc j.succ)).det := hs.symm
    _ = _ := by
      rw [he]
      have hf := Matrix.det_mul_row x
        (Matrix.of fun i j : Fin k => ∑ z ∈ Finset.Ico (ν i.castSucc) (ν i.succ),
          f (dualWeight R z) * (Q R true z).eval₂ f (x j))
      simp only [Matrix.of_apply] at hf
      rw [hf, determinant_row_sums]
      rfl

/-- Full polynomial form of the same-size branching rule (70). -/
theorem dual_QExtension_branching {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    QExtension R true ν = ∑ y ∈ sameRows ν,
      MvPolynomial.C (∏ i : Fin (k + 1), weight R (y i)) * QExtension R false y := by
  apply extension_unique
  have hn := same_evaluation_determinant hR hL ν hν
    (MvPolynomial.C : ℝ →+* MvPolynomial (Fin (k + 1)) ℝ) MvPolynomial.X
  calc
    determinantPolynomial (fun i => Q R true (ν i)) =
        ∑ y ∈ sameRows ν, MvPolynomial.C (∏ i : Fin (k + 1), weight R (y i)) *
          determinantPolynomial (fun i => Q R false (y i)) := by
      simpa only [determinantPolynomial, map_prod] using hn
    _ = vandermondePolynomial ℝ (k + 1) * ∑ y ∈ sameRows ν,
        MvPolynomial.C (∏ i : Fin (k + 1), weight R (y i)) * QExtension R false y := by
      simp only [QExtension, extension_spec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

/-- Full polynomial form of (69), with the endpoint scalar cleared. -/
theorem original_QExtension_branching {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    MvPolynomial.C ((-R.birth 0) ^ k) * zeroFirst (QExtension R false ν) =
      ∑ y ∈ upRows ν, MvPolynomial.C (∏ i : Fin k, dualWeight R (y i)) *
        QExtension R true y := by
  let D : MvPolynomial (Fin k) ℝ :=
    (∏ j : Fin k, MvPolynomial.X j) * vandermondePolynomial ℝ k
  have hD : D ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ => MvPolynomial.X_ne_zero j)
    vandermondePolynomial_ne_zero
  have hv : zeroFirst (vandermondePolynomial ℝ (k + 1)) = D := by
    rw [zeroFirst, eval₂_vandermondePolynomial, det_vandermonde_cons_zero]
    rfl
  have hnum : zeroFirst (determinantPolynomial (fun i => Q R false (ν i))) =
      D * zeroFirst (QExtension R false ν) := by
    have h := congrArg (zeroFirst (A := ℝ) (k := k))
      (extension_spec (fun i => Q R false (ν i)))
    rw [map_mul, hv] at h
    exact h
  have hn : MvPolynomial.C ((-R.birth 0) ^ k) *
      zeroFirst (determinantPolynomial (fun i => Q R false (ν i))) =
      (∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℝ)) * ∑ y ∈ upRows ν,
        MvPolynomial.C (∏ i : Fin k, dualWeight R (y i)) *
          determinantPolynomial (fun i => Q R true (y i)) := by
    rw [zeroFirst, eval₂_determinantPolynomial]
    simpa only [map_pow, map_neg, map_prod, determinantPolynomial] using
      up_evaluation_determinant hR hL ν hν
        (MvPolynomial.C : ℝ →+* MvPolynomial (Fin k) ℝ) MvPolynomial.X
  apply mul_left_cancel₀ hD
  calc
    D * (MvPolynomial.C ((-R.birth 0) ^ k) * zeroFirst (QExtension R false ν)) =
        MvPolynomial.C ((-R.birth 0) ^ k) *
          zeroFirst (determinantPolynomial (fun i => Q R false (ν i))) := by
      rw [hnum]
      ring
    _ = (∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℝ)) * ∑ y ∈ upRows ν,
        MvPolynomial.C (∏ i : Fin k, dualWeight R (y i)) *
          determinantPolynomial (fun i => Q R true (y i)) := hn
    _ = D * ∑ y ∈ upRows ν, MvPolynomial.C (∏ i : Fin k, dualWeight R (y i)) *
        QExtension R true y := by
      simp only [QExtension, extension_spec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      dsimp [D]
      ring

                                                                         
                                              
theorem dual_branching_polynomial {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    normalizedQExtension R true ν = ∑ y ∈ sameRows ν,
      MvPolynomial.C (∏ i : Fin (k + 1), weight R (y i)) *
        normalizedQExtension R false y := by
  rw [normalizedQExtension, dual_QExtension_branching hR hL ν hν, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [normalizedQExtension]
  ring

                                                                 
                                                                            
theorem original_branching_polynomial {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν) :
    zeroFirst (normalizedQExtension R false ν) = ∑ y ∈ upRows ν,
      MvPolynomial.C (∏ i : Fin k, dualWeight R (y i)) * normalizedQExtension R true y := by
  rw [normalizedQExtension, map_mul]
  rw [show zeroFirst (MvPolynomial.C (PackedPolynomial.scalar R (k + 1))) =
    (MvPolynomial.C (PackedPolynomial.scalar R (k + 1)) : MvPolynomial (Fin k) ℝ) by
      simp [zeroFirst]]
  rw [PackedPolynomial.scalar_succ, map_mul, mul_assoc,
    original_QExtension_branching hR hL ν hν, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [normalizedQExtension]
  ring


/-- Polynomial substitution agrees with adjoining a zero spectral variable. -/
theorem eval_zeroFirst {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (x : Fin k → ℝ) :
    MvPolynomial.eval x (zeroFirst p) =
      MvPolynomial.eval (Fin.cons (0 : ℝ) x : Fin (k + 1) → ℝ) p := by
  have h : (MvPolynomial.eval x).comp zeroFirst =
      MvPolynomial.eval (Fin.cons (0 : ℝ) x : Fin (k + 1) → ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [zeroFirst]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [zeroFirst]
  exact RingHom.congr_fun h p

/-- Evaluation form of (69), including coincident remaining variables. -/
theorem original_branching_evaluation {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν)
    (x : Fin k → ℝ) :
    MvPolynomial.eval (Fin.cons (0 : ℝ) x : Fin (k + 1) → ℝ)
        (normalizedQExtension R false ν) =
      ∑ y ∈ upRows ν, (∏ i : Fin k, dualWeight R (y i)) *
        MvPolynomial.eval x (normalizedQExtension R true y) := by
  have h := congrArg (MvPolynomial.eval x) (original_branching_polynomial hR hL ν hν)
  simpa only [eval_zeroFirst, map_sum, map_mul, MvPolynomial.eval_C] using h

/-- Evaluation form of (70), including all spectral collisions. -/
theorem dual_branching_evaluation {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (ν : Fin (k + 1) → ℕ) (hν : StrictMono ν)
    (x : Fin (k + 1) → ℝ) :
    MvPolynomial.eval x (normalizedQExtension R true ν) =
      ∑ y ∈ sameRows ν, (∏ i : Fin (k + 1), weight R (y i)) *
        MvPolynomial.eval x (normalizedQExtension R false y) := by
  have h := congrArg (MvPolynomial.eval x) (dual_branching_polynomial hR hL ν hν)
  simpa only [map_sum, map_mul, MvPolynomial.eval_C] using h


end KM.FullPolynomialBranching
