module

public import KM.HalfLineChambers
public import KM.PolynomialBranching
public import KM.RecursiveHarmonic

                                                                       
                                                                          
                                                                   
                                                                                
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.HarmonicPolynomialIdentification
open HalfLineChambers PolynomialBranching

theorem value_false_one {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (ν : Fin 1 → ℕ) : value R false ν = 1 := by
  rw [value_eq_coefficientDet]
  simp [PackedPolynomial.scalar, Polynomial.coeff_zero_eq_eval_zero,
    Q_false_eval_zero hR hL]

/-- Source (69) at zero, now written with the actual Up links and a genuine
finite-support sum over natural chambers. -/
theorem up_value_tsum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (x : LinkIntertwining.NatOrdered (k + 1)) :
    (∑' y : LinkIntertwining.NatOrdered k,
      linkUp R (sourceOrdered R hL x) (sourceOrdered R hL y) * value R true y.val) =
      value R false x.val := by
  simp_rw [linkUp_sourceOrdered_piFinset, ite_mul, zero_mul]
  change (∑' y : LinkIntertwining.NatOrdered k,
    if y.val ∈ upRows x.val then (∏ i : Fin k, dualWeight R (y.val i : ℤ)) *
      value R true y.val else 0) = _
  rw [tsum_ordered_eq_sum (upRows x.val)
    (fun y hy => upRows_strictMono x.property hy)
    (fun y : Fin k → ℕ => (∏ i : Fin k, dualWeight R (y i : ℤ)) * value R true y)]
  exact (original_branching_zero hR hL x.val x.property).symm

/-- Source (70) at zero, now written with the actual Same links. -/
theorem same_value_tsum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (x : LinkIntertwining.NatOrdered (k + 1)) :
    (∑' y : LinkIntertwining.NatOrdered (k + 1),
      linkSame R (sourceOrdered R hL x) (sourceOrdered R hL y) * value R false y.val) =
      value R true x.val := by
  simp_rw [linkSame_sourceOrdered_piFinset, ite_mul, zero_mul]
  change (∑' y : LinkIntertwining.NatOrdered (k + 1),
    if y.val ∈ sameRows x.val then (∏ i : Fin (k + 1), weight R (y.val i : ℤ)) *
      value R false y.val else 0) = _
  rw [tsum_ordered_eq_sum (sameRows x.val) (fun y hy => sameRows_strictMono hy)
    (fun y : Fin (k + 1) → ℕ => (∏ i : Fin (k + 1), weight R (y i : ℤ)) * value R false y)]
  exact (dual_branching_zero hR hL x.val x.property).symm

/-- Simultaneous identification along the alternating recursive levels. -/
theorem sourceOrdered_identification {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    (∀ x : LinkIntertwining.NatOrdered (n + 1),
      RecursiveHarmonic.original R hL n (sourceOrdered R hL x) = value R false x.val) ∧
    (∀ x : LinkIntertwining.NatOrdered (n + 1),
      RecursiveHarmonic.dual R hL n (sourceOrdered R hL x) = value R true x.val) := by
  have same (n : ℕ)
      (ho : ∀ x : LinkIntertwining.NatOrdered (n + 1),
        RecursiveHarmonic.original R hL n (sourceOrdered R hL x) = value R false x.val) :
      ∀ x : LinkIntertwining.NatOrdered (n + 1),
        RecursiveHarmonic.dual R hL n (sourceOrdered R hL x) = value R true x.val := by
    intro x
    rw [RecursiveHarmonic.dual_eq, ← (sourceOrderedEquiv R hL (n + 1)).tsum_eq]
    simp only [sourceOrderedEquiv, Equiv.coe_fn_mk, ho]
    exact same_value_tsum hR hL x
  induction n with
  | zero =>
    have ho : ∀ x : LinkIntertwining.NatOrdered 1,
        RecursiveHarmonic.original R hL 0 (sourceOrdered R hL x) = value R false x.val := by
      intro x
      rw [RecursiveHarmonic.original_zero, value_false_one hR hL]
    exact ⟨ho, same 0 ho⟩
  | succ n ih =>
    have ho : ∀ x : LinkIntertwining.NatOrdered (n + 2),
        RecursiveHarmonic.original R hL (n + 1) (sourceOrdered R hL x) = value R false x.val := by
      intro x
      rw [RecursiveHarmonic.original_succ, ← (sourceOrderedEquiv R hL (n + 1)).tsum_eq]
      simp only [sourceOrderedEquiv, Equiv.coe_fn_mk, ih.2]
      exact up_value_tsum hR hL x
    exact ⟨ho, same (n + 1) ho⟩

theorem original_eq_value {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    RecursiveHarmonic.original R hL n x = value R false (toNatOrdered R hL x).val := by
  simpa only [sourceOrdered_toNatOrdered] using
    (sourceOrdered_identification hR hL n).1 (toNatOrdered R hL x)

theorem dual_eq_value {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    RecursiveHarmonic.dual R hL n x = value R true (toNatOrdered R hL x).val := by
  simpa only [sourceOrdered_toNatOrdered] using
    (sourceOrdered_identification hR hL n).2 (toNatOrdered R hL x)

/-- Actual original recursive harmonic function equals the genuine
multivariate polynomial extension at the all-zero tuple. -/
theorem original_eq_eval_normalizedQExtension {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    RecursiveHarmonic.original R hL n x =
      MvPolynomial.eval (fun _ => 0) (MultivariatePolynomial.normalizedQExtension R false
        (fun i : Fin (n + 1) => (x.val i).val.toNat)) :=
  original_eq_value hR hL n x

/-- Dual counterpart with exactly the same row-length normalization. -/
theorem dual_eq_eval_normalizedQExtension {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    RecursiveHarmonic.dual R hL n x =
      MvPolynomial.eval (fun _ => 0) (MultivariatePolynomial.normalizedQExtension R true
        (fun i : Fin (n + 1) => (x.val i).val.toNat)) :=
  dual_eq_value hR hL n x

/-- Positivity of both source polynomial evaluations, with no bounded-rate
restriction, follows from the actual finite interlacing recursion. -/
theorem eval_normalizedQExtension_pos {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    0 < MvPolynomial.eval (fun _ => 0) (MultivariatePolynomial.normalizedQExtension R false
      (fun i : Fin (n + 1) => (x.val i).val.toNat)) ∧
    0 < MvPolynomial.eval (fun _ => 0) (MultivariatePolynomial.normalizedQExtension R true
      (fun i : Fin (n + 1) => (x.val i).val.toNat)) := by
  rw [← original_eq_eval_normalizedQExtension hR hL n x,
    ← dual_eq_eval_normalizedQExtension hR hL n x]
  exact ⟨(RecursiveHarmonic.positive hR hL n).1 x, (RecursiveHarmonic.positive hR hL n).2 x⟩

#print axioms sourceOrdered_identification
#print axioms original_eq_eval_normalizedQExtension
#print axioms dual_eq_eval_normalizedQExtension
#print axioms eval_normalizedQExtension_pos

end KM.HarmonicPolynomialIdentification
