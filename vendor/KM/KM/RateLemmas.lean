module

public import KM.Rates
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Elementary symmetrizing-weight identities for arXiv:1709.10444v2,
§2.1, (8)--(13). These results concern the explicit rate products only;
they do not assert existence of a birth--death process or natural boundaries. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace KM

@[simp] theorem weight_zero (R : Rates) : weight R 0 = 1 := by
  simp [weight]

@[simp] theorem dualWeight_zero (R : Rates) : dualWeight R 0 = 1 :=
  weight_zero (dualRates R)

/-- The product recurrence on the nonnegative half of either lattice. -/
theorem weight_nat_succ (R : Rates) (n : ℕ) :
    weight R ((n : ℤ) + 1) =
      weight R n * (R.birth n / R.death ((n : ℤ) + 1)) := by
  have hn : 0 ≤ (n : ℤ) + 1 := by omega
  simp [weight, hn, Finset.prod_range_succ, mul_div_mul_comm]

/-- Detailed balance at every nonnegative edge, with the needed denominator
nonvanishing stated explicitly. -/
theorem weight_nat_detailed_balance (R : Rates) (n : ℕ)
    (hd : R.death ((n : ℤ) + 1) ≠ 0) :
    weight R n * R.birth n =
      weight R ((n : ℤ) + 1) * R.death ((n : ℤ) + 1) := by
  rw [weight_nat_succ]
  field_simp

/-- Active nonnegative sites belong to both allowed lattices. -/
theorem inLattice_nat (L : Lattice) (n : ℕ) : InLattice L n :=
  Or.inr (Int.natCast_nonneg n)

namespace PositiveRates

theorem birth_pos {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) : 0 < R.birth x := hR.1 x hx

theorem death_pos {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) (ha : R.lattice = .bilateral ∨ x ≠ 0) :
    0 < R.death x := hR.2.1 x hx ha

theorem birth_nat_pos {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    0 < R.birth n := hR.birth_pos (inLattice_nat _ n)

theorem death_nat_succ_pos {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    0 < R.death ((n : ℤ) + 1) := by
  apply hR.death_pos (Or.inr (by omega)) (Or.inr (by omega))

/-- The explicit original weight is strictly positive at every active site,
including the negative tail on the bilateral lattice. -/
theorem weight_pos {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) : 0 < weight R x := by
  unfold weight
  split_ifs with h
  · apply Finset.prod_pos
    intro i hi
    exact div_pos (hR.birth_nat_pos i) (hR.death_nat_succ_pos i)
  · have hb : R.lattice = .bilateral := hx.resolve_right h
    apply Finset.prod_pos
    intro i hi
    exact div_pos (hR.death_pos (Or.inl hb) (Or.inl hb))
      (hR.birth_pos (Or.inl hb))

theorem weight_nat_pos {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    0 < weight R n := hR.weight_pos (inLattice_nat _ n)

/-- The killed dual still has positive weights on its active lattice.
In particular no reflecting-boundary assumption is imposed on its death at 0. -/
theorem dualWeight_pos {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) : 0 < dualWeight R x := by
  unfold dualWeight weight
  split_ifs with h
  · apply Finset.prod_pos
    intro i hi
    exact div_pos (hR.death_nat_succ_pos i) (hR.birth_nat_pos (i + 1))
  · have hb : R.lattice = .bilateral := hx.resolve_right h
    apply Finset.prod_pos
    intro i hi
    exact div_pos (hR.birth_pos (Or.inl hb))
      (hR.death_pos (Or.inl hb) (Or.inl hb))

theorem dualWeight_nat_pos {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    0 < dualWeight R n := hR.dualWeight_pos (inLattice_nat _ n)

theorem weight_nat_detailed_balance {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    weight R n * R.birth n =
      weight R ((n : ℤ) + 1) * R.death ((n : ℤ) + 1) :=
  KM.weight_nat_detailed_balance R n (ne_of_gt (hR.death_nat_succ_pos n))

end PositiveRates

/-- The dual product recurrence; its denominator is the next original birth. -/
theorem dualWeight_nat_succ (R : Rates) (n : ℕ) :
    dualWeight R ((n : ℤ) + 1) =
      dualWeight R n * (R.death ((n : ℤ) + 1) / R.birth ((n : ℤ) + 1)) :=
  weight_nat_succ (dualRates R) n

/-- The normalisation π(0)=π̂(0)=1 forces the factor λ(0).
This is the source's weight relation, stated without dividing by a product. -/
theorem dualWeight_birth_weight_nat {R : Rates} (hR : PositiveRates R) (n : ℕ) :
    dualWeight R n * R.birth n * weight R n = R.birth 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, dualWeight_nat_succ, weight_nat_succ]
    have hb := ne_of_gt (hR.birth_nat_pos (n + 1))
    have hd := ne_of_gt (hR.death_nat_succ_pos n)
    push_cast at hb
    field_simp
    nlinarith [ih]

/-- The negative-tail recurrence, oriented toward the normalization site. -/
theorem weight_neg_nat_succ (R : Rates) (n : ℕ) :
    weight R (-((n : ℤ) + 1)) =
      weight R (-(n : ℤ)) *
        (R.death (-(n : ℤ)) / R.birth (-((n : ℤ) + 1))) := by
  have hn : ¬ 0 ≤ -((n : ℤ) + 1) := by omega
  rw [weight, ite_eq_right hn]
  rw [neg_neg, show ((n : ℤ) + 1).toNat = n + 1 by omega]
  rw [Finset.prod_range_succ']
  have hshift : (∏ k ∈ Finset.range n,
      R.death (-((n : ℤ) + 1) + ↑(k + 1) + 1) /
        R.birth (-((n : ℤ) + 1) + ↑(k + 1))) = weight R (-(n : ℤ)) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [weight, ite_eq_right (by omega)]
      simp only [neg_neg, Int.toNat_natCast]
      apply Finset.prod_congr rfl
      intro i hi
      congr 2 <;> push_cast <;> ring
  rw [hshift]
  congr 2; congr 1; ring

/-- Dual negative-tail recurrence with its actual killed boundary rates. -/
theorem dualWeight_neg_nat_succ (R : Rates) (n : ℕ) :
    dualWeight R (-((n : ℤ) + 1)) =
      dualWeight R (-(n : ℤ)) *
        (R.birth (-(n : ℤ)) / R.death (-((n : ℤ) + 1) + 1)) :=
  weight_neg_nat_succ (dualRates R) n

namespace PositiveRates

/-- Detailed balance across every active edge. In the bilateral case this
includes the edge from -1 to 0. -/
theorem weight_detailed_balance {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) :
    weight R x * R.birth x = weight R (x + 1) * R.death (x + 1) := by
  by_cases hn : 0 ≤ x
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact hR.weight_nat_detailed_balance n
  · let n := (-x - 1).toNat
    have he : x = -((n : ℤ) + 1) := by dsimp [n]; omega
    rw [he, weight_neg_nat_succ]
    have hx1 : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
    rw [hx1]
    have hb : R.birth (-((n : ℤ) + 1)) ≠ 0 := by
      rw [← he]
      exact ne_of_gt (hR.birth_pos hx)
    field_simp

/-- The forward product recurrence on the entire active lattice. -/
theorem weight_add_one {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) :
    weight R (x + 1) = weight R x * (R.birth x / R.death (x + 1)) := by
  have hd : R.death (x + 1) ≠ 0 := by
    apply ne_of_gt
    apply hR.death_pos
    · rcases hx with hb | hx
      · exact Or.inl hb
      · exact Or.inr (by omega)
    · rcases hx with hb | hx
      · exact Or.inl hb
      · exact Or.inr (by omega)
  rw [← mul_div_assoc]
  exact (eq_div_iff hd).mpr (hR.weight_detailed_balance hx).symm

end PositiveRates

/-- Negative half of the dual/original weight relation, requiring the
bilateral lattice so that every rate used by the tail is active. -/
theorem dualWeight_birth_weight_neg_nat {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .bilateral) (n : ℕ) :
    dualWeight R (-(n : ℤ)) * R.birth (-(n : ℤ)) * weight R (-(n : ℤ)) =
      R.birth 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [dualWeight_neg_nat_succ, weight_neg_nat_succ]
    have hd : R.death (-(n : ℤ)) ≠ 0 :=
      ne_of_gt (hR.death_pos (Or.inl hL) (Or.inl hL))
    have hb : R.birth (-((n : ℤ) + 1)) ≠ 0 :=
      ne_of_gt (hR.birth_pos (Or.inl hL))
    have he : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
    rw [he]
    field_simp
    nlinarith [ih]

/-- The normalisation relation on every active site of either lattice. -/
theorem dualWeight_birth_weight {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) :
    dualWeight R x * R.birth x * weight R x = R.birth 0 := by
  by_cases hn : 0 ≤ x
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact dualWeight_birth_weight_nat hR n
  · have hL : R.lattice = .bilateral := hx.resolve_right hn
    let n := (-x).toNat
    have he : x = -(n : ℤ) := by dsimp [n]; omega
    rw [he]
    exact dualWeight_birth_weight_neg_nat hR hL n

/-- Equivalent quotient form with the normalization factor explicit. -/
theorem dualWeight_eq_birth_zero_div {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) :
    dualWeight R x = R.birth 0 / (R.birth x * weight R x) := by
  have hp : R.birth x * weight R x ≠ 0 :=
    mul_ne_zero (ne_of_gt (hR.birth_pos hx)) (ne_of_gt (hR.weight_pos hx))
  apply (eq_div_iff hp).mpr
  simpa [mul_assoc] using dualWeight_birth_weight hR hx

namespace PositiveRates

/-- Dual detailed balance across every active edge, including the bilateral
edge -1 to 0. The dual killing rate at zero is left unchanged. -/
theorem dualWeight_detailed_balance {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) :
    dualWeight R x * R.death (x + 1) =
      dualWeight R (x + 1) * R.birth (x + 1) := by
  have hx1 : InLattice R.lattice (x + 1) := by
    rcases hx with hL | hx
    · exact Or.inl hL
    · exact Or.inr (by omega)
  have hd : R.death (x + 1) ≠ 0 := by
    apply ne_of_gt
    apply hR.death_pos hx1
    rcases hx with hL | hx
    · exact Or.inl hL
    · exact Or.inr (by omega)
  have hb := ne_of_gt (hR.birth_pos hx)
  have hb1 := ne_of_gt (hR.birth_pos hx1)
  have hw := ne_of_gt (hR.weight_pos hx)
  rw [dualWeight_eq_birth_zero_div hR hx,
    dualWeight_eq_birth_zero_div hR hx1, hR.weight_add_one hx]
  field_simp

theorem dualWeight_add_one {R : Rates} (hR : PositiveRates R) {x : ℤ}
    (hx : InLattice R.lattice x) :
    dualWeight R (x + 1) =
      dualWeight R x * (R.death (x + 1) / R.birth (x + 1)) := by
  have hx1 : InLattice R.lattice (x + 1) := by
    rcases hx with hL | hx
    · exact Or.inl hL
    · exact Or.inr (by omega)
  rw [← mul_div_assoc]
  exact (eq_div_iff (ne_of_gt (hR.birth_pos hx1))).mpr
    (hR.dualWeight_detailed_balance hx).symm

end PositiveRates

end KM
