module

public import KM.UpIntertwining

/-! Chapman--Kolmogorov for the actual bounded half-line KM determinants
and the independently defined killed masses. Countable Cauchy--Binet is
applied to the checked one-particle semigroup, including dual absorption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.KilledSemigroup

theorem matrixPower_cemetery (E : BoundedPaths.Environment) (dual : Bool)
    (k : ℕ) (y : BoundedPaths.State) :
    DetStructures.matrixPower (BoundedPaths.holding E dual) k none y =
      DetStructures.delta none y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [DetStructures.matrixPower, BoundedPaths.holding, BoundedPaths.atom]
    simpa only [ite_mul, one_mul, zero_mul, tsum_ite_eq] using ih

/-- The cemetery cannot return to a live endpoint. This is required to
restrict the full honest one-particle semigroup to the live half-line. -/
theorem kernel_cemetery_live (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (m : ℕ) : BoundedPaths.kernel E dual t none (some m) = 0 := by
  simp [BoundedPaths.kernel, DetStructures.poissonEvolution, matrixPower_cemetery,
    DetStructures.delta]

theorem live_kernel_hasSum (E : BoundedPaths.Environment) (dual : Bool)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (n m : ℕ) :
    HasSum (fun k : ℕ => BoundedPaths.kernel E dual s (some n) (some k) *
      BoundedPaths.kernel E dual t (some k) (some m))
      (BoundedPaths.kernel E dual (s + t) (some n) (some m)) := by
  have h := (BoundedPaths.kernel_stochasticSemigroup E dual).2.2.2 s t hs ht
    (some n) (some m)
  have hz (z : BoundedPaths.State) (hn : z ∉ Set.range (some : ℕ → BoundedPaths.State)) :
      BoundedPaths.kernel E dual s (some n) z *
        BoundedPaths.kernel E dual t z (some m) = 0 := by
    cases z with
    | none => rw [kernel_cemetery_live, mul_zero]
    | some k => exact False.elim (hn ⟨k, rfl⟩)
  apply ((Option.some_injective ℕ).hasSum_iff hz).mpr
  exact h.2 ▸ h.1.hasSum

/-- Genuine real convergence of the live one-particle convolution. -/
theorem bounded_transition_hasSum (E : BoundedPaths.Environment) (dual : Bool)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Site E.rates.lattice) :
    HasSum (fun k : ℕ => transition E.rates dual s x (BoundedPaths.liveSite E k) *
      transition E.rates dual t (BoundedPaths.liveSite E k) y)
      (transition E.rates dual (s + t) x y) := by
  obtain ⟨n, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 x
  obtain ⟨m, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 y
  simpa only [FiniteBoxComparison.transition_eq_kernel E dual s hs,
    FiniteBoxComparison.transition_eq_kernel E dual t ht,
    FiniteBoxComparison.transition_eq_kernel E dual (s + t) (add_nonneg hs ht)] using
      live_kernel_hasSum E dual s t hs ht n m

theorem bounded_transition_zero (E : BoundedPaths.Environment) (dual : Bool)
    (x y : Site E.rates.lattice) :
    transition E.rates dual 0 x y = DetStructures.delta x y := by
  obtain ⟨n, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 x
  obtain ⟨m, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 y
  rw [FiniteBoxComparison.transition_eq_kernel E dual 0 le_rfl,
    (BoundedPaths.kernel_stochasticSemigroup E dual).2.2.1]
  simp [DetStructures.delta, (FiniteBoxComparison.liveSite_bijective E).1.eq_iff]

/-- Countable Cauchy--Binet supplies both the actual KM convolution law
and its real `HasSum`; this includes the empty chamber. -/
theorem bounded_kmDet_hasSum (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber E.rates.lattice n) :
    HasSum (fun z : Chamber E.rates.lattice n =>
      kmDet E.rates dual s x z * kmDet E.rates dual t z y)
      (kmDet E.rates dual (s + t) x y) := by
  let A : Matrix (Fin n) ℕ ℝ :=
    fun i k => transition E.rates dual s (x.val i) (BoundedPaths.liveSite E k)
  let B : Matrix ℕ (Fin n) ℝ :=
    fun k j => transition E.rates dual t (BoundedPaths.liveSite E k) (y.val j)
  let C : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => transition E.rates dual (s + t) (x.val i) (y.val j)
  have hentry (i j : Fin n) : HasSum (fun k => A i k * B k j) (C i j) :=
    bounded_transition_hasSum E dual s t hs ht (x.val i) (y.val j)
  have hn (z : LinkIntertwining.NatOrdered n) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet E.rates dual s x (LinkIntertwining.sourceOrdered E z) *
      kmDet E.rates dual t (LinkIntertwining.sourceOrdered E z) y
    exact mul_nonneg (LinkIntertwining.bounded_kmDet_nonneg E dual n s hs _ _)
      (LinkIntertwining.bounded_kmDet_nonneg E dual n t ht _ _)
  have h := DetStructures.KM.CountableCauchyBinet.determinant_comp A B C hentry hn
  apply (LinkIntertwining.sourceOrderedEquiv E n).hasSum_iff.mp
  exact h

theorem bounded_kmDet_add (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber E.rates.lattice n) :
    kmDet E.rates dual (s + t) x y =
      ∑' z, kmDet E.rates dual s x z * kmDet E.rates dual t z y :=
  (bounded_kmDet_hasSum E dual n s t hs ht x y).tsum_eq.symm

theorem bounded_kmDet_zero (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (x y : Chamber E.rates.lattice n) :
    kmDet E.rates dual 0 x y = DetStructures.delta x y := by
  unfold kmDet
  simp_rw [bounded_transition_zero]
  rw [FiniteKarlinMcGregor.det_delta_ordered _ _ x.property y.property]
  simp [FiniteKarlinMcGregor.delta, DetStructures.delta, Subtype.val_injective.eq_iff]

/-- Positive-kernel Chapman--Kolmogorov for the actual KM determinant. -/
theorem bounded_kmDet_comp (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber E.rates.lattice n) :
    (∑' z, ENNReal.ofReal (kmDet E.rates dual s x z) *
      ENNReal.ofReal (kmDet E.rates dual t z y)) =
      ENNReal.ofReal (kmDet E.rates dual (s + t) x y) := by
  have h := bounded_kmDet_hasSum E dual n s t hs ht x y
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun z => mul_nonneg (LinkIntertwining.bounded_kmDet_nonneg E dual n s hs x z)
      (LinkIntertwining.bounded_kmDet_nonneg E dual n t ht z y)) h.summable]
  apply tsum_congr
  intro z
  exact (ENNReal.ofReal_mul (LinkIntertwining.bounded_kmDet_nonneg E dual n s hs x z)).symm

/-- Chapman--Kolmogorov for the independent killed kernel, transported
through the checked killed Karlin--McGregor equality. -/
theorem bounded_killedMass_comp (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : Chamber E.rates.lattice n) :
    (∑' z, killedMass E.rates dual s x z * killedMass E.rates dual t z y) =
      killedMass E.rates dual (s + t) x y := by
  rw [(BoundedKarlinMcGregor.killedKMIdentity E dual n (s + t) (add_nonneg hs ht) x y).2]
  convert bounded_kmDet_comp E dual n s t hs ht x y using 1
  apply tsum_congr
  intro z
  rw [(BoundedKarlinMcGregor.killedKMIdentity E dual n s hs x z).2,
    (BoundedKarlinMcGregor.killedKMIdentity E dual n t ht z y).2]

theorem bounded_killedMass_zero (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (x y : Chamber E.rates.lattice n) :
    killedMass E.rates dual 0 x y = ENNReal.ofReal (DetStructures.delta x y) := by
  rw [(BoundedKarlinMcGregor.killedKMIdentity E dual n 0 le_rfl x y).2,
    bounded_kmDet_zero]

#print axioms bounded_kmDet_hasSum
#print axioms bounded_kmDet_zero
#print axioms bounded_kmDet_comp
#print axioms bounded_killedMass_comp
#print axioms bounded_killedMass_zero

end KM.KilledSemigroup
