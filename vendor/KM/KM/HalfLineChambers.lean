module

public import KM.LinkIntertwining

/-! Natural-coordinate adapters for arbitrary half-line rate systems.
No bounded-rate environment is needed for the chamber equivalence or the
literal weighted interlacing links. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace KM.HalfLineChambers

def natSite (R : Rates) (_hL : R.lattice = .halfLine) (n : ℕ) :
    Site R.lattice := ⟨n, Or.inr (Int.natCast_nonneg n)⟩

@[simp] theorem natSite_val (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    (natSite R hL n).val = (n : ℤ) := rfl

@[simp] theorem natSite_le_natSite (R : Rates) (hL : R.lattice = .halfLine)
    (n m : ℕ) : natSite R hL n ≤ natSite R hL m ↔ n ≤ m := by
  change (n : ℤ) ≤ (m : ℤ) ↔ n ≤ m
  omega

@[simp] theorem natSite_lt_natSite (R : Rates) (hL : R.lattice = .halfLine)
    (n m : ℕ) : natSite R hL n < natSite R hL m ↔ n < m := by
  change (n : ℤ) < (m : ℤ) ↔ n < m
  omega

def sourceOrdered (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (z : LinkIntertwining.NatOrdered n) : Chamber R.lattice n :=
  ⟨fun i => natSite R hL (z.val i), by
    intro i j hij
    exact (natSite_lt_natSite R hL _ _).mpr (z.property hij)⟩

@[simp] theorem sourceOrdered_apply (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (z : LinkIntertwining.NatOrdered n) (i : Fin n) :
    (sourceOrdered R hL z).val i = natSite R hL (z.val i) := rfl

@[simp] theorem sourceOrdered_val (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (z : LinkIntertwining.NatOrdered n) (i : Fin n) :
    ((sourceOrdered R hL z).val i).val = (z.val i : ℤ) := rfl

theorem site_nonneg (R : Rates) (hL : R.lattice = .halfLine)
    (x : Site R.lattice) : 0 ≤ x.val := by
  simpa [InLattice, hL] using x.property

def toNatOrdered (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice n) : LinkIntertwining.NatOrdered n :=
  ⟨fun i => (x.val i).val.toNat, by
    intro i j hij
    have hx : (x.val i).val < (x.val j).val := x.property hij
    have hi := site_nonneg R hL (x.val i)
    have hj := site_nonneg R hL (x.val j)
    dsimp
    omega⟩

@[simp] theorem toNatOrdered_val (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice n) (i : Fin n) :
    (toNatOrdered R hL x).val i = (x.val i).val.toNat := rfl

@[simp] theorem toNatOrdered_sourceOrdered (R : Rates)
    (hL : R.lattice = .halfLine) {n : ℕ} (z : LinkIntertwining.NatOrdered n) :
    toNatOrdered R hL (sourceOrdered R hL z) = z := by
  apply Subtype.ext
  funext i
  simp [toNatOrdered, sourceOrdered, natSite]

@[simp] theorem sourceOrdered_toNatOrdered (R : Rates)
    (hL : R.lattice = .halfLine) {n : ℕ} (x : Chamber R.lattice n) :
    sourceOrdered R hL (toNatOrdered R hL x) = x := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact Int.toNat_of_nonneg (site_nonneg R hL (x.val i))

def sourceOrderedEquiv (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    LinkIntertwining.NatOrdered n ≃ Chamber R.lattice n where
  toFun := sourceOrdered R hL
  invFun := toNatOrdered R hL
  left_inv := toNatOrdered_sourceOrdered R hL
  right_inv := sourceOrdered_toNatOrdered R hL

theorem sourceOrdered_bijective (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    Function.Bijective (@sourceOrdered R hL n) :=
  (sourceOrderedEquiv R hL n).bijective

/-- Exact natural-coordinate Up inequalities, with the strict endpoint on
the right as in source §2.3. -/
theorem interlacesUp_iff (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x : LinkIntertwining.NatOrdered (n + 1)) (y : LinkIntertwining.NatOrdered n) :
    InterlacesUp (sourceOrdered R hL y) (sourceOrdered R hL x) ↔
      ∀ i : Fin n, x.val i.castSucc ≤ y.val i ∧ y.val i < x.val i.succ := by
  simp [InterlacesUp]

/-- Exact natural-coordinate Same inequalities, including the lower
half-line endpoint through natural coordinates. -/
theorem interlacesSame_iff (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x y : LinkIntertwining.NatOrdered n) :
    InterlacesSame (sourceOrdered R hL y) (sourceOrdered R hL x) ↔
      (∀ i : Fin n, y.val i ≤ x.val i) ∧
      (∀ i j : Fin n, i.val + 1 = j.val → x.val i < y.val j) := by
  simp [InterlacesSame]

theorem interlacesUp_iff_mem_piFinset (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x : LinkIntertwining.NatOrdered (n + 1)) (y : LinkIntertwining.NatOrdered n) :
    InterlacesUp (sourceOrdered R hL y) (sourceOrdered R hL x) ↔
      y.val ∈ Fintype.piFinset (fun i : Fin n => Finset.Ico (x.val i.castSucc) (x.val i.succ)) := by
  rw [interlacesUp_iff]
  simp

                                                                          
                                                                          
                                  
theorem interlacesSame_iff_mem_piFinset (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (x y : LinkIntertwining.NatOrdered (n + 1)) :
    InterlacesSame (sourceOrdered R hL y) (sourceOrdered R hL x) ↔
      y.val ∈ Fintype.piFinset (fun i : Fin (n + 1) =>
        Finset.Ico ((Fin.cons (α := fun _ => ℕ) 0 (fun j : Fin n => x.val j.castSucc + 1)) i)
          (x.val i + 1)) := by
  rw [interlacesSame_iff]
  simp only [Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · intro h i
    refine ⟨?_, by have := h.1 i; omega⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have hj := h.2 j.castSucc j.succ (by simp)
      simp only [Fin.cons_succ]
      omega
  · intro h
    refine ⟨fun i => by have := (h i).2; omega, ?_⟩
    intro i j hij
    have hj : j ≠ 0 := by intro hj; rw [hj] at hij; simp at hij
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    have hi : i = k.castSucc := Fin.ext (by simpa using hij)
    subst i
    have hk := (h k.succ).1
    simp only [Fin.cons_succ] at hk
    omega

@[simp] theorem weight_sourceOrdered (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (y : LinkIntertwining.NatOrdered n) (i : Fin n) :
    weight R ((sourceOrdered R hL y).val i).val = weight R (y.val i : ℤ) := rfl

@[simp] theorem dualWeight_sourceOrdered (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (y : LinkIntertwining.NatOrdered n) (i : Fin n) :
    dualWeight R ((sourceOrdered R hL y).val i).val = dualWeight R (y.val i : ℤ) := rfl

theorem linkUp_sourceOrdered (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x : LinkIntertwining.NatOrdered (n + 1)) (y : LinkIntertwining.NatOrdered n) :
    linkUp R (sourceOrdered R hL x) (sourceOrdered R hL y) =
      if ∀ i : Fin n, x.val i.castSucc ≤ y.val i ∧ y.val i < x.val i.succ
      then ∏ i, dualWeight R (y.val i : ℤ) else 0 := by
  simp only [linkUp, interlacesUp_iff, dualWeight_sourceOrdered]

theorem linkSame_sourceOrdered (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x y : LinkIntertwining.NatOrdered n) :
    linkSame R (sourceOrdered R hL x) (sourceOrdered R hL y) =
      if (∀ i : Fin n, y.val i ≤ x.val i) ∧
        (∀ i j : Fin n, i.val + 1 = j.val → x.val i < y.val j)
      then ∏ i, weight R (y.val i : ℤ) else 0 := by
  simp only [linkSame, interlacesSame_iff, weight_sourceOrdered]

theorem linkUp_sourceOrdered_piFinset (R : Rates) (hL : R.lattice = .halfLine) {n : ℕ}
    (x : LinkIntertwining.NatOrdered (n + 1)) (y : LinkIntertwining.NatOrdered n) :
    linkUp R (sourceOrdered R hL x) (sourceOrdered R hL y) =
      if y.val ∈ Fintype.piFinset (fun i : Fin n =>
        Finset.Ico (x.val i.castSucc) (x.val i.succ))
      then ∏ i, dualWeight R (y.val i : ℤ) else 0 := by
  simp only [linkUp, interlacesUp_iff_mem_piFinset, dualWeight_sourceOrdered]

theorem linkSame_sourceOrdered_piFinset (R : Rates) (hL : R.lattice = .halfLine)
    {n : ℕ} (x y : LinkIntertwining.NatOrdered (n + 1)) :
    linkSame R (sourceOrdered R hL x) (sourceOrdered R hL y) =
      if y.val ∈ Fintype.piFinset (fun i : Fin (n + 1) =>
        Finset.Ico ((Fin.cons (α := fun _ => ℕ) 0 (fun j : Fin n => x.val j.castSucc + 1)) i)
          (x.val i + 1))
      then ∏ i, weight R (y.val i : ℤ) else 0 := by
  simp only [linkSame, interlacesSame_iff_mem_piFinset, weight_sourceOrdered]

/-- If every row in a finite family is strict, summing over strict natural
rows with that support is the literal unrestricted finite-family sum. -/
theorem tsum_ordered_eq_sum {n : ℕ} (s : Finset (Fin n → ℕ))
    (hs : ∀ z ∈ s, StrictMono z) (f : (Fin n → ℕ) → ℝ) :
    (∑' z : LinkIntertwining.NatOrdered n, if z.val ∈ s then f z.val else 0) =
      ∑ z ∈ s, f z := by
  have hsupport : Function.support (fun z : Fin n → ℕ => if z ∈ s then f z else 0) ⊆
      Set.range (@Subtype.val (Fin n → ℕ) StrictMono) := by
    intro z hz
    by_cases hm : z ∈ s
    · exact ⟨⟨z, hs z hm⟩, rfl⟩
    · simp only [Function.mem_support, ite_eq_right hm, ne_eq, not_true_eq_false] at hz
  rw [(@Subtype.val_injective (Fin n → ℕ) StrictMono).tsum_eq hsupport]
  rw [tsum_eq_sum (s := s) (fun z hz => by simp [hz])]
  exact Finset.sum_congr rfl (fun z hz => by simp [hz])

theorem sourceOrdered_eq_bounded (E : BoundedPaths.Environment) {n : ℕ}
    (z : LinkIntertwining.NatOrdered n) :
    sourceOrdered E.rates E.halfLine z = LinkIntertwining.sourceOrdered E z := rfl

theorem sourceOrderedEquiv_eq_bounded (E : BoundedPaths.Environment) (n : ℕ) :
    sourceOrderedEquiv E.rates E.halfLine n = LinkIntertwining.sourceOrderedEquiv E n := by
  apply Equiv.ext
  intro z
  rfl

#print axioms sourceOrderedEquiv
#print axioms interlacesUp_iff_mem_piFinset
#print axioms interlacesSame_iff_mem_piFinset
#print axioms linkUp_sourceOrdered
#print axioms linkSame_sourceOrdered
#print axioms tsum_ordered_eq_sum

end KM.HalfLineChambers
