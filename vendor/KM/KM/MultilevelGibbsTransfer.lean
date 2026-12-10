module

public import KM.MultilevelGibbsGenerator
public import KM.GeneratorIntertwining
public import KM.TwoRowGibbsGenerator
public import KM.TwoRowGibbsEvolution
public import KM.GibbsPoissonTransfer
public import KM.GibbsDeterminantalDensity

/-! Actual finite Gibbs fibres, finite support and the all-depth alternating
link transfer. The fibre masses are actual h-weighted conditional Gibbs PMFs;
the local repair and raw-link generator identities are supplied by checked
core-clock and one-particle calculations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.MultilevelGibbsTransfer
open GibbsState BoundedAlternating
open MultilevelGibbsGenerator HalfLineChambers GeneratorIntertwining GibbsEvolution

theorem adjacent_lower_bound {l B : ℕ} (hl : 0 < l) (lower upper : ℕ → ℕ)
    (ha : Adjacent l lower upper) (hb : ∀ i, i < rowSize l → upper i ≤ B) :
    ∀ i, i < rowSize (l - 1) → lower i ≤ B := by
  intro i hi
  unfold Adjacent at ha
  by_cases hp : l % 2 = 1
  · simp only [hp, ite_true] at ha
    have hir : i < rowSize l := by unfold rowSize at *; omega
    exact (ha i hir).1.trans (hb i hir)
  · simp only [hp, ite_false] at ha
    have hir : i + 1 < rowSize l := by unfold rowSize at *; omega
    exact (ha i hi).2.le.trans (hb (i + 1) hir)

theorem entry_le_of_top_bound {d B : ℕ} (hd : 0 < d) (a : State d) (ha : Admissible a)
    (hb : ∀ i, i < rowSize (d - 1) → entry a (d - 1) i ≤ B) :
    ∀ l, l < d → ∀ i, i < rowSize l → entry a l i ≤ B := by
  have h (k : ℕ) : ∀ l, l + k + 1 = d →
      ∀ i, i < rowSize l → entry a l i ≤ B := by
    induction k with
    | zero =>
      intro l hl i hi
      have he : l = d - 1 := by omega
      simpa only [he] using hb i (by simpa only [he] using hi)
    | succ k ih =>
      intro l hl
      have hlpos : 0 < l + 1 := by omega
      have hlt : l + 1 < d := by omega
      have hu := ih (l + 1) (by omega)
      have hh := adjacent_lower_bound hlpos (entry a l) (entry a (l + 1))
        (by simpa only [Nat.add_sub_cancel] using ha.2.2 (l + 1) hlpos hlt) hu
      simpa only [Nat.add_sub_cancel] using hh
  intro l hl
  exact h (d - l - 1) l (by omega)

theorem bounded_states_finite (d B : ℕ) : {a : State d | ∀ l i, a l i ≤ B}.Finite := by
  have hr := Set.Finite.pi (fun _ : Fin d => Set.finite_Iic B)
  have hs := Set.Finite.pi (fun _ : Fin d => hr)
  convert hs using 1
  ext a
  simp
  rfl

theorem admissible_top_fibre_finite {d : ℕ} (hd : 0 < d)
    (x : Fin (rowSize (d - 1)) → ℕ) :
    {a : State d | Admissible a ∧ entry a (d - 1) = paddedRow x}.Finite := by
  let B := Finset.univ.sup x
  apply (bounded_states_finite d B).subset
  intro a ha l i
  by_cases hi : i.val < rowSize l.val
  · have hb : ∀ j, j < rowSize (d - 1) → entry a (d - 1) j ≤ B := by
      intro j hj
      rw [ha.2]
      rw [show paddedRow x j = x ⟨j, hj⟩ by simp [paddedRow, hj]]
      exact Finset.le_sup (Finset.mem_univ (⟨j, hj⟩ : Fin (rowSize (d - 1))))
    have he := entry_le_of_top_bound hd a ha.1 hb l.val l.isLt i.val hi
    simpa only [entry, dite_eq_left l.isLt, dite_eq_left i.isLt] using he
  · rw [ha.1.1 l i (by omega)]
    exact Nat.zero_le _
open GibbsTower GibbsDeterminantalDensity

def originalRawFibre {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (x : Chamber R.lattice (n + 1)) (a : State (2 * n + 1)) : ℝ :=
  RecursiveHarmonic.original R hL n x *
    (originalStateLaw hR hL n (PMF.pure x) a).toReal

def dualRawFibre {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (n : ℕ) (x : Chamber R.lattice (n + 1)) (a : State (2 * n + 2)) : ℝ :=
  RecursiveHarmonic.dual R hL n x *
    (dualStateLaw hR hL n (PMF.pure x) a).toReal

theorem originalRawFibre_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (p : OriginalTower R n) :
    originalRawFibre hR hL n x (originalState R hL n p) =
      if originalTop R n p = x then originalRawWeight R n p else 0 := by
  rw [originalRawFibre, originalStateLaw_apply, originalWeight_eq hR hL]
  by_cases hx : originalTop R n p = x
  · simp only [hx, PMF.pure_apply, ite_true, one_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (originalRawWeight_nonneg hR n p)
      ((RecursiveHarmonic.positive hR hL n).1 x).le)]
    exact mul_div_cancel₀ _ ((RecursiveHarmonic.positive hR hL n).1 x).ne'
  · simp [hx, PMF.pure_apply]

theorem dualRawFibre_apply {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (p : DualTower R n) :
    dualRawFibre hR hL n x (dualState R hL n p) =
      if dualTop R n p = x then dualRawWeight R n p else 0 := by
  rw [dualRawFibre, dualStateLaw_apply, dualWeight_eq hR hL]
  by_cases hx : dualTop R n p = x
  · simp only [hx, PMF.pure_apply, ite_true, one_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (dualRawWeight_nonneg hR n p)
      ((RecursiveHarmonic.positive hR hL n).2 x).le)]
    exact mul_div_cancel₀ _ ((RecursiveHarmonic.positive hR hL n).2 x).ne'
  · simp [hx, PMF.pure_apply]

theorem originalRawFibre_support {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (a : State (2 * n + 1)) (h : originalRawFibre hR hL n x a ≠ 0) :
    Admissible a ∧ entry a (2 * n) = chamberEntry x := by
  have hm : originalStateLaw hR hL n (PMF.pure x) a ≠ 0 := by
    intro hz
    exact h (by simp [originalRawFibre, hz])
  have ha := originalStateLaw_support_admissible hR hL n (PMF.pure x) a
    ((PMF.mem_support_iff _ _).mpr hm)
  let p := originalOfAdmissible R hL n a ha
  have hp : originalState R hL n p = a := originalState_originalOfAdmissible R hL n a ha
  have htop : originalTop R n p = x := by
    by_contra hn
    have hz := originalRawFibre_apply hR hL n x p
    rw [hp, ite_eq_right hn] at hz
    exact h hz
  refine ⟨ha, ?_⟩
  rw [← hp, originalState_top, htop]

theorem dualRawFibre_support {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (a : State (2 * n + 2)) (h : dualRawFibre hR hL n x a ≠ 0) :
    Admissible a ∧ entry a (2 * n + 1) = chamberEntry x := by
  have hm : dualStateLaw hR hL n (PMF.pure x) a ≠ 0 := by
    intro hz
    exact h (by simp [dualRawFibre, hz])
  have ha := dualStateLaw_support_admissible hR hL n (PMF.pure x) a
    ((PMF.mem_support_iff _ _).mpr hm)
  let p := dualOfAdmissible R hL n a ha
  have hp : dualState R hL n p = a := dualState_dualOfAdmissible R hL n a ha
  have htop : dualTop R n p = x := by
    by_contra hn
    have hz := dualRawFibre_apply hR hL n x p
    rw [hp, ite_eq_right hn] at hz
    exact h hz
  refine ⟨ha, ?_⟩
  rw [← hp, dualState_top, htop]

theorem originalRawFibre_finite_support {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    (Function.support (originalRawFibre hR hL n x)).Finite := by
  let hm : rowSize (2 * n + 1 - 1) = n + 1 := by simp [show 2 * n + 1 - 1 = 2 * n by omega]
  have hf := admissible_top_fibre_finite (d := 2 * n + 1) (by omega) (chamberRow hm x)
  apply hf.subset
  intro a ha
  have hh := originalRawFibre_support hR hL n x a ha
  refine ⟨hh.1, ?_⟩
  rw [padded_chamberRow, show 2 * n + 1 - 1 = 2 * n by omega, hh.2]

theorem dualRawFibre_finite_support {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    (Function.support (dualRawFibre hR hL n x)).Finite := by
  let hm : rowSize (2 * n + 2 - 1) = n + 1 := by simp [show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  have hf := admissible_top_fibre_finite (d := 2 * n + 2) (by omega) (chamberRow hm x)
  apply hf.subset
  intro a ha
  have hh := dualRawFibre_support hR hL n x a ha
  refine ⟨hh.1, ?_⟩
  rw [padded_chamberRow, show 2 * n + 2 - 1 = 2 * n + 1 by omega, hh.2]

theorem dualRawFibre_stack_encoded {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x y : Chamber R.lattice (n + 1))
    (p : OriginalTower R n) :
    dualRawFibre hR hL n x
      (stack (originalState R hL n p) (chamberRow (rowSize_odd n) y)) =
      if y = x then linkSame R y (originalTop R n p) *
        originalRawFibre hR hL n (originalTop R n p) (originalState R hL n p) else 0 := by
  change dualRawFibre hR hL n x (dualState R hL n (p, y)) = _
  rw [dualRawFibre_apply, originalRawFibre_apply]
  simp [dualTop, dualRawWeight]

theorem originalRawFibre_stack_encoded {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x y : Chamber R.lattice (n + 2))
    (p : DualTower R n) :
    originalRawFibre hR hL (n + 1) x
      (stack (dualState R hL n p) (chamberRow (rowSize_even (n + 1)) y)) =
      if y = x then linkUp R y (dualTop R n p) *
        dualRawFibre hR hL n (dualTop R n p) (dualState R hL n p) else 0 := by
  change originalRawFibre hR hL (n + 1) x (originalState R hL (n + 1) (p, y)) = _
  rw [originalRawFibre_apply hR hL (n + 1) x (p, y), dualRawFibre_apply]
  simp [originalTop, dualTop, originalRawWeight, dualRawWeight]

theorem pmf_real_hasSum {α : Type*} (p : PMF α) : HasSum (fun a => (p a).toReal) 1 := by
  have hs := ENNReal.hasSum_toReal (show (∑' a, p a) ≠ ⊤ by rw [p.tsum_coe]; simp)
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at hs
  exact hs

theorem originalRawFibre_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    HasSum (originalRawFibre hR hL n x) (RecursiveHarmonic.original R hL n x) := by
  unfold originalRawFibre
  convert (pmf_real_hasSum (originalStateLaw hR hL n (PMF.pure x))).mul_left
    (RecursiveHarmonic.original R hL n x) using 1
  simp

theorem dualRawFibre_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    HasSum (dualRawFibre hR hL n x) (RecursiveHarmonic.dual R hL n x) := by
  unfold dualRawFibre
  convert (pmf_real_hasSum (dualStateLaw hR hL n (PMF.pure x))).mul_left
    (RecursiveHarmonic.dual R hL n x) using 1
  simp

theorem originalRawFibre_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (a : State (2 * n + 1)) : 0 ≤ originalRawFibre hR hL n x a :=
  mul_nonneg ((RecursiveHarmonic.positive hR hL n).1 x).le ENNReal.toReal_nonneg

theorem dualRawFibre_nonneg {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (a : State (2 * n + 2)) : 0 ≤ dualRawFibre hR hL n x a :=
  mul_nonneg ((RecursiveHarmonic.positive hR hL n).2 x).le ENNReal.toReal_nonneg

theorem ofReal_originalRawFibre {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (a : State (2 * n + 1)) :
    ENNReal.ofReal (originalRawFibre hR hL n x a) =
      ENNReal.ofReal (RecursiveHarmonic.original R hL n x) *
        originalStateLaw hR hL n (PMF.pure x) a := by
  rw [originalRawFibre, ENNReal.ofReal_mul ((RecursiveHarmonic.positive hR hL n).1 x).le,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

theorem ofReal_dualRawFibre {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (a : State (2 * n + 2)) :
    ENNReal.ofReal (dualRawFibre hR hL n x a) =
      ENNReal.ofReal (RecursiveHarmonic.dual R hL n x) *
        dualStateLaw hR hL n (PMF.pure x) a := by
  rw [dualRawFibre, ENNReal.ofReal_mul ((RecursiveHarmonic.positive hR hL n).2 x).le,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

theorem summable_of_support_finite {α : Type*} (f : α → ℝ) (hf : (Function.support f).Finite) :
    Summable f := by
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro a ha
  by_contra hn
  exact ha (hf.mem_toFinset.mpr hn)

theorem finite_link_fibre_product {α β : Type*} (L : β → ℝ) (F : β → α → ℝ) (g : α → ℝ)
    (hL : (Function.support L).Finite) (hF : ∀ y, (Function.support (F y)).Finite) :
    (Function.support (fun p : β × α => L p.1 * F p.1 p.2 * g p.2)).Finite := by
  have hs := hL.biUnion (fun y hy => (hF y).image (fun a => (y, a)))
  apply hs.subset
  rintro ⟨y, a⟩ hp
  have hl : L y ≠ 0 := by intro he; simp [he] at hp
  have hf : F y a ≠ 0 := by intro he; simp [he] at hp
  exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hl, ⟨a, hf, rfl⟩⟩⟩

theorem link_fibre_tsum_comm {α β : Type*} (L : β → ℝ) (F : β → α → ℝ) (g : α → ℝ)
    (hL : (Function.support L).Finite) (hF : ∀ y, (Function.support (F y)).Finite) :
    (∑' a, (∑' y, L y * F y a) * g a) = ∑' y, L y * (∑' a, F y a * g a) := by
  have hs := summable_of_support_finite _ (finite_link_fibre_product L F g hL hF)
  simp_rw [← tsum_mul_right]
  rw [hs.tsum_comm]
  simp_rw [mul_assoc, tsum_mul_left]

theorem dualRawFibre_stack_convolution {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (a : State (2 * n + 1)) :
    dualRawFibre hR hL n x (stack a (chamberRow (rowSize_odd n) x)) =
      ∑' y : Chamber R.lattice (n + 1), linkSame R x y * originalRawFibre hR hL n y a := by
  by_cases ha : Admissible a
  · let p := originalOfAdmissible R hL n a ha
    have hp : originalState R hL n p = a := originalState_originalOfAdmissible R hL n a ha
    rw [← hp]
    change dualRawFibre hR hL n x (dualState R hL n (p, x)) = _
    rw [dualRawFibre_apply]
    simp only [dualTop, ite_true, dualRawWeight]
    simp_rw [originalRawFibre_apply, mul_ite, mul_zero]
    simp
  · have hnew : dualRawFibre hR hL n x (stack a (chamberRow (rowSize_odd n) x)) = 0 := by
      by_contra hn
      exact ha (stack_prefix_admissible _ _ (dualRawFibre_support hR hL n x _ hn).1)
    have hlow : ∀ y, originalRawFibre hR hL n y a = 0 := by
      intro y
      by_contra hn
      exact ha (originalRawFibre_support hR hL n y a hn).1
    simp [hnew, hlow]

theorem originalRawFibre_stack_convolution {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 2))
    (a : State (2 * n + 2)) :
    originalRawFibre hR hL (n + 1) x (stack a (chamberRow (rowSize_even (n + 1)) x)) =
      ∑' y : Chamber R.lattice (n + 1), linkUp R x y * dualRawFibre hR hL n y a := by
  by_cases ha : Admissible a
  · let p := dualOfAdmissible R hL n a ha
    have hp : dualState R hL n p = a := dualState_dualOfAdmissible R hL n a ha
    rw [← hp]
    change originalRawFibre hR hL (n + 1) x (originalState R hL (n + 1) (p, x)) = _
    rw [originalRawFibre_apply hR hL (n + 1) x (p, x)]
    rw [show originalTop R (n + 1) (p, x) = x from rfl]
    simp only [↓reduceIte]
    change linkUp R x (dualTop R n p) * dualRawWeight R n p = _
    simp_rw [dualRawFibre_apply, mul_ite, mul_zero]
    simp
  · have hnew : originalRawFibre hR hL (n + 1) x
        (stack a (chamberRow (rowSize_even (n + 1)) x)) = 0 := by
      by_contra hn
      exact ha (stack_prefix_admissible _ _ (originalRawFibre_support hR hL (n + 1) x _ hn).1)
    have hlow : ∀ y, dualRawFibre hR hL n y a = 0 := by
      intro y
      by_contra hn
      exact ha (dualRawFibre_support hR hL n y a hn).1
    simp [hnew, hlow]


theorem source_delta_nat (E : BoundedPaths.Environment) {m : ℕ}
    (x : LinkIntertwining.NatOrdered m) (z : Chamber E.rates.lattice m) :
    DetStructures.delta (sourceOrdered E.rates E.halfLine x) z =
      DetStructures.delta x.val (toNatOrdered E.rates E.halfLine z).val := by
  have he : sourceOrdered E.rates E.halfLine x = z ↔ x = toNatOrdered E.rates E.halfLine z := by
    rw [← sourceOrdered_toNatOrdered E.rates E.halfLine z]
    exact (sourceOrderedEquiv E.rates E.halfLine m).injective.eq_iff
  have he' : x = toNatOrdered E.rates E.halfLine z ↔ x.val = (toNatOrdered E.rates E.halfLine z).val :=
    Subtype.ext_iff
  simp only [DetStructures.delta, he, he']
  split_ifs <;> rfl

theorem source_generator_boundary_selection (E : BoundedPaths.Environment) {d : ℕ}
    (hd : 0 < d) (a : State d) (ha : Admissible a)
    (x z : Chamber E.rates.lattice (rowSize d)) :
    chamberGenerator E (Level.ofHeight d).isDual
        (fun y => legalIndicator a (toNatOrdered E.rates E.halfLine y).val) x *
          DetStructures.delta (repairTop a (toNatOrdered E.rates E.halfLine x).val)
            (toNatOrdered E.rates E.halfLine z).val +
      legalIndicator a (toNatOrdered E.rates E.halfLine x).val *
        upperGenerator E.rates a (toNatOrdered E.rates E.halfLine x).val
          (toNatOrdered E.rates E.halfLine z).val =
      rawGenerator E (Level.ofHeight d).isDual x z *
        legalIndicator a (toNatOrdered E.rates E.halfLine z).val := by
  simp only [rawGenerator, chamberGenerator, toNatOrdered_sourceOrdered, source_delta_nat]
  exact killed_generator_boundary_selection E.rates hd a ha _ _

theorem adjacent_same_source {R : Rates} (hL : R.lattice = .halfLine) {d : ℕ}
    (hp : d % 2 = 1) (lower upper : Chamber R.lattice (rowSize d)) :
    Adjacent d (GibbsState.chamberEntry lower) (GibbsState.chamberEntry upper) ↔
      InterlacesSame lower upper := by
  simp only [Adjacent, hp, ite_true]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      exact (GibbsState.natCoord_le_iff hL _ _).mp (by
        simpa only [GibbsState.chamberEntry_apply] using (h i.val i.isLt).1)
    · intro i j hij
      have hn : i.val + 1 < rowSize d := by omega
      have hh := (h i.val i.isLt).2 hn
      rw [hij] at hh
      exact (GibbsState.natCoord_lt_iff hL _ _).mp (by
        simpa only [GibbsState.chamberEntry_apply] using hh)
  · intro h i hi
    refine ⟨?_, ?_⟩
    · have hh := (GibbsState.natCoord_le_iff hL _ _).mpr (h.1 ⟨i, hi⟩)
      simpa [GibbsState.chamberEntry, GibbsState.paddedRow, hi] using hh
    · intro hj
      have hh := (GibbsState.natCoord_lt_iff hL _ _).mpr (h.2 ⟨i, hi⟩ ⟨i + 1, hj⟩ rfl)
      simpa [GibbsState.chamberEntry, GibbsState.paddedRow, hi, hj] using hh

theorem same_link_indicator_source (E : BoundedPaths.Environment) {d : ℕ}
    (hp : d % 2 = 1) (a : State d) (lower upper : Chamber E.rates.lattice (rowSize d))
    (htop : entry a (d - 1) = GibbsState.chamberEntry lower) :
    linkSame E.rates upper lower = (∏ i, weight E.rates (lower.val i).val) *
      legalIndicator a (toNatOrdered E.rates E.halfLine upper).val := by
  unfold legalIndicator
  change linkSame E.rates upper lower = _ *
    (if Adjacent d (entry a (d - 1)) (GibbsState.chamberEntry upper) then 1 else 0)
  rw [htop, adjacent_same_source E.halfLine hp]
  simp [linkSame]

theorem generator_const_mul (R : Rates) (dual : Bool) {m : ℕ}
    (c : ℝ) (f : (Fin m → ℕ) → ℝ) (x : Fin m → ℕ) :
    PolynomialEigenfunction.generator R dual (fun y => c * f y) x =
      c * PolynomialEigenfunction.generator R dual f x := by
  unfold PolynomialEigenfunction.generator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i = 0 <;> simp only [hx, ite_true, ite_false] <;> ring

theorem chamberGenerator_const_mul (E : BoundedPaths.Environment) (dual : Bool) {m : ℕ}
    (c : ℝ) (f : Chamber E.rates.lattice m → ℝ) (x : Chamber E.rates.lattice m) :
    chamberGenerator E dual (fun y => c * f y) x = c * chamberGenerator E dual f x := by
  have he : PolynomialEigenfunction.chamberExtension
      (fun ν => c * f (sourceOrdered E.rates E.halfLine ν)) =
      fun y => c * PolynomialEigenfunction.chamberExtension
        (fun ν => f (sourceOrdered E.rates E.halfLine ν)) y := by
    funext y
    simp only [PolynomialEigenfunction.chamberExtension]
    split_ifs <;> simp
  simp only [chamberGenerator, PolynomialEigenfunction.killedGenerator, he,
    generator_const_mul]

theorem same_weighted_boundary_selection (E : BoundedPaths.Environment) {d : ℕ}
    (hd : 0 < d) (hp : d % 2 = 1) (a : State d) (ha : Admissible a)
    (lower x z : Chamber E.rates.lattice (rowSize d))
    (htop : entry a (d - 1) = GibbsState.chamberEntry lower) :
    chamberGenerator E true (fun y => linkSame E.rates y lower) x *
        DetStructures.delta (repairTop a (toNatOrdered E.rates E.halfLine x).val)
          (toNatOrdered E.rates E.halfLine z).val +
      linkSame E.rates x lower *
        upperGenerator E.rates a (toNatOrdered E.rates E.halfLine x).val
          (toNatOrdered E.rates E.halfLine z).val =
      rawGenerator E true x z * linkSame E.rates z lower := by
  have h := source_generator_boundary_selection E hd a ha x z
  have hp' : (Level.ofHeight d).isDual = true := by
    simp [Level.ofHeight, show d % 2 ≠ 0 by omega, Level.isDual]
  rw [hp'] at h
  simp_rw [same_link_indicator_source E hp a lower _ htop]
  rw [chamberGenerator_const_mul]
  nlinarith only [congrArg (fun r : ℝ => (∏ i, weight E.rates (lower.val i).val) * r) h]

def chamberCast {L : Lattice} {m n : ℕ} (h : m = n) : Chamber L m ≃ Chamber L n :=
  Equiv.cast (congrArg (Chamber L) h)

@[simp] theorem chamberEntry_cast {R : Rates} {m n : ℕ} (h : m = n)
    (x : Chamber R.lattice m) : GibbsState.chamberEntry (chamberCast h x) = GibbsState.chamberEntry x := by
  cases h
  rfl

theorem chamberGenerator_cast (E : BoundedPaths.Environment) (dual : Bool) {m n : ℕ}
    (h : m = n) (f : Chamber E.rates.lattice n → ℝ) (x : Chamber E.rates.lattice m) :
    chamberGenerator E dual f (chamberCast h x) =
      chamberGenerator E dual (fun y => f (chamberCast h y)) x := by
  cases h
  rfl

theorem rawGenerator_cast (E : BoundedPaths.Environment) (dual : Bool) {m n : ℕ}
    (h : m = n) (x z : Chamber E.rates.lattice m) :
    rawGenerator E dual (chamberCast h x) (chamberCast h z) = rawGenerator E dual x z := by
  cases h
  rfl

theorem adjacent_up_source {R : Rates} (hL : R.lattice = .halfLine) {d : ℕ}
    (hp : d % 2 ≠ 1) (lower : Chamber R.lattice (rowSize (d - 1)))
    (upper : Chamber R.lattice (rowSize (d - 1) + 1)) :
    Adjacent d (GibbsState.chamberEntry lower) (GibbsState.chamberEntry upper) ↔
      InterlacesUp lower upper := by
  simp only [Adjacent, hp, ite_false]
  constructor
  · intro h i
    have hh := h i.val i.isLt
    constructor
    · apply (GibbsState.natCoord_le_iff hL _ _).mp
      rw [← GibbsState.chamberEntry_apply upper i.castSucc,
        ← GibbsState.chamberEntry_apply lower i]
      exact hh.1
    · apply (GibbsState.natCoord_lt_iff hL _ _).mp
      rw [← GibbsState.chamberEntry_apply lower i, ← GibbsState.chamberEntry_apply upper i.succ]
      exact hh.2
  · intro h i hi
    have hh := h ⟨i, hi⟩
    constructor
    · have he := (GibbsState.natCoord_le_iff hL _ _).mpr hh.1
      simpa [GibbsState.chamberEntry, GibbsState.paddedRow, hi,
        show i < rowSize (d - 1) + 1 by omega] using he
    · have he := (GibbsState.natCoord_lt_iff hL _ _).mpr hh.2
      simpa [GibbsState.chamberEntry, GibbsState.paddedRow, hi,
        show i + 1 < rowSize (d - 1) + 1 by omega] using he

theorem up_link_indicator_source (E : BoundedPaths.Environment) {d : ℕ}
    (hp : d % 2 ≠ 1) (hsize : rowSize d = rowSize (d - 1) + 1) (a : State d)
    (lower : Chamber E.rates.lattice (rowSize (d - 1)))
    (upper : Chamber E.rates.lattice (rowSize d))
    (htop : entry a (d - 1) = GibbsState.chamberEntry lower) :
    linkUp E.rates (chamberCast hsize upper) lower =
      (∏ i, dualWeight E.rates (lower.val i).val) *
        legalIndicator a (toNatOrdered E.rates E.halfLine upper).val := by
  unfold legalIndicator
  change linkUp E.rates (chamberCast hsize upper) lower = _ *
    (if Adjacent d (entry a (d - 1)) (GibbsState.chamberEntry upper) then 1 else 0)
  rw [htop, ← chamberEntry_cast hsize upper, adjacent_up_source E.halfLine hp]
  simp [linkUp]

theorem up_weighted_boundary_selection (E : BoundedPaths.Environment) {d : ℕ}
    (hd : 0 < d) (hp : d % 2 ≠ 1) (a : State d) (ha : Admissible a)
    (lower : Chamber E.rates.lattice (rowSize (d - 1)))
    (x z : Chamber E.rates.lattice (rowSize d))
    (htop : entry a (d - 1) = GibbsState.chamberEntry lower) :
    let hsize : rowSize d = rowSize (d - 1) + 1 := by unfold rowSize; omega
    chamberGenerator E false (fun y => linkUp E.rates (chamberCast hsize y) lower) x *
        DetStructures.delta (repairTop a (toNatOrdered E.rates E.halfLine x).val)
          (toNatOrdered E.rates E.halfLine z).val +
      linkUp E.rates (chamberCast hsize x) lower *
        upperGenerator E.rates a (toNatOrdered E.rates E.halfLine x).val
          (toNatOrdered E.rates E.halfLine z).val =
      rawGenerator E false x z * linkUp E.rates (chamberCast hsize z) lower := by
  dsimp only
  have h := source_generator_boundary_selection E hd a ha x z
  have hp' : (Level.ofHeight d).isDual = false := by
    simp [Level.ofHeight, show d % 2 = 0 by omega, Level.isDual]
  rw [hp'] at h
  simp_rw [up_link_indicator_source E hp _ a lower _ htop]
  rw [chamberGenerator_const_mul]
  nlinarith only [congrArg (fun r : ℝ => (∏ i, dualWeight E.rates (lower.val i).val) * r) h]


/-- Finite-support algebra for one actual level of the Gibbs induction.
The prefix generator identity is the ordinary induction hypothesis. -/
theorem fibre_generator_lift {α β : Type*} (L : β → ℝ) (F : β → α → ℝ)
    (A : α → α → ℝ) (Q : β → β → ℝ) (b : α) (z : β) (W D : ℝ) (B : α → ℝ)
    (hL : (Function.support L).Finite) (hF : ∀ y, (Function.support (F y)).Finite)
    (hvalue : ∀ y, F y b = if y = z then W else 0)
    (hgen : ∀ y, (∑' a, F y a * A a b) = Q y z * W) :
    (∑' a, (∑' y, L y * F y a) * (A a b * D + DetStructures.delta a b * B a)) =
      ((∑' y, L y * Q y z) * D + L z * B b) * W := by
  let H : α → ℝ := fun a => ∑' y, L y * F y a
  have hH : (Function.support H).Finite := by
    have hs := hL.biUnion (fun y hy => hF y)
    apply hs.subset
    intro a ha
    by_contra hn
    have hz : ∀ y, L y * F y a = 0 := by
      intro y
      by_cases hy : L y = 0
      · simp [hy]
      · have hf : F y a = 0 := by
          by_contra hfa
          exact hn (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hfa⟩⟩)
        simp [hf]
    exact ha (by simp [H, hz])
  have hs (g : α → ℝ) : Summable (fun a => H a * g a) := by
    apply summable_of_support_finite
    exact hH.subset (by intro a ha; by_contra hn; simp only [Function.mem_support] at *; simp [hn] at ha)
  have hleft : (∑' a, H a * (A a b * D + DetStructures.delta a b * B a)) =
      (∑' a, H a * A a b) * D + H b * B b := by
    simp_rw [mul_add]
    rw [Summable.tsum_add (hs _) (hs _)]
    congr 1
    · simp_rw [← mul_assoc, tsum_mul_right]
    · rw [tsum_eq_single b]
      · simp [DetStructures.delta]
      · intro a ha
        simp [DetStructures.delta, ha]
  change (∑' a, H a * (A a b * D + DetStructures.delta a b * B a)) = _
  rw [hleft]
  have hvalue' : H b = L z * W := by
    simp only [H, hvalue, mul_ite, mul_zero]
    simp
  have hgen' : (∑' a, H a * A a b) = (∑' y, L y * Q y z) * W := by
    rw [show (∑' a, H a * A a b) = ∑' y, L y * (∑' a, F y a * A a b) from
      link_fibre_tsum_comm L F (fun a => A a b) hL hF]
    simp only [hgen, ← mul_assoc, tsum_mul_right]
  rw [hvalue', hgen']
  ring

theorem stack_of_fixed_top {d : ℕ} (a : State (d + 1)) (ha : Admissible a)
    (x : Fin (rowSize d) → ℕ) (htop : entry a d = paddedRow x) : stack (dropTop a) x = a := by
  have hx : topRow a = x := by
    funext i
    exact (congrFun htop i.val).trans (paddedRow_apply x i)
  rw [← hx, stack_dropTop_topRow a ha]

theorem tsum_fixed_stack {d : ℕ} (w g : State (d + 1) → ℝ) (x : Fin (rowSize d) → ℕ)
    (hw : ∀ a, w a ≠ 0 → ∃ b, stack b x = a) :
    (∑' a, w a * g a) = ∑' b : State d, w (stack b x) * g (stack b x) := by
  have hinj : Function.Injective (fun b : State d => stack b x) := by
    intro a b he
    simpa only [dropTop_stack] using congrArg dropTop he
  symm
  apply hinj.tsum_eq (f := fun a => w a * g a)
  intro a ha
  have hn : w a ≠ 0 := by intro hz; simp [hz] at ha
  exact hw a hn

theorem dualRawFibre_tsum_stack {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1))
    (g : State (2 * n + 2) → ℝ) :
    (∑' a, dualRawFibre hR hL n x a * g a) =
      ∑' b : State (2 * n + 1),
        (∑' y, linkSame R x y * originalRawFibre hR hL n y b) *
          g (stack b (chamberRow (rowSize_odd n) x)) := by
  rw [tsum_fixed_stack _ _ (chamberRow (rowSize_odd n) x) (by
    intro a ha
    have hs := dualRawFibre_support hR hL n x a ha
    exact ⟨dropTop a, stack_of_fixed_top a hs.1 _
      (hs.2.trans (padded_chamberRow (rowSize_odd n) x).symm)⟩)]
  simp only [dualRawFibre_stack_convolution]

theorem originalRawFibre_tsum_stack {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 2))
    (g : State (2 * (n + 1) + 1) → ℝ) :
    (∑' a, originalRawFibre hR hL (n + 1) x a * g a) =
      ∑' b : State (2 * n + 2),
        (∑' y, linkUp R x y * dualRawFibre hR hL n y b) *
          g (stack b (chamberRow (rowSize_even (n + 1)) x)) := by
  rw [tsum_fixed_stack _ _ (chamberRow (rowSize_even (n + 1)) x) (by
    intro a ha
    have hs := originalRawFibre_support hR hL (n + 1) x a ha
    exact ⟨dropTop a, stack_of_fixed_top a hs.1 _
      (hs.2.trans (padded_chamberRow (rowSize_even (n + 1)) x).symm)⟩)]
  simp only [originalRawFibre_stack_convolution]
  rfl

theorem linkSame_cast {R : Rates} {m k : ℕ} (h : m = k)
    (x y : Chamber R.lattice m) : linkSame R (chamberCast h x) (chamberCast h y) = linkSame R x y := by
  cases h
  rfl

theorem linkUp_cast {R : Rates} {m k : ℕ} (h : m = k)
    (x : Chamber R.lattice (m + 1)) (y : Chamber R.lattice m) :
    linkUp R (chamberCast (congrArg (fun j => j + 1) h) x) (chamberCast h y) = linkUp R x y := by
  cases h
  rfl

theorem chamberCast_trans {L : Lattice} {i j k : ℕ} (h : i = j) (h' : j = k)
    (x : Chamber L i) : chamberCast h' (chamberCast h x) = chamberCast (h.trans h') x := by
  cases h
  cases h'
  rfl

theorem toNat_cast_eq_chamberRow (E : BoundedPaths.Environment) {d m : ℕ}
    (hm : rowSize d = m) (x : Chamber E.rates.lattice m) :
    (toNatOrdered E.rates E.halfLine (chamberCast hm.symm x)).val = chamberRow hm x := by
  subst m
  rfl

theorem same_weighted_boundary_exact (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2 * n + 1)) (ha : Admissible a)
    (lower x z : Chamber E.rates.lattice (n + 1))
    (htop : entry a (2 * n) = chamberEntry lower) :
    chamberGenerator E true (fun y => linkSame E.rates y lower) x *
        DetStructures.delta (repairTop a (chamberRow (rowSize_odd n) x))
          (chamberRow (rowSize_odd n) z) +
      linkSame E.rates x lower *
        upperGenerator E.rates a (chamberRow (rowSize_odd n) x) (chamberRow (rowSize_odd n) z) =
      rawGenerator E true x z * linkSame E.rates z lower := by
  have htop' : entry a (2 * n + 1 - 1) =
      chamberEntry (chamberCast (rowSize_odd n).symm lower) := by
    rw [chamberEntry_cast]
    simpa only [show 2 * n + 1 - 1 = 2 * n by omega] using htop
  have h := same_weighted_boundary_selection E (by omega) (by omega) a ha
    (chamberCast (rowSize_odd n).symm lower) (chamberCast (rowSize_odd n).symm x)
      (chamberCast (rowSize_odd n).symm z) htop'
  rw [toNat_cast_eq_chamberRow E (rowSize_odd n) x,
    toNat_cast_eq_chamberRow E (rowSize_odd n) z] at h
  simpa only [chamberGenerator_cast, linkSame_cast, rawGenerator_cast] using h

/-- Fully supplied Same two-level generator intertwining, combining the
actual raw commutation with the checked actual repair/top-clock identity. -/
theorem same_pair_generator (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2 * n + 1)) (ha : Admissible a)
    (lower x z : Chamber E.rates.lattice (n + 1))
    (htop : entry a (2 * n) = chamberEntry lower) :
    (∑' y, linkSame E.rates x y * rawGenerator E false y lower) *
        DetStructures.delta (repairTop a (chamberRow (rowSize_odd n) x))
          (chamberRow (rowSize_odd n) z) +
      linkSame E.rates x lower *
        upperGenerator E.rates a (chamberRow (rowSize_odd n) x) (chamberRow (rowSize_odd n) z) =
      rawGenerator E true x z * linkSame E.rates z lower := by
  rw [GeneratorIntertwining.same_generator E (n + 1)]
  exact same_weighted_boundary_exact E n a ha lower x z htop

theorem linkSame_finite_support {R : Rates} (hL : R.lattice = .halfLine)
    {m : ℕ} (x : Chamber R.lattice m) : (Function.support (linkSame R x)).Finite := by
  apply (RecursiveHarmonic.interlacesSame_finite hL x).subset
  intro y hy
  by_contra hn
  change ¬ InterlacesSame y x at hn
  exact hy (by simp [linkSame, hn])

theorem linkUp_finite_support {R : Rates} (hL : R.lattice = .halfLine)
    {m : ℕ} (x : Chamber R.lattice (m + 1)) : (Function.support (linkUp R x)).Finite := by
  apply (RecursiveHarmonic.interlacesUp_finite hL x).subset
  intro y hy
  by_contra hn
  change ¬ InterlacesUp y x at hn
  exact hy (by simp [linkUp, hn])

/-- Same-row induction step for the actual raw array Gibbs-generator law.
The displayed premise is the prefix induction hypothesis and is supplied
in the simultaneous all-depth induction below. -/
theorem dual_generator_step (E : BoundedPaths.Environment) (n : ℕ)
    (hgen : ∀ (x : Chamber E.rates.lattice (n + 1)) (p : OriginalTower E.rates n),
      OriginalAdmissible E.rates n p →
      (∑' a, originalRawFibre E.positive E.halfLine n x a *
        arrayGenerator E.rates (2 * n + 1) a (originalState E.rates E.halfLine n p)) =
          rawGenerator E false x (originalTop E.rates n p) * originalRawWeight E.rates n p)
    (x z : Chamber E.rates.lattice (n + 1)) (p : OriginalTower E.rates n)
    (hp : OriginalAdmissible E.rates n p) :
    (∑' a, dualRawFibre E.positive E.halfLine n x a *
      arrayGenerator E.rates (2 * n + 2) a (dualState E.rates E.halfLine n (p, z))) =
        rawGenerator E true x z * dualRawWeight E.rates n (p, z) := by
  let b := originalState E.rates E.halfLine n p
  let xr := chamberRow (rowSize_odd n) x
  let zr := chamberRow (rowSize_odd n) z
  let L := linkSame E.rates x
  let F := originalRawFibre E.positive E.halfLine n
  let H : State (2 * n + 1) → ℝ := fun a => ∑' y, L y * F y a
  have hb : Admissible b := (originalState_admissible_iff E.rates E.halfLine n p).mpr hp
  rw [dualRawFibre_tsum_stack]
  change (∑' a, H a * arrayGenerator E.rates (2 * n + 2) (stack a xr) (stack b zr)) = _
  have hs : (∑' a, H a * arrayGenerator E.rates (2 * n + 2) (stack a xr) (stack b zr)) =
      ∑' a, H a * (arrayGenerator E.rates (2 * n + 1) a b *
        DetStructures.delta (repairTop b xr) zr + DetStructures.delta a b *
          upperGenerator E.rates a xr zr) := by
    apply tsum_congr
    intro a
    by_cases hz : H a = 0
    · simp [hz]
    · have hraw : dualRawFibre E.positive E.halfLine n x (stack a xr) ≠ 0 := by
        rw [dualRawFibre_stack_convolution]
        exact hz
      have ha := (dualRawFibre_support E.positive E.halfLine n x _ hraw).1
      rw [arrayGenerator_stack E a b xr zr ha]
      rfl
  rw [hs, fibre_generator_lift L F (arrayGenerator E.rates (2 * n + 1))
    (rawGenerator E false) b (originalTop E.rates n p) (originalRawWeight E.rates n p)
    (DetStructures.delta (repairTop b xr) zr) (fun a => upperGenerator E.rates a xr zr)
    (linkSame_finite_support E.halfLine x)
    (originalRawFibre_finite_support E.positive E.halfLine n)
    (fun y => by
      dsimp only [F, b]
      rw [originalRawFibre_apply]
      split_ifs <;> simp_all)
    (fun y => hgen y p hp)]
  have hpair := same_pair_generator E n b hb (originalTop E.rates n p) x z
    (originalState_top E.rates E.halfLine n p)
  change ((_ * _ + _ * _) * _) = _
  rw [show (∑' y, L y * rawGenerator E false y (originalTop E.rates n p)) *
      DetStructures.delta (repairTop b xr) zr + L (originalTop E.rates n p) *
        upperGenerator E.rates b xr zr =
      rawGenerator E true x z * linkSame E.rates z (originalTop E.rates n p) from hpair]
  simp only [dualRawWeight]
  ring

theorem up_weighted_boundary_exact (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2 * n + 2)) (ha : Admissible a)
    (lower : Chamber E.rates.lattice (n + 1))
    (x z : Chamber E.rates.lattice (n + 2))
    (htop : entry a (2 * n + 1) = chamberEntry lower) :
    chamberGenerator E false (fun y => linkUp E.rates y lower) x *
        DetStructures.delta (repairTop a (chamberRow (rowSize_even (n + 1)) x))
          (chamberRow (rowSize_even (n + 1)) z) +
      linkUp E.rates x lower *
        upperGenerator E.rates a (chamberRow (rowSize_even (n + 1)) x)
          (chamberRow (rowSize_even (n + 1)) z) =
      rawGenerator E false x z * linkUp E.rates z lower := by
  let hu : rowSize (2 * n + 2) = n + 2 := rowSize_even (n + 1)
  let hl : rowSize (2 * n + 2 - 1) = n + 1 := by
    rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega]
    exact rowSize_odd n
  let hs : rowSize (2 * n + 2) = rowSize (2 * n + 2 - 1) + 1 := by
    unfold rowSize
    omega
  have htop' : entry a (2 * n + 2 - 1) = chamberEntry (chamberCast hl.symm lower) := by
    rw [chamberEntry_cast]
    simpa only [show 2 * n + 2 - 1 = 2 * n + 1 by omega] using htop
  have h := up_weighted_boundary_selection E (by omega) (by omega) a ha
    (chamberCast hl.symm lower) (chamberCast hu.symm x) (chamberCast hu.symm z) htop'
  have hlink (w : Chamber E.rates.lattice (n + 2)) :
      linkUp E.rates (chamberCast hs (chamberCast hu.symm w)) (chamberCast hl.symm lower) =
        linkUp E.rates w lower := by
    rw [chamberCast_trans]
    exact linkUp_cast hl.symm w lower
  rw [toNat_cast_eq_chamberRow E hu x, toNat_cast_eq_chamberRow E hu z] at h
  simp only [chamberGenerator_cast, rawGenerator_cast] at h
  simp_rw [hlink] at h
  exact h


/-- Fully supplied Up two-level generator intertwining. -/
theorem up_pair_generator (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2 * n + 2)) (ha : Admissible a)
    (lower : Chamber E.rates.lattice (n + 1)) (x z : Chamber E.rates.lattice (n + 2))
    (htop : entry a (2 * n + 1) = chamberEntry lower) :
    (∑' y, linkUp E.rates x y * rawGenerator E true y lower) *
        DetStructures.delta (repairTop a (chamberRow (rowSize_even (n + 1)) x))
          (chamberRow (rowSize_even (n + 1)) z) +
      linkUp E.rates x lower *
        upperGenerator E.rates a (chamberRow (rowSize_even (n + 1)) x)
          (chamberRow (rowSize_even (n + 1)) z) =
      rawGenerator E false x z * linkUp E.rates z lower := by
  rw [GeneratorIntertwining.up_generator E (n + 1)]
  exact up_weighted_boundary_exact E n a ha lower x z htop

/-- Up-row induction step; the actual prefix generator theorem is supplied
by the preceding dual level in the simultaneous induction. -/
theorem original_generator_step (E : BoundedPaths.Environment) (n : ℕ)
    (hgen : ∀ (x : Chamber E.rates.lattice (n + 1)) (p : DualTower E.rates n),
      DualAdmissible E.rates n p →
      (∑' a, dualRawFibre E.positive E.halfLine n x a *
        arrayGenerator E.rates (2 * n + 2) a (dualState E.rates E.halfLine n p)) =
          rawGenerator E true x (dualTop E.rates n p) * dualRawWeight E.rates n p)
    (x z : Chamber E.rates.lattice (n + 2)) (p : DualTower E.rates n)
    (hp : DualAdmissible E.rates n p) :
    (∑' a, originalRawFibre E.positive E.halfLine (n + 1) x a *
      arrayGenerator E.rates (2 * (n + 1) + 1) a (originalState E.rates E.halfLine (n + 1) (p, z))) =
        rawGenerator E false x z * originalRawWeight E.rates (n + 1) (p, z) := by
  let b := dualState E.rates E.halfLine n p
  let xr := chamberRow (rowSize_even (n + 1)) x
  let zr := chamberRow (rowSize_even (n + 1)) z
  let L := linkUp E.rates x
  let F := dualRawFibre E.positive E.halfLine n
  let H : State (2 * n + 2) → ℝ := fun a => ∑' y, L y * F y a
  have hb : Admissible b := (dualState_admissible_iff E.rates E.halfLine n p).mpr hp
  rw [originalRawFibre_tsum_stack]
  change (∑' a, H a * arrayGenerator E.rates (2 * (n + 1) + 1) (stack a xr) (stack b zr)) = _
  have hs : (∑' a, H a * arrayGenerator E.rates (2 * (n + 1) + 1) (stack a xr) (stack b zr)) =
      ∑' a, H a * (arrayGenerator E.rates (2 * n + 2) a b *
        DetStructures.delta (repairTop b xr) zr + DetStructures.delta a b *
          upperGenerator E.rates a xr zr) := by
    apply tsum_congr
    intro a
    by_cases hz : H a = 0
    · simp [hz]
    · have hraw : originalRawFibre E.positive E.halfLine (n + 1) x (stack a xr) ≠ 0 := by
        rw [originalRawFibre_stack_convolution]
        exact hz
      have ha := (originalRawFibre_support E.positive E.halfLine (n + 1) x _ hraw).1
      change H a * arrayGenerator E.rates (2 * n + 2 + 1) (stack a xr) (stack b zr) = _
      rw [arrayGenerator_stack E a b xr zr ha]
      rfl
  rw [hs, fibre_generator_lift L F (arrayGenerator E.rates (2 * n + 2))
    (rawGenerator E true) b (dualTop E.rates n p) (dualRawWeight E.rates n p)
    (DetStructures.delta (repairTop b xr) zr) (fun a => upperGenerator E.rates a xr zr)
    (linkUp_finite_support E.halfLine x)
    (dualRawFibre_finite_support E.positive E.halfLine n)
    (fun y => by
      dsimp only [F, b]
      rw [dualRawFibre_apply]
      split_ifs <;> simp_all)
    (fun y => hgen y p hp)]
  have hpair := up_pair_generator E n b hb (dualTop E.rates n p) x z
    (dualState_top E.rates E.halfLine n p)
  change ((_ * _ + _ * _) * _) = _
  rw [show (∑' y, L y * rawGenerator E true y (dualTop E.rates n p)) *
      DetStructures.delta (repairTop b xr) zr + L (dualTop E.rates n p) *
        upperGenerator E.rates b xr zr =
      rawGenerator E false x z * linkUp E.rates z (dualTop E.rates n p) from hpair]
  change rawGenerator E false x z * linkUp E.rates z (dualTop E.rates n p) *
      dualRawWeight E.rates n p =
    rawGenerator E false x z * (linkUp E.rates z (dualTop E.rates n p) * dualRawWeight E.rates n p)
  ring

theorem singleton_arrayGenerator_eq_rawGenerator (E : BoundedPaths.Environment)
    (x z : Chamber E.rates.lattice 1) :
    arrayGenerator E.rates 1 (originalState E.rates E.halfLine 0 x)
      (originalState E.rates E.halfLine 0 z) = rawGenerator E false x z := by
  obtain ⟨u, rfl⟩ := (TwoRowGibbsGenerator.singletonChamberEquiv E).surjective x
  obtain ⟨v, rfl⟩ := (TwoRowGibbsGenerator.singletonChamberEquiv E).surjective z
  change arrayGenerator E.rates 1
    (originalState E.rates E.halfLine 0 (singletonChamber E u))
    (originalState E.rates E.halfLine 0 (singletonChamber E v)) = _
  rw [originalState_singletonChamber, originalState_singletonChamber]
  have ha := BoundedAlternating.kernel_hasDerivAt_zero E (singletonState u) (singletonState v)
  have hr := BoundedPoisson.poisson_hasDerivAt_zero (DoobPaths.rawStep E false 0)
    (rawStep_nonneg E false 0) (rawStep_row_le_one E false 0)
    (BoundedNoncolliding.jointClock E 0) (singletonChamber E u) (singletonChamber E v)
  rw [← rawGenerator_eq E false 0] at hr
  have heq (t : ℝ) (ht : 0 ≤ t) :
      DetStructures.poissonEvolution (BoundedNoncolliding.jointClock E 0) (DoobPaths.rawStep E false 0)
        t (singletonChamber E u) (singletonChamber E v) =
      BoundedAlternating.kernel E 1 t (singletonState u) (singletonState v) := by
    rw [DoobPaths.rawPoisson_eq_kmDet E false 0 t ht, kernel_singleton_eq_original E t ht u v]
    simp only [DoobTransform.original, DoobTransform.scale, RecursiveHarmonic.original_zero,
      mul_one, div_one]
  have hr' := hr.hasDerivWithinAt.congr (fun t ht => (heq t ht).symm) (heq 0 le_rfl).symm
  exact UniqueDiffWithinAt.eq_deriv (Set.Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0) ha.hasDerivWithinAt hr'


theorem originalRawFibre_zero (E : BoundedPaths.Environment)
    (x : Chamber E.rates.lattice 1) (a : State 1) :
    originalRawFibre E.positive E.halfLine 0 x a =
      DetStructures.delta (originalState E.rates E.halfLine 0 x) a := by
  rw [originalRawFibre, RecursiveHarmonic.original_zero, originalStateLaw_zero, PMF.pure_map]
  by_cases ha : a = originalState E.rates E.halfLine 0 x
  · subst a
    simp [PMF.pure_apply, DetStructures.delta]
  · simp [PMF.pure_apply, DetStructures.delta, ha, Ne.symm ha]

/-- Actual raw Gibbs-generator intertwining at every alternating finite
depth. Both induction steps use proved link commutation and actual
wall/push/block identities; there is no preservation premise. -/
theorem raw_generator_intertwinings (E : BoundedPaths.Environment) (n : ℕ) :
    (∀ (x : Chamber E.rates.lattice (n + 1)) (p : OriginalTower E.rates n),
      OriginalAdmissible E.rates n p →
      (∑' a, originalRawFibre E.positive E.halfLine n x a *
        arrayGenerator E.rates (2 * n + 1) a (originalState E.rates E.halfLine n p)) =
          rawGenerator E false x (originalTop E.rates n p) * originalRawWeight E.rates n p) ∧
    (∀ (x : Chamber E.rates.lattice (n + 1)) (p : DualTower E.rates n),
      DualAdmissible E.rates n p →
      (∑' a, dualRawFibre E.positive E.halfLine n x a *
        arrayGenerator E.rates (2 * n + 2) a (dualState E.rates E.halfLine n p)) =
          rawGenerator E true x (dualTop E.rates n p) * dualRawWeight E.rates n p) := by
  induction n with
  | zero =>
    have ho : ∀ (x : Chamber E.rates.lattice 1) (p : OriginalTower E.rates 0),
        OriginalAdmissible E.rates 0 p →
        (∑' a, originalRawFibre E.positive E.halfLine 0 x a *
          arrayGenerator E.rates 1 a (originalState E.rates E.halfLine 0 p)) =
            rawGenerator E false x (originalTop E.rates 0 p) * originalRawWeight E.rates 0 p := by
      intro x p hp
      simp only [originalRawFibre_zero, originalTop, originalRawWeight, mul_one]
      simp only [DetStructures.delta, ite_mul, one_mul, zero_mul, tsum_ite_eq']
      exact singleton_arrayGenerator_eq_rawGenerator E x p
    refine ⟨ho, ?_⟩
    rintro x ⟨p, z⟩ hp
    exact dual_generator_step E 0 ho x z p hp.1
  | succ n ih =>
    have ho : ∀ (x : Chamber E.rates.lattice (n + 2)) (p : OriginalTower E.rates (n + 1)),
        OriginalAdmissible E.rates (n + 1) p →
        (∑' a, originalRawFibre E.positive E.halfLine (n + 1) x a *
          arrayGenerator E.rates (2 * (n + 1) + 1) a (originalState E.rates E.halfLine (n + 1) p)) =
            rawGenerator E false x (originalTop E.rates (n + 1) p) *
              originalRawWeight E.rates (n + 1) p := by
      rintro x ⟨p, z⟩ hp
      exact original_generator_step E n ih.2 x z p ⟨hp.1, hp.2.1⟩
    refine ⟨ho, ?_⟩
    rintro x ⟨p, z⟩ hp
    exact dual_generator_step E (n + 1) ho x z p hp.1

#print axioms raw_generator_intertwinings

/-- Actual normalized conditional original Gibbs fibre. -/
def originalConditional (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (a : State (2 * n + 1)) : ℝ :=
  (originalStateLaw E.positive E.halfLine n (PMF.pure x) a).toReal

/-- Actual normalized conditional dual Gibbs fibre. -/
def dualConditional (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (a : State (2 * n + 2)) : ℝ :=
  (dualStateLaw E.positive E.halfLine n (PMF.pure x) a).toReal

theorem originalConditional_probability (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) :
    DetStructures.CountingProbability (originalConditional E n x) :=
  ⟨fun _ => ENNReal.toReal_nonneg,
    (pmf_real_hasSum (originalStateLaw E.positive E.halfLine n (PMF.pure x))).summable,
    (pmf_real_hasSum (originalStateLaw E.positive E.halfLine n (PMF.pure x))).tsum_eq⟩

theorem dualConditional_probability (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) :
    DetStructures.CountingProbability (dualConditional E n x) :=
  ⟨fun _ => ENNReal.toReal_nonneg,
    (pmf_real_hasSum (dualStateLaw E.positive E.halfLine n (PMF.pure x))).summable,
    (pmf_real_hasSum (dualStateLaw E.positive E.halfLine n (PMF.pure x))).tsum_eq⟩

theorem originalConditional_apply (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (p : OriginalTower E.rates n) :
    originalConditional E n x (originalState E.rates E.halfLine n p) =
      if x = originalTop E.rates n p then originalRawWeight E.rates n p /
        RecursiveHarmonic.original E.rates E.halfLine n (originalTop E.rates n p) else 0 := by
  have hn := ((RecursiveHarmonic.positive E.positive E.halfLine n).1 x).ne'
  have hs : originalConditional E n x (originalState E.rates E.halfLine n p) =
      originalRawFibre E.positive E.halfLine n x (originalState E.rates E.halfLine n p) /
        RecursiveHarmonic.original E.rates E.halfLine n x := by
    unfold originalConditional originalRawFibre
    field_simp [hn]
  rw [hs, originalRawFibre_apply]
  by_cases hx : x = originalTop E.rates n p
  · subst x
    simp
  · simp [hx, Ne.symm hx]

theorem dualConditional_apply (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (p : DualTower E.rates n) :
    dualConditional E n x (dualState E.rates E.halfLine n p) =
      if x = dualTop E.rates n p then dualRawWeight E.rates n p /
        RecursiveHarmonic.dual E.rates E.halfLine n (dualTop E.rates n p) else 0 := by
  have hn := ((RecursiveHarmonic.positive E.positive E.halfLine n).2 x).ne'
  have hs : dualConditional E n x (dualState E.rates E.halfLine n p) =
      dualRawFibre E.positive E.halfLine n x (dualState E.rates E.halfLine n p) /
        RecursiveHarmonic.dual E.rates E.halfLine n x := by
    unfold dualConditional dualRawFibre
    field_simp [hn]
  rw [hs, dualRawFibre_apply]
  by_cases hx : x = dualTop E.rates n p
  · subst x
    simp
  · simp [hx, Ne.symm hx]

/-- The literal honest Doob skeleton generator is the actual raw killed
chamber generator scaled by the already proved positive harmonic function. -/
theorem doobGenerator_eq_raw (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x z : Chamber E.rates.lattice (n + 1)) :
    BoundedNoncolliding.jointClock E n * (DoobPaths.step E dual n x z - DetStructures.delta x z) =
      rawGenerator E dual x z * DoobPaths.harmonic E dual n z / DoobPaths.harmonic E dual n x := by
  rw [rawGenerator_eq E dual n, DoobPaths.step, DoobTransform.scale]
  have hx := (DoobPaths.harmonic_pos E dual n x).ne'
  by_cases he : x = z
  · subst z
    simp only [DetStructures.delta, ite_true]
    field_simp [hx]
  · simp only [DetStructures.delta, he, ite_false, sub_zero]
    ring

theorem original_generator_normalized_encoded (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (p : OriginalTower E.rates n)
    (hp : OriginalAdmissible E.rates n p) :
    (∑' y, (BoundedNoncolliding.jointClock E n *
      (DoobPaths.step E false n x y - DetStructures.delta x y)) *
        originalConditional E n y (originalState E.rates E.halfLine n p)) =
      ∑' a, originalConditional E n x a *
        arrayGenerator E.rates (2 * n + 1) a (originalState E.rates E.halfLine n p) := by
  have hx := ((RecursiveHarmonic.positive E.positive E.halfLine n).1 x).ne'
  have ht := ((RecursiveHarmonic.positive E.positive E.halfLine n).1 (originalTop E.rates n p)).ne'
  have hr := (raw_generator_intertwinings E n).1 x p hp
  have hs : (∑' a, originalRawFibre E.positive E.halfLine n x a *
      arrayGenerator E.rates (2 * n + 1) a (originalState E.rates E.halfLine n p)) =
      RecursiveHarmonic.original E.rates E.halfLine n x *
        (∑' a, originalConditional E n x a *
          arrayGenerator E.rates (2 * n + 1) a (originalState E.rates E.halfLine n p)) := by
    simp only [originalRawFibre, originalConditional, mul_assoc, tsum_mul_left]
  have hv : (∑' a, originalConditional E n x a *
      arrayGenerator E.rates (2 * n + 1) a (originalState E.rates E.halfLine n p)) =
      rawGenerator E false x (originalTop E.rates n p) * originalRawWeight E.rates n p /
        RecursiveHarmonic.original E.rates E.halfLine n x := by
    apply (eq_div_iff hx).mpr
    rw [mul_comm, ← hs]
    exact hr
  simp_rw [originalConditional_apply, mul_ite, mul_zero]
  rw [tsum_ite_eq, doobGenerator_eq_raw]
  simp only [DoobPaths.harmonic_eq_recursive, Bool.false_eq_true, ite_false]
  rw [hv]
  field_simp [hx, ht]

theorem dual_generator_normalized_encoded (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (p : DualTower E.rates n)
    (hp : DualAdmissible E.rates n p) :
    (∑' y, (BoundedNoncolliding.jointClock E n *
      (DoobPaths.step E true n x y - DetStructures.delta x y)) *
        dualConditional E n y (dualState E.rates E.halfLine n p)) =
      ∑' a, dualConditional E n x a *
        arrayGenerator E.rates (2 * n + 2) a (dualState E.rates E.halfLine n p) := by
  have hx := ((RecursiveHarmonic.positive E.positive E.halfLine n).2 x).ne'
  have ht := ((RecursiveHarmonic.positive E.positive E.halfLine n).2 (dualTop E.rates n p)).ne'
  have hr := (raw_generator_intertwinings E n).2 x p hp
  have hs : (∑' a, dualRawFibre E.positive E.halfLine n x a *
      arrayGenerator E.rates (2 * n + 2) a (dualState E.rates E.halfLine n p)) =
      RecursiveHarmonic.dual E.rates E.halfLine n x *
        (∑' a, dualConditional E n x a *
          arrayGenerator E.rates (2 * n + 2) a (dualState E.rates E.halfLine n p)) := by
    simp only [dualRawFibre, dualConditional, mul_assoc, tsum_mul_left]
  have hv : (∑' a, dualConditional E n x a *
      arrayGenerator E.rates (2 * n + 2) a (dualState E.rates E.halfLine n p)) =
      rawGenerator E true x (dualTop E.rates n p) * dualRawWeight E.rates n p /
        RecursiveHarmonic.dual E.rates E.halfLine n x := by
    apply (eq_div_iff hx).mpr
    rw [mul_comm, ← hs]
    exact hr
  simp_rw [dualConditional_apply, mul_ite, mul_zero]
  rw [tsum_ite_eq, doobGenerator_eq_raw]
  simp only [DoobPaths.harmonic_eq_recursive, ite_true]
  rw [hv]
  field_simp [hx, ht]

theorem originalConditional_zero_of_not_admissible (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (a : State (2 * n + 1)) (ha : ¬ Admissible a) :
    originalConditional E n x a = 0 := by
  have hz : originalStateLaw E.positive E.halfLine n (PMF.pure x) a = 0 := by
    apply (PMF.apply_eq_zero_iff _ _).mpr
    exact fun h => ha (originalStateLaw_support_admissible E.positive E.halfLine n _ a h)
  simp [originalConditional, hz]

theorem dualConditional_zero_of_not_admissible (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (a : State (2 * n + 2)) (ha : ¬ Admissible a) :
    dualConditional E n x a = 0 := by
  have hz : dualStateLaw E.positive E.halfLine n (PMF.pure x) a = 0 := by
    apply (PMF.apply_eq_zero_iff _ _).mpr
    exact fun h => ha (dualStateLaw_support_admissible E.positive E.halfLine n _ a h)
  simp [dualConditional, hz]

/-- Actual normalized original Gibbs-generator intertwining on every
square endpoint, in the honest Doob skeleton's generator convention. -/
theorem original_generator (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (b : State (2 * n + 1)) :
    (∑' y, (BoundedNoncolliding.jointClock E n *
      (DoobPaths.step E false n x y - DetStructures.delta x y)) * originalConditional E n y b) =
      ∑' a, originalConditional E n x a * arrayGenerator E.rates (2 * n + 1) a b := by
  by_cases hb : Admissible b
  · let p := originalOfAdmissible E.rates E.halfLine n b hb
    have hp := originalState_originalOfAdmissible E.rates E.halfLine n b hb
    rw [← hp]
    exact original_generator_normalized_encoded E n x p
      (originalOfAdmissible_admissible E.rates E.halfLine n b hb)
  · simp only [originalConditional_zero_of_not_admissible E n _ b hb, mul_zero, tsum_zero,
      arrayGenerator, hb, and_false, ite_false]

theorem dual_generator (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (b : State (2 * n + 2)) :
    (∑' y, (BoundedNoncolliding.jointClock E n *
      (DoobPaths.step E true n x y - DetStructures.delta x y)) * dualConditional E n y b) =
      ∑' a, dualConditional E n x a * arrayGenerator E.rates (2 * n + 2) a b := by
  by_cases hb : Admissible b
  · let p := dualOfAdmissible E.rates E.halfLine n b hb
    have hp := dualState_dualOfAdmissible E.rates E.halfLine n b hb
    rw [← hp]
    exact dual_generator_normalized_encoded E n x p
      (dualOfAdmissible_admissible E.rates E.halfLine n b hb)
  · simp only [dualConditional_zero_of_not_admissible E n _ b hb, mul_zero, tsum_zero,
      arrayGenerator, hb, and_false, ite_false]

#print axioms original_generator
#print axioms dual_generator

theorem ofReal_originalConditional (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (a : State (2 * n + 1)) :
    ENNReal.ofReal (originalConditional E n x a) = originalStateLaw E.positive E.halfLine n (PMF.pure x) a := by
  exact ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)

theorem ofReal_dualConditional (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (a : State (2 * n + 2)) :
    ENNReal.ofReal (dualConditional E n x a) = dualStateLaw E.positive E.halfLine n (PMF.pure x) a := by
  exact ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)

theorem originalStateLaw_mix (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n + 1))) (a : State (2 * n + 1)) :
    originalStateLaw E.positive E.halfLine n top a =
      ∑' x, top x * originalStateLaw E.positive E.halfLine n (PMF.pure x) a := by
  rw [originalStateLaw, originalLaw, PMF.map_bind, PMF.bind_apply]
  apply tsum_congr
  intro x
  rw [originalStateLaw, originalLaw, PMF.pure_bind]

theorem dualStateLaw_mix (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n + 1))) (a : State (2 * n + 2)) :
    dualStateLaw E.positive E.halfLine n top a =
      ∑' x, top x * dualStateLaw E.positive E.halfLine n (PMF.pure x) a := by
  rw [dualStateLaw, dualLaw, PMF.map_bind, PMF.bind_apply]
  apply tsum_congr
  intro x
  rw [dualStateLaw, dualLaw, PMF.pure_bind]

/-- Actual all-depth original Doob/array Gibbs semigroup intertwining. -/
theorem original_kernel_intertwining (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    DiscreteDuality.Extended.comp
      (fun x y => ENNReal.ofReal (DoobTransform.original E.rates E.halfLine n t x y))
      (fun x a => ENNReal.ofReal (originalConditional E n x a)) =
      DiscreteDuality.Extended.comp (fun x a => ENNReal.ofReal (originalConditional E n x a))
        (fun a b => ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 1) t a b)) := by
  have h := GibbsPoissonTransfer.kernel_intertwining_of_generator E false n (2 * n + 1)
    (by omega) (originalConditional E n) (originalConditional_probability E n)
    (original_generator E n) t ht
  simpa only [DoobPaths.doobKernel, Bool.false_eq_true, ite_false] using h

/-- Actual all-depth dual Doob/array Gibbs semigroup intertwining. -/
theorem dual_kernel_intertwining (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    DiscreteDuality.Extended.comp
      (fun x y => ENNReal.ofReal (DoobTransform.dual E.rates E.halfLine n t x y))
      (fun x a => ENNReal.ofReal (dualConditional E n x a)) =
      DiscreteDuality.Extended.comp (fun x a => ENNReal.ofReal (dualConditional E n x a))
        (fun a b => ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 2) t a b)) := by
  have h := GibbsPoissonTransfer.kernel_intertwining_of_generator E true n (2 * n + 2)
    (by omega) (dualConditional E n) (dualConditional_probability E n)
    (dual_generator E n) t ht
  simpa only [DoobPaths.doobKernel, ite_true] using h

/-- Literal original packed Gibbs evolution, for every finite odd depth,
nonnegative time and square endpoint. The top PMF mass is `ofReal` of the
actual original KM h-transform started from the actual packed chamber. -/
theorem packed_original_evolution (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 1)) :
    BoundedAlternating.kernel E (2 * n + 1) t (packed (2 * n + 1)) a =
      (originalStateLaw E.positive E.halfLine n
        (GibbsEvolution.originalTopPMF E n t ht (GibbsPacked.packedRow E.rates E.halfLine (n + 1))) a).toReal := by
  let x := GibbsPacked.packedRow E.rates E.halfLine (n + 1)
  have h := congrFun (congrFun (original_kernel_intertwining E n t ht) x) a
  simp only [DiscreteDuality.Extended.comp, ofReal_originalConditional] at h
  have hr : (∑' b, originalStateLaw E.positive E.halfLine n (PMF.pure x) b *
      ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 1) t b a)) =
      ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 1) t (packed (2 * n + 1)) a) := by
    rw [GibbsPacked.originalStateLaw_packed]
    simp [PMF.pure_apply, ite_mul]
  rw [hr] at h
  change (∑' y, GibbsEvolution.originalTopPMF E n t ht x y *
    originalStateLaw E.positive E.halfLine n (PMF.pure y) a) = _ at h
  rw [← originalStateLaw_mix] at h
  have he := congrArg ENNReal.toReal h
  exact (he.trans (ENNReal.toReal_ofReal
    ((BoundedAlternating.kernel_stochasticSemigroup E (2 * n + 1)).1 t ht _ _))).symm

/-- Literal dual packed Gibbs evolution, for every finite even depth,
nonnegative time and square endpoint, with the actual dual Doob top row. -/
theorem packed_dual_evolution (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a : State (2 * n + 2)) :
    BoundedAlternating.kernel E (2 * n + 2) t (packed (2 * n + 2)) a =
      (dualStateLaw E.positive E.halfLine n
        (TwoRowGibbsEvolution.dualTopPMF E n t ht (GibbsPacked.packedRow E.rates E.halfLine (n + 1))) a).toReal := by
  let x := GibbsPacked.packedRow E.rates E.halfLine (n + 1)
  have h := congrFun (congrFun (dual_kernel_intertwining E n t ht) x) a
  simp only [DiscreteDuality.Extended.comp, ofReal_dualConditional] at h
  have hr : (∑' b, dualStateLaw E.positive E.halfLine n (PMF.pure x) b *
      ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 2) t b a)) =
      ENNReal.ofReal (BoundedAlternating.kernel E (2 * n + 2) t (packed (2 * n + 2)) a) := by
    rw [GibbsPacked.dualStateLaw_packed]
    simp [PMF.pure_apply, ite_mul]
  rw [hr] at h
  change (∑' y, TwoRowGibbsEvolution.dualTopPMF E n t ht x y *
    dualStateLaw E.positive E.halfLine n (PMF.pure y) a) = _ at h
  rw [← dualStateLaw_mix] at h
  have he := congrArg ENNReal.toReal h
  exact (he.trans (ENNReal.toReal_ofReal
    ((BoundedAlternating.kernel_stochasticSemigroup E (2 * n + 2)).1 t ht _ _))).symm

#print axioms original_kernel_intertwining
#print axioms dual_kernel_intertwining
#print axioms packed_original_evolution
#print axioms packed_dual_evolution

end KM.MultilevelGibbsTransfer
