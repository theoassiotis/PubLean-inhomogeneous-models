module

public import KM.UpIntertwining

/-! Actual alternating interlacing harmonic sums, source §2.3 (26),(27).
The half-line restriction is explicit. Every defining sum below has finite
support, independently of rate bounds or spectral assumptions. The polynomial
identification in §7 is a separate obligation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.RecursiveHarmonic

theorem site_nonneg {R : Rates} (hL : R.lattice = .halfLine)
    (z : Site R.lattice) : 0 ≤ z.val := by
  simpa [InLattice, hL] using z.property

def rowIntegers {L : Lattice} {n : ℕ} (x : Chamber L n) : Fin n → ℤ :=
  fun i => (x.val i).val

theorem rowIntegers_injective (L : Lattice) (n : ℕ) :
    Function.Injective (rowIntegers (L := L) (n := n)) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact Subtype.ext (congrFun h i)

theorem bounded_rows_finite (L : Lattice) (n : ℕ) (B : ℤ) :
    {x : Chamber L n | ∀ i, 0 ≤ (x.val i).val ∧ (x.val i).val ≤ B}.Finite := by
  have hf := Set.Finite.pi (fun _ : Fin n => Set.finite_Icc (0 : ℤ) B)
  have hp := hf.preimage (rowIntegers_injective L n).injOn
  convert hp using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc,
    rowIntegers]

theorem interlacesSame_finite {R : Rates} (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice n) :
    {y : Chamber R.lattice n | InterlacesSame y x}.Finite := by
  apply (bounded_rows_finite R.lattice n (∑ i, (x.val i).val)).subset
  intro y hy i
  refine ⟨site_nonneg hL _, ?_⟩
  have hi : (y.val i).val ≤ (x.val i).val := hy.1 i
  exact hi.trans (Finset.single_le_sum
    (fun j _ => site_nonneg hL (x.val j)) (Finset.mem_univ i))

theorem interlacesUp_finite {R : Rates} (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice (n + 1)) :
    {y : Chamber R.lattice n | InterlacesUp y x}.Finite := by
  apply (bounded_rows_finite R.lattice n (∑ i, (x.val i).val)).subset
  intro y hy i
  refine ⟨site_nonneg hL _, ?_⟩
  have hi : (y.val i).val < (x.val i.succ).val := (hy i).2
  exact hi.le.trans (Finset.single_le_sum
    (fun j _ => site_nonneg hL (x.val j)) (Finset.mem_univ i.succ))

theorem same_summable {R : Rates} (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice n) (f : Chamber R.lattice n → ℝ) :
    Summable (fun y => linkSame R x y * f y) := by
  apply summable_of_ne_finset_zero (s := (interlacesSame_finite hL x).toFinset)
  intro y hy
  have hn : ¬ InterlacesSame y x := by simpa using hy
  simp [linkSame, hn]

theorem up_summable {R : Rates} (hL : R.lattice = .halfLine)
    {n : ℕ} (x : Chamber R.lattice (n + 1)) (f : Chamber R.lattice n → ℝ) :
    Summable (fun y => linkUp R x y * f y) := by
  apply summable_of_ne_finset_zero (s := (interlacesUp_finite hL x).toFinset)
  intro y hy
  have hn : ¬ InterlacesUp y x := by simpa using hy
  simp [linkUp, hn]

/-- First component is h_(n,n+1); second is h_(n+1,n+1).
Each step is an actual finite-support sum of the source weighted links. -/
def pair (R : Rates) (_hL : R.lattice = .halfLine) :
    (n : ℕ) → (Chamber R.lattice (n + 1) → ℝ) ×
      (Chamber R.lattice (n + 1) → ℝ)
  | 0 => (fun _ => 1, fun x => ∑' y, linkSame R x y)
  | n + 1 =>
    let p := pair R _hL n
    let f := fun x => ∑' y, linkUp R x y * p.2 y
    (f, fun x => ∑' y, linkSame R x y * f y)

def original (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    Chamber R.lattice (n + 1) → ℝ := (pair R hL n).1

def dual (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    Chamber R.lattice (n + 1) → ℝ := (pair R hL n).2

@[simp] theorem original_zero (R : Rates) (hL : R.lattice = .halfLine)
    (x : Chamber R.lattice 1) : original R hL 0 x = 1 := rfl

theorem original_succ (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : Chamber R.lattice (n + 2)) :
    original R hL (n + 1) x =
      ∑' y, linkUp R x y * dual R hL n y := rfl

theorem dual_eq (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : Chamber R.lattice (n + 1)) :
    dual R hL n x = ∑' y, linkSame R x y * original R hL n y := by
  cases n with
  | zero => simp [dual, original, pair]
  | succ n => rfl

def rowPrefix {L : Lattice} {n : ℕ} (x : Chamber L (n + 1)) : Chamber L n :=
  ⟨fun i => x.val i.castSucc, x.property.comp (fun _ _ h => h)⟩

theorem rowPrefix_interlaces {L : Lattice} {n : ℕ} (x : Chamber L (n + 1)) :
    InterlacesUp (rowPrefix x) x := by
  intro i
  exact ⟨le_rfl, x.property Fin.castSucc_lt_succ⟩

theorem self_interlaces {L : Lattice} {n : ℕ} (x : Chamber L n) :
    InterlacesSame x x := by
  refine ⟨fun _ => le_rfl, ?_⟩
  intro i j hij
  exact x.property (by change i.val < j.val; omega)

theorem same_positive {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ} (x : Chamber R.lattice n)
    (f : Chamber R.lattice n → ℝ) (hf : ∀ y, 0 < f y) :
    0 < ∑' y, linkSame R x y * f y := by
  have hp : 0 < linkSame R x x * f x := by
    rw [linkSame, ite_eq_left (self_interlaces x)]
    exact mul_pos (Finset.prod_pos fun i _ => hR.weight_pos (x.val i).property) (hf x)
  exact hp.trans_le ((same_summable hL x f).le_tsum x
    (fun y _ => mul_nonneg (LinkIntertwining.linkSame_nonneg R hR x y) (hf y).le))

theorem up_positive {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {n : ℕ} (x : Chamber R.lattice (n + 1))
    (f : Chamber R.lattice n → ℝ) (hf : ∀ y, 0 < f y) :
    0 < ∑' y, linkUp R x y * f y := by
  have hp : 0 < linkUp R x (rowPrefix x) * f (rowPrefix x) := by
    rw [linkUp, ite_eq_left (rowPrefix_interlaces x)]
    exact mul_pos (Finset.prod_pos fun i _ => hR.dualWeight_pos ((rowPrefix x).val i).property)
      (hf (rowPrefix x))
  exact hp.trans_le ((up_summable hL x f).le_tsum (rowPrefix x)
    (fun y _ => mul_nonneg (UpIntertwining.linkUp_nonneg R hR x y) (hf y).le))

theorem positive {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    (∀ x, 0 < original R hL n x) ∧ (∀ x, 0 < dual R hL n x) := by
  induction n with
  | zero =>
    refine ⟨fun _ => zero_lt_one, ?_⟩
    intro x
    rw [dual_eq]
    exact same_positive hR hL x _ (fun _ => zero_lt_one)
  | succ n ih =>
    have ho : ∀ x, 0 < original R hL (n + 1) x := by
      intro x
      rw [original_succ]
      exact up_positive hR hL x _ ih.2
    refine ⟨ho, ?_⟩
    intro x
    rw [dual_eq]
    exact same_positive hR hL x _ ho

end KM.RecursiveHarmonic
