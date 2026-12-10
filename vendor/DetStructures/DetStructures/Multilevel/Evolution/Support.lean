module
public import DetStructures.Multilevel.Fibre
public import DetStructures.Uniformization.FiniteDynamics
public import DetStructures.Multilevel.InitialPrefix

/-! Admissible support at every observed point of the actual array path law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel.Evolution

/-- A nonzero finite Markov path stays in an invariant support. -/
theorem pathWeight_support {α : Type*} {m : ℕ} (S : α → Prop)
    (ν : α → ℝ) (P : Fin m → α → α → ℝ)
    (hν : ∀ a, ν a ≠ 0 → S a)
    (hP : ∀ j a b, S a → ¬ S b → P j a b = 0)
    (q : Fin (m+1) → α) (hq : MarkovFunctions.pathWeight ν P q ≠ 0) :
    ∀ j, S (q j) := by
  have hprod := mul_ne_zero_iff.mp hq
  have hfirst : S (q 0) := hν _ hprod.1
  have hstep (j : Fin m) : P j (q j.castSucc) (q j.succ) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod.2) j (Finset.mem_univ j)
  intro j
  induction j using Fin.induction with
  | zero => exact hfirst
  | succ j hj =>
    by_contra hb
    exact hstep j (hP j _ _ hj hb)

/-- No observation of an inadmissible square carries mass under a Gibbs-initial path law. -/
theorem fdd_support (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (m : ℕ) (times : Fin (m+1) → ℝ) (q : Fin (m+1) → State (N+1))
    (hq : fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times q ≠ 0) :
    ∀ j, Admissible (q j) := by
  apply pathWeight_support Admissible
    (fun b => ∑' a, gibbs E N (rowDensity μ) a * pushBlock E (N+1) (times 0) a b)
    (fun j => pushBlock E (N+1) (times j.succ - times j.castSucc)) _ _ q hq
  · intro b hb
    by_contra hbad
    apply hb
    have hz (a : State (N+1)) :
        gibbs E N (rowDensity μ) a * pushBlock E (N+1) (times 0) a b = 0 := by
      by_cases ha : Admissible a
      · rw [pushBlock_eq_zero_of_not_admissible E (N+1) a b ha hbad, mul_zero]
      · simp [gibbs, ha]
    simp only [hz, tsum_zero]
  · intro j a b ha hb
    exact pushBlock_eq_zero_of_not_admissible E (N+1) a b ha hb _

/-- On paths carrying nonzero mass, the fallback chamber projection is the
literal raw top-row projection. -/
theorem raw_top_fdd_eq (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (m : ℕ) (times : Fin (m+1) → ℝ) (x : Fin (m+1) → W (N+1)) :
    (∑' q : Fin (m+1) → State (N+1),
      if (fun j => top (q j)) = (fun j => (x j).val) then
        fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times q else 0) =
    (∑' q : Fin (m+1) → State (N+1),
      if (fun j => topChamber (q j)) = x then
        fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times q else 0) := by
  apply tsum_congr
  intro q
  by_cases hq : fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times q = 0
  · simp [hq]
  · have had := fdd_support E N μ m times q hq
    have hi : (fun j => topChamber (q j)) = x ↔
        (fun j => top (q j)) = (fun j => (x j).val) := by
      constructor
      · intro h
        funext j
        exact (topChamber_val (q j) (had j)).symm.trans (congrArg Subtype.val (congrFun h j))
      · intro h
        funext j
        apply Subtype.ext
        exact (topChamber_val (q j) (had j)).trans (congrFun h j)
    by_cases h : (fun j => topChamber (q j)) = x
    · simp [h, hi.mp h]
    · have hn : ¬ (fun j => top (q j)) = (fun j => (x j).val) := fun hn => h (hi.mpr hn)
      simp only [h, hn, ↓reduceIte]

end DetStructures.Multilevel.Evolution
