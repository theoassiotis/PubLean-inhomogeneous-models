module

public import KM.Graphical.BlockDoobProjection
public import DetStructures.Multilevel.InitialPrefix.Tower

/-! Proposition 2.15 and the projection and conditional-link conclusions
of Theorem 2.16 of arXiv:1709.10444v2. The projected finite observation laws
come from the checked normalized two-level kernels. The endpoint identity
also supplies the conditional link on every upper state as a PMF. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal BigOperators

namespace KM.Graphical.BlockDoobProjectionFDD

open BlockKernels BlockDoobProjection
open AdmissibleDoobHorizon (Eigenfunction)
open DetStructures (CountingProbability StochasticSemigroup delta delta_countingProbability fdd)
open DetStructures.MarkovFunctions (fdd_projection_hasSum)
open DetStructures.Multilevel.InitialPrefix (countingPMF)

private theorem linked_delta {A X : Type*} (p : A → X) (L : X → A → ℝ)
    (hs : ∀ x a, p a ≠ x → L x a = 0) (x : X) (a : A) :
    delta x (p a) * L (p a) a = L x a := by
  by_cases he : p a = x
  · simp [delta, he]
  · simp [delta, hs x a he, Ne.symm he]

private theorem projected_fdd {A X : Type*} (p : A → X) (L : X → A → ℝ)
    (hL : ∀ x, CountingProbability (L x)) (hs : ∀ x a, p a ≠ x → L x a = 0)
    (P : ℝ → A → A → ℝ) (Q : ℝ → X → X → ℝ) (hP : StochasticSemigroup P)
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x b, HasSum (fun a => L x a * P t a b) (Q t x (p b) * L (p b) b))
    (x : X) {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times)
    (z : Fin (m+1) → X) :
    HasSum (fun a : Fin (m+1) → A => if (fun i => p (a i)) = z then
        fdd P (L x) (fun i => (times i : ℝ)) a else 0)
      (fdd Q (delta x) (fun i => (times i : ℝ)) z) := by
  have h := fdd_projection_hasSum p L hL hs P Q (fun t ht a => ⟨hP.1 t ht a, hP.2.1 t ht a⟩)
    hi (delta_countingProbability x) m (fun i => (times i : ℝ)) (fun i => (times i).2)
    (fun i j hij => ht hij) z
  simpa only [linked_delta p L hs x] using h

/-- The full projected Markov finite-dimensional laws in Proposition 2.15,
from the normalized link initialized at the specified original chamber. -/
theorem proposition215_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times)
    (z : Fin (m+1) → Chamber R.lattice (n+1)) :
    HasSum (fun a : Fin (m+1) → UpState R n =>
      if (fun i => (a i).x) = z then fdd (upKernelH R h c) (upLink R h x)
        (fun i => (times i : ℝ)) a else 0)
      (fdd (upTopKernel R h c) (delta x) (fun i => (times i : ℝ)) z) := by
  convert projected_fdd UpState.x (upLink R h) (upLink_probability R hA.1 h he.1)
    (BlockDoobProjectionAlgebra.normalizedPairLink_support UpState.x UpState.y (linkUp R) h)
    (upKernelH R h c) (upTopKernel R h c) (upKernelH_stochasticSemigroup R hA he)
    (theorem214_joint R hA he) x times ht z using 1
  funext a
  split_ifs <;> rfl

/-- Equal-size projected finite-dimensional laws of Theorem 2.16. -/
theorem theorem216_fdd (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times)
    (z : Fin (m+1) → Chamber R.lattice n) :
    HasSum (fun a : Fin (m+1) → SameState R n =>
      if (fun i => (a i).x) = z then fdd (sameKernelH R h c) (sameLink R h x)
        (fun i => (times i : ℝ)) a else 0)
      (fdd (sameTopKernel R h c) (delta x) (fun i => (times i : ℝ)) z) := by
  convert projected_fdd SameState.x (sameLink R h) (sameLink_probability R hA.1 h he.1 hf)
    (BlockDoobProjectionAlgebra.normalizedPairLink_support SameState.x SameState.y (linkSame R) h)
    (sameKernelH R h c) (sameTopKernel R h c) (sameKernelH_stochasticSemigroup R hA he)
    (theorem216_joint R hA he hf) x times ht z using 1
  funext a
  split_ifs <;> rfl

/-- The one-step endpoint law starting with the link is the mixture of
conditional link rows indexed by the evolved upper-row PMF. -/
private theorem conditional_endpoint {A X : Type*} (p : A → X) (L : X → A → ℝ)
    (hL : ∀ x, CountingProbability (L x)) (hs : ∀ x a, p a ≠ x → L x a = 0)
    (P : A → A → ℝ) (Q : X → X → ℝ)
    (hP : ∀ a, CountingProbability (P a)) (hQ : ∀ x, CountingProbability (Q x))
    (hi : ∀ x b, HasSum (fun a => L x a * P a b) (Q x (p b) * L (p b) b)) (x : X) :
    (countingPMF (L x) (hL x)).bind (fun a => countingPMF (P a) (hP a)) =
      (countingPMF (Q x) (hQ x)).bind (fun y => countingPMF (L y) (hL y)) := by
  ext b
  simp only [PMF.bind_apply]
  change (∑' a, ENNReal.ofReal (L x a) * ENNReal.ofReal (P a b)) =
    ∑' y, ENNReal.ofReal (Q x y) * ENNReal.ofReal (L y b)
  simp_rw [← ENNReal.ofReal_mul ((hL x).1 _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg ((hL x).1 a) ((hP a).1 b))
    (hi x b).summable, (hi x b).tsum_eq, ENNReal.ofReal_mul ((hQ x).1 (p b)),
    tsum_eq_single (p b)]
  intro y hy
  rw [hs y b (Ne.symm hy), ENNReal.ofReal_zero, mul_zero]

theorem stochastic_row {A : Type*} (P : ℝ → A → A → ℝ)
    (hP : StochasticSemigroup P) (t : ℝ) (ht : 0 ≤ t) (x : A) :
    CountingProbability (P t x) :=
  ⟨hP.1 t ht x, hP.2.1 t ht x⟩

/-- Proposition 2.15, conditional-law part as an equality of actual
endpoint PMFs. The linkage is supported on the fibre of the given X row. -/
theorem proposition215_conditional (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) (T : ℝ) (ht : 0 ≤ T) :
    (countingPMF (upLink R h x) (upLink_probability R hA.1 h he.1 x)).bind
        (fun a => countingPMF (upKernelH R h c T a)
          (stochastic_row _ (upKernelH_stochasticSemigroup R hA he) T ht a)) =
      (countingPMF (upTopKernel R h c T x)
        (stochastic_row _ (upTopKernel_stochasticSemigroup R hA he) T ht x)).bind
          (fun y => countingPMF (upLink R h y) (upLink_probability R hA.1 h he.1 y)) :=
  conditional_endpoint UpState.x (upLink R h) (upLink_probability R hA.1 h he.1)
    (BlockDoobProjectionAlgebra.normalizedPairLink_support UpState.x UpState.y (linkUp R) h)
    (upKernelH R h c T) (upTopKernel R h c T)
    (stochastic_row _ (upKernelH_stochasticSemigroup R hA he) T ht)
    (stochastic_row _ (upTopKernel_stochasticSemigroup R hA he) T ht)
    (theorem214_joint R hA he T ht) x

/-- The corresponding conditional law for Theorem 2.16, including the
source's finite equal-size link normalization hypothesis. -/
theorem theorem216_conditional (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) (T : ℝ) (ht : 0 ≤ T) :
    (countingPMF (sameLink R h x) (sameLink_probability R hA.1 h he.1 hf x)).bind
        (fun a => countingPMF (sameKernelH R h c T a)
          (stochastic_row _ (sameKernelH_stochasticSemigroup R hA he) T ht a)) =
      (countingPMF (sameTopKernel R h c T x)
        (stochastic_row _ (sameTopKernel_stochasticSemigroup R hA he hf) T ht x)).bind
          (fun y => countingPMF (sameLink R h y) (sameLink_probability R hA.1 h he.1 hf y)) :=
  conditional_endpoint SameState.x (sameLink R h) (sameLink_probability R hA.1 h he.1 hf)
    (BlockDoobProjectionAlgebra.normalizedPairLink_support SameState.x SameState.y (linkSame R) h)
    (sameKernelH R h c T) (sameTopKernel R h c T)
    (stochastic_row _ (sameKernelH_stochasticSemigroup R hA he) T ht)
    (stochastic_row _ (sameTopKernel_stochasticSemigroup R hA he hf) T ht)
    (theorem216_joint R hA he hf T ht) x

#print axioms proposition215_fdd
#print axioms theorem216_fdd
#print axioms proposition215_conditional
#print axioms theorem216_conditional

end KM.Graphical.BlockDoobProjectionFDD
