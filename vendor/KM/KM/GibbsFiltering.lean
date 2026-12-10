module

public import KM.Graphical.BlockDoobProjectionFDD
public import DetStructures.MarkovFunctions.Lumping

/-! The conditional link persists after observing an ordered sequence of
upper rows. Retaining the unprojected endpoint is the filtering step
needed to join successive two-level couplings in Section 3.3. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

open scoped BigOperators NNReal

namespace KM.GibbsFiltering

open DetStructures DetStructures.MarkovFunctions

variable {A X : Type*}

private theorem endpoint_summable {m : ℕ} {ν : A → ℝ}
    (hν : CountingProbability ν) (P : Fin m → A → A → ℝ)
    (hP : ∀ j a, CountingProbability (P j a)) (π : A → X)
    (z : Fin (m+1) → X) (b : A) :
    Summable (fun a : Fin (m+1) → A => if (fun j => π (a j)) = z ∧
      a (Fin.last m) = b then pathWeight ν P a else 0) := by
  have h := pathWeight_countingProbability hν P hP
  exact Summable.of_nonneg_of_le (fun a => by split_ifs <;> first | exact h.1 _ | exact le_rfl)
    (fun a => by split_ifs <;> first | exact le_rfl | exact h.1 _) h.2.1

private theorem path_endpoint_link (π : A → X) (L : X → A → ℝ)
    (hL : ∀ x, CountingProbability (L x)) (hs : ∀ x a, π a ≠ x → L x a = 0)
    {m : ℕ} (P : Fin m → A → A → ℝ) (Q : Fin m → X → X → ℝ)
    (hP : ∀ j a, CountingProbability (P j a))
    (hi : ∀ j x b, HasSum (fun a => L x a * P j a b) (Q j x (π b) * L (π b) b))
    (z : Fin (m+1) → X) (b : A) :
    (∑' a : Fin (m+1) → A, if (fun j => π (a j)) = z ∧
        a (Fin.last m) = b then pathWeight (L (z 0)) P a else 0) =
      (∏ j : Fin m, Q j (z j.castSucc) (z j.succ)) * L (z (Fin.last m)) b := by
  induction m with
  | zero =>
    let e : (Fin 1 → A) ≃ A := Equiv.funUnique _ _
    have hzero (a : Fin 1 → A) : (fun j => π (a j)) = z ↔ π (e a) = z 0 := by
      constructor
      · exact fun h => congrFun h 0
      · intro h
        funext j
        simpa [e, Fin.fin_one_eq_zero j] using h
    have hlast : Fin.last 0 = (0 : Fin 1) := Fin.fin_one_eq_zero _
    simp only [pathWeight_zero, hzero, hlast, Fin.prod_univ_zero, one_mul]
    have he : (fun a : Fin 1 → A => if π (e a) = z 0 ∧ a 0 = b then L (z 0) (a 0) else 0) =
        (fun a : A => if π a = z 0 ∧ a = b then L (z 0) a else 0) ∘ e := rfl
    rw [he]
    let f (a : A) := if π a = z 0 ∧ a = b then L (z 0) a else 0
    trans ∑' a, f a
    · exact e.tsum_eq f
    change (∑' a, if π a = z 0 ∧ a = b then L (z 0) a else 0) = L (z 0) b
    rw [tsum_eq_single b]
    · by_cases hb : π b = z 0
      · simp [hb]
      · simp [hb, hs _ _ hb]
    · intro a ha
      simp [ha]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+2) => A)
    let f (a : Fin (m+2) → A) := if (fun j => π (a j)) = z ∧
      a (Fin.last (m+1)) = b then pathWeight (L (z 0)) P a else 0
    let F : A × (Fin (m+1) → A) → ℝ := f ∘ e
    have hF : Summable F :=
      e.summable_iff.mpr (endpoint_summable (hL _) P hP π z b)
    change (∑' a, f a) = _
    trans ∑' ap, F ap
    · exact (e.tsum_eq f).symm
    trans ∑' p, ∑' a, F (a,p)
    · exact hF.tsum_prod.trans (Summable.tsum_comm
        (f := fun (a : A) (p : Fin (m+1) → A) => F (a,p)) hF).symm
    · have hinner (p : Fin (m+1) → A) :
          (∑' a, F (a,p)) = Q 0 (z 0) (z 1) *
            (if (fun j => π (p j)) = (fun j => z j.succ) ∧ p (Fin.last m) = b then
              pathWeight (L (z 1)) (fun j : Fin m => P j.succ) p else 0) := by
        by_cases hp : (fun j => π (p j)) = (fun j => z j.succ) ∧ p (Fin.last m) = b
        · have hp0 : π (p 0) = z 1 := congrFun hp.1 0
          have hf : (fun a => F (a,p)) = fun a =>
              (L (z 0) a * P 0 a (p 0)) *
                ∏ j : Fin m, P j.succ (p j.castSucc) (p j.succ) := by
            funext a
            change (if (fun j => π ((Fin.cons a p : Fin (m+2) → A) j)) = z ∧
              (Fin.cons a p : Fin (m+2) → A) (Fin.last (m+1)) = b then
              pathWeight (L (z 0)) P (Fin.cons a p) else 0) = _
            simp only [← Fin.succ_last m, Fin.cons_succ, project_cons_iff]
            by_cases ha : π a = z 0
            · simp only [ha, hp.1, hp.2, and_self, ↓reduceIte]
              rw [pathWeight_cons]
              simp only [pathWeight, mul_assoc]
            · simp [ha, hs _ _ ha]
          rw [hf, tsum_mul_right, (hi 0 (z 0) (p 0)).tsum_eq]
          simp [hp, hp0, pathWeight, mul_assoc]
        · have hf : (fun a => F (a,p)) = 0 := by
            funext a
            change (if (fun j => π ((Fin.cons a p : Fin (m+2) → A) j)) = z ∧
              (Fin.cons a p : Fin (m+2) → A) (Fin.last (m+1)) = b then _ else 0) = 0
            apply ite_eq_right
            intro h
            refine hp ⟨((project_cons_iff π a p z).mp h.1).2, ?_⟩
            simpa only [← Fin.succ_last m, Fin.cons_succ] using h.2
          rw [hf, ite_eq_right hp, mul_zero]
          exact tsum_zero
      simp_rw [hinner]
      rw [tsum_mul_left]
      have h := ih (fun j : Fin m => P j.succ) (fun j : Fin m => Q j.succ)
        (fun j a => hP j.succ a) (fun j x a => hi j.succ x a) (fun j => z j.succ)
      simp only [Fin.succ_zero_eq_one] at h
      rw [h]
      simp [Fin.prod_univ_succ, Fin.castSucc_succ, Fin.succ_last, mul_assoc]

/-- The joint mass of a projected observation sequence and the full final
state is the projected path density times the final conditional link. -/
theorem path_endpoint_hasSum (π : A → X) (L : X → A → ℝ)
    (hL : ∀ x, CountingProbability (L x)) (hs : ∀ x a, π a ≠ x → L x a = 0)
    {m : ℕ} (P : Fin m → A → A → ℝ) (Q : Fin m → X → X → ℝ)
    (hP : ∀ j a, CountingProbability (P j a))
    (hi : ∀ j x b, HasSum (fun a => L x a * P j a b) (Q j x (π b) * L (π b) b))
    (ν : A → ℝ) (μ : X → ℝ) (hν : CountingProbability ν)
    (hinit : ∀ a, ν a = μ (π a) * L (π a) a) (z : Fin (m+1) → X) (b : A) :
    HasSum (fun a : Fin (m+1) → A => if (fun j => π (a j)) = z ∧
      a (Fin.last m) = b then pathWeight ν P a else 0)
      (pathWeight μ Q z * L (z (Fin.last m)) b) := by
  convert (endpoint_summable hν P hP π z b).hasSum using 1
  have he : (fun a : Fin (m+1) → A => if (fun j => π (a j)) = z ∧
      a (Fin.last m) = b then pathWeight ν P a else 0) =
      fun a => μ (z 0) * (if (fun j => π (a j)) = z ∧
        a (Fin.last m) = b then pathWeight (L (z 0)) P a else 0) := by
    funext a
    split_ifs with ha
    · rw [pathWeight, pathWeight, hinit, congrFun ha.1 0, mul_assoc]
    · rw [mul_zero]
  rw [he, tsum_mul_left, path_endpoint_link π L hL hs P Q hP hi, pathWeight, mul_assoc]

/-- The finite-observation filtering identity for a two-level Markov
process, including a strictly positive first observation time. -/
theorem fdd_endpoint_hasSum (π : A → X) (L : X → A → ℝ)
    (hL : ∀ x, CountingProbability (L x)) (hs : ∀ x a, π a ≠ x → L x a = 0)
    (P : ℝ → A → A → ℝ) (Q : ℝ → X → X → ℝ) (hP : StochasticSemigroup P)
    (hi : ∀ t : ℝ, 0 ≤ t → ∀ x b, HasSum (fun a => L x a * P t a b)
      (Q t x (π b) * L (π b) b))
    (x : X) {m : ℕ} (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (z : Fin (m+1) → X) (b : A) :
    HasSum (fun a : Fin (m+1) → A => if (fun j => π (a j)) = z ∧
      a (Fin.last m) = b then fdd P (L x) (fun i => (u i : ℝ)) a else 0)
      (fdd Q (delta x) (fun i => (u i : ℝ)) z * L (z (Fin.last m)) b) := by
  let ν (a : A) := ∑' a₀, L x a₀ * P (u 0) a₀ a
  let s (j : Fin m) : ℝ := (u j.succ : ℝ) - u j.castSucc
  have hs₀ (j : Fin m) : 0 ≤ s j :=
    sub_nonneg.mpr (show (u j.castSucc : ℝ) ≤ u j.succ from hu j.castSucc_le_succ)
  have hrow : ∀ t ≥ 0, ∀ a, CountingProbability (P t a) :=
    fun t ht a => ⟨hP.1 t ht a, hP.2.1 t ht a⟩
  rw [DetStructures.Path.fdd_delta]
  simpa only [fdd, pathWeight, s, ν] using
    path_endpoint_hasSum π L hL hs (fun j => P (s j)) (fun j => Q (s j))
      (fun j => hrow (s j) (hs₀ j)) (fun j => hi (s j) (hs₀ j))
      ν (Q (u 0) x) (countingProbability_mixture (hL x) (hrow (u 0) (u 0).2))
      (fun b => (hi (u 0) (u 0).2 x b).tsum_eq) z b

open BlockKernels Graphical.BlockDoobProjection Graphical.BlockDoobProjectionAlgebra
open AdmissibleDoobHorizon (Eigenfunction)

/-- Keep the whole final upward pair while observing only the upper rows. -/
theorem upward_endpoint_hasSum (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) {m : ℕ} (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (z : Fin (m+1) → Chamber R.lattice (n+1)) (b : UpState R n) :
    HasSum (fun a : Fin (m+1) → UpState R n => if (fun j => (a j).x) = z ∧
      a (Fin.last m) = b then fdd (upKernelH R h c) (upLink R h x) (fun i => (u i : ℝ)) a
      else 0)
      (fdd (upTopKernel R h c) (delta x) (fun i => (u i : ℝ)) z * upLink R h (z (Fin.last m)) b) := by
  apply HasSum.congr_fun (fdd_endpoint_hasSum UpState.x (upLink R h) (upLink_probability R hA.1 h he.1)
    (normalizedPairLink_support UpState.x UpState.y (linkUp R) h)
    (upKernelH R h c) (upTopKernel R h c) (upKernelH_stochasticSemigroup R hA he)
    (theorem214_joint R hA he) x u hu z b)
  intro a
  split_ifs <;> rfl

/-- Keep the whole final equal-size pair while observing only the upper rows. -/
theorem equalSize_endpoint_hasSum (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n)
    {m : ℕ} (u : Fin (m+1) → ℝ≥0) (hu : Monotone u)
    (z : Fin (m+1) → Chamber R.lattice n) (b : SameState R n) :
    HasSum (fun a : Fin (m+1) → SameState R n => if (fun j => (a j).x) = z ∧
      a (Fin.last m) = b then fdd (sameKernelH R h c) (sameLink R h x) (fun i => (u i : ℝ)) a
      else 0)
      (fdd (sameTopKernel R h c) (delta x) (fun i => (u i : ℝ)) z *
        sameLink R h (z (Fin.last m)) b) := by
  apply HasSum.congr_fun (fdd_endpoint_hasSum SameState.x (sameLink R h) (sameLink_probability R hA.1 h he.1 hf)
    (normalizedPairLink_support SameState.x SameState.y (linkSame R) h)
    (sameKernelH R h c) (sameTopKernel R h c) (sameKernelH_stochasticSemigroup R hA he)
    (theorem216_joint R hA he hf) x u hu z b)
  intro a
  split_ifs <;> rfl

end KM.GibbsFiltering
