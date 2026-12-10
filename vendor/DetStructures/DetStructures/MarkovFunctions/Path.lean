module
public import DetStructures.Gibbs.Tower

/-! Finite Markov path densities and the summability needed for projection. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.MarkovFunctions

/-- Density of a finite path with possibly different stochastic steps. -/
def pathWeight {α : Type*} {n : ℕ} (ν : α → ℝ)
    (K : Fin n → α → α → ℝ) (a : Fin (n+1) → α) : ℝ :=
  ν (a 0) * ∏ j : Fin n, K j (a j.castSucc) (a j.succ)

@[simp] theorem pathWeight_zero {α : Type*} (ν : α → ℝ)
    (K : Fin 0 → α → α → ℝ) (a : Fin 1 → α) : pathWeight ν K a = ν (a 0) := by
  simp [pathWeight]

/-- Split off the first state and first transition. -/
theorem pathWeight_cons {α : Type*} {n : ℕ} (ν : α → ℝ)
    (K : Fin (n+1) → α → α → ℝ) (a : α) (p : Fin (n+1) → α) :
    pathWeight ν K (Fin.cons a p) =
      ν a * pathWeight (K 0 a) (fun j => K j.succ) p := by
  simp only [pathWeight, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.castSucc_succ, Fin.castSucc_zero]

/-- Every finite stochastic Markov path has a normalised summable density. -/
theorem pathWeight_countingProbability {α : Type*} {n : ℕ} {ν : α → ℝ}
    (hν : CountingProbability ν) (K : Fin n → α → α → ℝ)
    (hK : ∀ j a, CountingProbability (K j a)) : CountingProbability (pathWeight ν K) := by
  induction n generalizing ν with
  | zero =>
    let e : (Fin 1 → α) ≃ α := Equiv.funUnique _ _
    have he : (fun a => ν (e a)) = pathWeight ν K := by
      funext a
      simp [e, Equiv.funUnique, Equiv.piUnique]
    rw [← he]
    exact ⟨fun a => hν.1 _, e.summable_iff.mpr hν.2.1,
      (e.tsum_eq ν).trans hν.2.2⟩
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+2) => α)
    have hcond (a : α) : CountingProbability
        (pathWeight (K 0 a) (fun j : Fin n => K j.succ)) :=
      ih (hK 0 a) _ (fun j b => hK j.succ b)
    have hj := countingProbability_joint hν hcond
    have hs : CountingProbability (fun p : α × (Fin (n+1) → α) =>
        ν p.1 * pathWeight (K 0 p.1) (fun j : Fin n => K j.succ) p.2) :=
      ⟨fun p => hj.1 p.swap, hj.2.1.prod_symm,
        (Equiv.prodComm _ _).tsum_eq _ |>.trans hj.2.2⟩
    have he : (fun p => pathWeight ν K (e p)) =
        (fun p : α × (Fin (n+1) → α) =>
          ν p.1 * pathWeight (K 0 p.1) (fun j : Fin n => K j.succ) p.2) := by
      funext p
      exact pathWeight_cons ν K p.1 p.2
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [← e.apply_symm_apply a]
      exact (congrArg (fun f => 0 ≤ f (e.symm a)) he).mpr (hs.1 _)
    · apply e.summable_iff.mp
      change Summable (fun p => pathWeight ν K (e p))
      rw [he]
      exact hs.2.1
    · rw [← e.tsum_eq (pathWeight ν K), he]
      exact hs.2.2

end DetStructures.MarkovFunctions
