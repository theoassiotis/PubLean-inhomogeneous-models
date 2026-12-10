module
public import DetStructures.Multilevel.Evolution.Support

/-! Whole-path lower-square projection, before invoking any array intertwining. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel.Evolution

/-- The checked raw-array projection identity has an actual fibre sum. -/
theorem pushBlock_projection_hasSum (E : Environment) {M N : ℕ} (hMN : M ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (a : State N) (b : State M) :
    HasSum (fun a' : State N => if project M a' = b then pushBlock E N t a a' else 0)
      (pushBlock E M t (project M a) b) := by
  have hw := pushBlock_countingProbability E N t ht a
  have hs : Summable (fun a' : State N => if project M a' = b then pushBlock E N t a a' else 0) := by
    apply Summable.of_nonneg_of_le _ _ hw.2.1
    · intro a'
      split_ifs <;> first | exact hw.1 a' | exact le_rfl
    · intro a'
      split_ifs <;> first | exact le_rfl | exact hw.1 a'
  apply hs.hasSum_iff.mpr
  calc
    (∑' a' : State N, if project M a' = b then pushBlock E N t a a' else 0) =
        countingPushforward (project M) (pushBlock E N t a) b := by
      unfold countingPushforward
      apply tsum_congr
      intro a'
      by_cases hh : project M a' = b <;> simp [hh]
    _ = _ := pushBlock_projection hMN E t ht a b

/-- The full lower-prefix path law, with the literal initial-row PMF supplied
by the independently proved initial prefix identity. -/
theorem prefix_path_fdd (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (k : Fin (N+1)) (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times) :
    countingPushforward
      (fun a : Fin (m+1) → State (N+1) => fun j => project (k.val+1) (a j))
      (fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times) =
      fdd (pushBlock E (k.val+1))
        (gibbs E k.val (rowDensity (InitialPrefix.initialRowPMF E N μ k))) times := by
  have hi : countingPushforward (project (k.val+1)) (gibbs E N (rowDensity μ)) =
      gibbs E k.val (rowDensity (InitialPrefix.initialRowPMF E N μ k)) := by
    rw [InitialPrefix.rowDensity_initialRowPMF]
    funext b
    exact InitialPrefix.initial_prefix E N μ k b
  funext b
  have h := MarkovFunctions.fdd_projection_lumping (project (k.val+1))
    (pushBlock E (N+1)) (pushBlock E (k.val+1))
    (pushBlock_countingProbability E (N+1)) (pushBlock_countingProbability E (k.val+1))
    (fun t ht a b => by
      convert pushBlock_projection_hasSum E (Nat.succ_le_of_lt k.isLt) t ht a b using 1
      funext a'
      by_cases hh : project (k.val+1) a' = b <;> simp [hh])
    (gibbs_countingProbability E N μ) m times htimes hmono b
  rw [hi] at h
  convert h using 1
  unfold countingPushforward
  apply tsum_congr
  intro a
  by_cases hh : (fun j => project (k.val+1) (a j)) = b <;> simp [hh]

end DetStructures.Multilevel.Evolution
