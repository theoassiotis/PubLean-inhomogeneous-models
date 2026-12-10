module

public import InhomogeneousModels.AztecShuffleTower

/-! A deterministic realization of the actual shuffle by independent
pair-creation marks, and its exact finite weighted pushforward. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def localNext : LocalState → PairDirection → LocalState
  | .empty, p => .pair p
  | .single s, _ => .single (opposite s)
  | .pair _, _ => .empty

theorem localNext_related (u : LocalState) (p : PairDirection) : Related u (localNext u p) := by
  cases u <;> simp [localNext,Related]

def pairProbability (w : CellWeight) (p : PairDirection) : ℝ := pairWeight w p / cellFactor w

theorem pairProbability_pos (w : CellWeight) (hw : ∀ s, 0 < w s) (p : PairDirection) :
    0 < pairProbability w p := div_pos (pairWeight_pos w hw p) (cellFactor_pos w hw)

theorem pairProbability_sum (w : CellWeight) (hw : ∀ s, 0 < w s) :
    (∑ p, pairProbability w p) = 1 := by
  change (∑ p ∈ ({.westEast,.northSouth} : Finset PairDirection), pairProbability w p) = 1
  simp [pairProbability]
  rw [← add_div,← cellFactor,div_self (cellFactor_pos w hw).ne']

theorem pairProbability_westEast {N : ℕ} (W : Weighting N) (q : Square N) :
    pairProbability (targetCells W q) .westEast = squareProbability W q :=
  localKernel_empty_westEast W q

theorem pairProbability_northSouth {N : ℕ} {W : Weighting N} (hW : Positive W) (q : Square N) :
    pairProbability (targetCells W q) .northSouth = 1 - squareProbability W q :=
  localKernel_empty_northSouth hW q

theorem localKernel_eq_mark_sum (w : CellWeight) (hw : ∀ s, 0 < w s) (u v : LocalState) :
    localKernel w u v = ∑ p, if localNext u p = v then pairProbability w p else 0 := by
  cases u with
  | empty => cases v <;> simp [localKernel,localNext,pairProbability,eq_comm]
  | single s =>
    by_cases hv : v = .single (opposite s)
    · subst v
      simp only [localKernel,localNext,ite_eq_left rfl]
      exact (pairProbability_sum w hw).symm
    · simp [localKernel,localNext,hv,Ne.symm hv]
  | pair p =>
    by_cases hv : v = .empty
    · subst v
      simp only [localKernel,localNext,ite_eq_left rfl]
      exact (pairProbability_sum w hw).symm
    · simp [localKernel,localNext,hv,Ne.symm hv]

def realizeShuffle {N : ℕ} (d : DimerCover N) (marks : Square (N+1) → PairDirection) :
    DimerCover (N+1) :=
  Classical.choose (forward_closure N d (fun q => localNext (oldEncoding d q) (marks q))
    (fun q => localNext_related _ _))

theorem realizeShuffle_encoding {N : ℕ} (d : DimerCover N) (marks : Square (N+1) → PairDirection) :
    newEncoding (realizeShuffle d marks) = fun q => localNext (oldEncoding d q) (marks q) :=
  Classical.choose_spec (forward_closure N d (fun q => localNext (oldEncoding d q) (marks q))
    (fun q => localNext_related _ _))

theorem realizeShuffle_related {N : ℕ} (d : DimerCover N) (marks : Square (N+1) → PairDirection)
    (q : Square (N+1)) : Related (oldEncoding d q) (newEncoding (realizeShuffle d marks) q) := by
  rw [realizeShuffle_encoding]
  exact localNext_related _ _

theorem realizeShuffle_pair_mark {N : ℕ} (d : DimerCover N)
    (marks : Square (N+1) → PairDirection) (q : Square (N+1)) (p : PairDirection)
    (h : newEncoding (realizeShuffle d marks) q = .pair p) : marks q = p := by
  rw [realizeShuffle_encoding] at h
  cases hu : oldEncoding d q <;> simp_all [localNext]

def markMass {N : ℕ} (W : Weighting (N+1)) (marks : Square (N+1) → PairDirection) : ℝ :=
  ∏ q, pairProbability (targetCells W q) (marks q)

theorem markMass_pos {N : ℕ} {W : Weighting (N+1)} (hW : Positive W)
    (marks : Square (N+1) → PairDirection) : 0 < markMass W marks :=
  Finset.prod_pos (fun q _ => pairProbability_pos _ (targetCells_pos hW q) _)

theorem markMass_sum {N : ℕ} {W : Weighting (N+1)} (hW : Positive W) :
    (∑ marks, markMass W marks) = 1 := by
  unfold markMass
  rw [← Fintype.prod_sum]
  simp_rw [pairProbability_sum _ (targetCells_pos hW _)]
  simp

/-- Pushforward of independent creation marks is exactly the actual cover
shuffle kernel. Marks on forced cells integrate out, rather than requiring
a separate probabilistic realization premise. -/
theorem markMass_pushforward {N : ℕ} {W : Weighting (N+1)} (hW : Positive W)
    (d : DimerCover N) (e : DimerCover (N+1)) :
    (∑ marks, if realizeShuffle d marks = e then markMass W marks else 0) = shuffleKernel W d e := by
  unfold shuffleKernel
  simp_rw [localKernel_eq_mark_sum _ (targetCells_pos hW _)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro marks _
  have he : realizeShuffle d marks = e ↔
      ∀ q, localNext (oldEncoding d q) (marks q) = newEncoding e q := by
    rw [← funext_iff,← realizeShuffle_encoding]
    exact ⟨congrArg newEncoding,fun h => newEncoding_injective (N+1) h⟩
  by_cases hm : realizeShuffle d marks = e
  · rw [if_pos hm]
    unfold markMass
    apply Finset.prod_congr rfl
    intro q _
    rw [if_pos ((he.mp hm) q)]
  · rw [if_neg hm]
    symm
    have hn : ¬ ∀ q, localNext (oldEncoding d q) (marks q) = newEncoding e q :=
      fun h => hm (he.mpr h)
    push Not at hn
    obtain ⟨q,hq⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

end InhomogeneousModels.AztecShuffle
