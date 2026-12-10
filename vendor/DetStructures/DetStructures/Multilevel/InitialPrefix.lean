module
public import DetStructures.Multilevel.InitialPrefix.Raw

/-! Initial Gibbs prefixes and the actual row marginals in Proposition 2.22.
The construction uses only the descending tower law, before any evolution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel.InitialPrefix

/-- The lower square prefix has a Gibbs law for an actually constructed top PMF. -/
theorem prefix_gibbs_exists (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (k : Fin (N+1)) :
    ∃ η : PMF (W (k.val+1)),
      countingPushforward (project (k.val+1)) (gibbs E N (rowDensity μ)) =
        gibbs E k.val (rowDensity η) := by
  obtain ⟨v, hv, he⟩ := rawDensity_prefix_exists E (k.val+1) (N+1)
    (Nat.succ_le_of_lt k.isLt) (fun y => (μ y).toReal) (pmf_toReal_countingProbability μ)
  refine ⟨countingPMF v hv, ?_⟩
  have hs : rawDensity E (N+1) (fun y => (μ y).toReal) = gibbs E N (rowDensity μ) :=
    towerDensity_pushforward_gibbs E N μ
  rw [hs, rawDensity_eq_gibbs E k.val v hv] at he
  exact he

/-- Reading the top of a lower square is exactly reading that row of the original square. -/
theorem top_project {N : ℕ} (a : State N) (k : ℕ) :
    top (project (k+1) a) = row a k := by
  funext i
  exact entry_project a (Nat.lt_succ_self k) i.isLt

/-- The PMF arising from the prefix construction has precisely the literal
`initialRow` density, including its zero extension off the strict chamber. -/
theorem initialRow_eq_of_prefix (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (k : Fin (N+1)) (η : PMF (W (k.val+1)))
    (hη : countingPushforward (project (k.val+1)) (gibbs E N (rowDensity μ)) =
      gibbs E k.val (rowDensity η)) :
    initialRow E N μ k = rowDensity η := by
  funext x
  have h := MarkovFunctions.countingPushforward_comp (project (k.val+1)) top
    (gibbs_countingProbability E N μ) x
  rw [hη, gibbs_top E k.val η x] at h
  have he : top ∘ project (k.val+1) = (fun a : State (N+1) => row a k.val) := by
    funext a
    exact top_project a k.val
  rw [he] at h
  calc
    initialRow E N μ k x =
        countingPushforward (fun a : State (N+1) => row a k.val) (gibbs E N (rowDensity μ)) x := by
      unfold initialRow countingPushforward
      apply tsum_congr
      intro a
      by_cases hh : row a k.val = x <;> simp [hh]
    _ = rowDensity η x := h.symm

/-- The initial row marginal on its chamber is a genuine counting probability. -/
theorem initialRow_countingProbability (E : Environment) (N : ℕ)
    (μ : PMF (W (N+1))) (k : Fin (N+1)) :
    CountingProbability (fun y : W (k.val+1) => initialRow E N μ k y.val) := by
  obtain ⟨η, hη⟩ := prefix_gibbs_exists E N μ k
  have he := initialRow_eq_of_prefix E N μ k η hη
  have hf : (fun y : W (k.val+1) => initialRow E N μ k y.val) = (fun y => (η y).toReal) := by
    funext y
    simp only [he, rowDensity, y.property, ↓reduceDIte]
  rw [hf]
  exact pmf_toReal_countingProbability η

/-- The actual PMF of the initial row, formed from its proved counting density. -/
def initialRowPMF (E : Environment) (N : ℕ) (μ : PMF (W (N+1))) (k : Fin (N+1)) :
    PMF (W (k.val+1)) :=
  countingPMF (fun y => initialRow E N μ k y.val) (initialRow_countingProbability E N μ k)

@[simp] theorem initialRowPMF_toReal (E : Environment) (N : ℕ)
    (μ : PMF (W (N+1))) (k : Fin (N+1)) (y : W (k.val+1)) :
    (initialRowPMF E N μ k y).toReal = initialRow E N μ k y.val :=
  countingPMF_toReal _ _ _

theorem rowDensity_initialRowPMF (E : Environment) (N : ℕ)
    (μ : PMF (W (N+1))) (k : Fin (N+1)) :
    rowDensity (initialRowPMF E N μ k) = initialRow E N μ k := by
  obtain ⟨η, hη⟩ := prefix_gibbs_exists E N μ k
  have he := initialRow_eq_of_prefix E N μ k η hη
  funext x
  by_cases hx : StrictMono x
  · simp [rowDensity, hx]
  · simp [rowDensity, hx, he]

/-- Exact initial prefix identity in Proposition 2.22, with its literal row marginal. -/
theorem initial_prefix (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (k : Fin (N+1)) (b : State (k.val+1)) :
    countingPushforward (project (k.val+1)) (gibbs E N (rowDensity μ)) b =
      gibbs E k.val (initialRow E N μ k) b := by
  obtain ⟨η, hη⟩ := prefix_gibbs_exists E N μ k
  rw [initialRow_eq_of_prefix E N μ k η hη]
  exact congrFun hη b

/-- The prefix identity is a genuine summation, not a totalised divergent `tsum`. -/
theorem initial_prefix_hasSum (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (k : Fin (N+1)) (b : State (k.val+1)) :
    HasSum (fun a : State (N+1) => if project (k.val+1) a = b then
      gibbs E N (rowDensity μ) a else 0) (gibbs E k.val (initialRow E N μ k) b) := by
  have hw := gibbs_countingProbability E N μ
  have hs : Summable (fun a : State (N+1) => if project (k.val+1) a = b then
      gibbs E N (rowDensity μ) a else 0) := by
    apply Summable.of_nonneg_of_le _ _ hw.2.1
    · intro a
      split_ifs <;> first | exact hw.1 a | exact le_rfl
    · intro a
      split_ifs <;> first | exact le_rfl | exact hw.1 a
  apply hs.hasSum_iff.mpr
  calc
    (∑' a : State (N+1), if project (k.val+1) a = b then
        gibbs E N (rowDensity μ) a else 0) =
        countingPushforward (project (k.val+1)) (gibbs E N (rowDensity μ)) b := by
      unfold countingPushforward
      apply tsum_congr
      intro a
      by_cases hh : project (k.val+1) a = b <;> simp [hh]
    _ = _ := initial_prefix E N μ k b

end DetStructures.Multilevel.InitialPrefix
