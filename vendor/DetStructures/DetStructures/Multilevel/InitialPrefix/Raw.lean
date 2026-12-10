module
public import DetStructures.Multilevel.InitialPrefix.Tower

                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel.InitialPrefix

/-- Actual raw-array pushforward of the descending tower law. -/
def rawDensity (E : Environment) (n : ℕ) (w : W n → ℝ) : State n → ℝ :=
  countingPushforward (towerState n) (towerDensity E n w)

theorem rawDensity_eq_gibbs (E : Environment) (n : ℕ)
    (w : W (n+1) → ℝ) (hw : CountingProbability w) :
    rawDensity E (n+1) w = gibbs E n (rowDensity (countingPMF w hw)) := by
  simpa only [rawDensity, countingPMF_toReal] using
    towerDensity_pushforward_gibbs E n (countingPMF w hw)

theorem rawDensity_prefix (E : Environment) (m r : ℕ) (w : W (m+r) → ℝ)
    (hw : CountingProbability w) (b : State m) :
    countingPushforward (project m) (rawDensity E (m+r) w) b =
      rawDensity E m (descend E m r w) b := by
  unfold rawDensity
  rw [MarkovFunctions.countingPushforward_comp (towerState (m+r)) (project m)
    (towerDensity_countingProbability E _ hw)]
  have he : project m ∘ towerState (m+r) = towerState m ∘ drop m r := by
    funext q
    exact (towerState_drop m r q).symm
  rw [he, ← MarkovFunctions.countingPushforward_comp (drop m r) (towerState m)
    (towerDensity_countingProbability E _ hw)]
  have hd : countingPushforward (drop m r) (towerDensity E (m+r) w) =
      towerDensity E m (descend E m r w) := by
    funext q
    exact towerDensity_drop E m r w hw q
  rw [hd]

/-- Existence here is constructive from `descend`, not an assumed Gibbs property. -/
theorem rawDensity_prefix_exists (E : Environment) (m d : ℕ) (hmd : m ≤ d)
    (w : W d → ℝ) (hw : CountingProbability w) :
    ∃ v : W m → ℝ, CountingProbability v ∧
      countingPushforward (project m) (rawDensity E d w) = rawDensity E m v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmd
  exact ⟨descend E m r w, descend_countingProbability E m r w hw,
    funext (rawDensity_prefix E m r w hw)⟩

theorem countingPushforward_snd {α β : Type*} (w : α × β → ℝ)
    (hw : CountingProbability w) (b : β) :
    countingPushforward Prod.snd w b = ∑' a, w (a,b) := by
  have hs : Summable (fun p : α × β => if p.2 = b then w p else 0) := by
    apply Summable.of_nonneg_of_le _ _ hw.2.1
    · intro p
      split_ifs <;> first | exact hw.1 p | exact le_rfl
    · intro p
      split_ifs <;> first | exact le_rfl | exact hw.1 p
  unfold countingPushforward
  trans ∑' c : β, ∑' a : α, if c = b then w (a,c) else 0
  · exact hs.tsum_prod.trans
      (Summable.tsum_comm (f := fun (a : α) (c : β) => if c = b then w (a,c) else 0) hs).symm
  · rw [tsum_eq_single b]
    · simp
    · intro c hc
      simp [hc]

theorem towerDensity_top (E : Environment) (n : ℕ) (w : W (n+1) → ℝ)
    (hw : CountingProbability w) :
    countingPushforward (fun q : ChamberTower (n+1) => q.2) (towerDensity E (n+1) w) = w := by
  funext x
  rw [countingPushforward_snd _ (towerDensity_countingProbability E _ hw)]
  change (∑' q : ChamberTower n, w x * towerDensity E n (fun y => doobLink E x.val y.val) q) = w x
  rw [tsum_mul_left, (towerDensity_countingProbability E n (linkFoundation E n x).2).2.2,
    mul_one]

theorem countingPushforward_chamber (n : ℕ) (w : W n → ℝ) (hw : CountingProbability w)
    (x : Row n) :
    countingPushforward Subtype.val w x = rowDensity (countingPMF w hw) x := by
  unfold countingPushforward
  by_cases hx : StrictMono x
  · let y : W n := ⟨x,hx⟩
    rw [tsum_eq_single y]
    · simp [y, rowDensity, hx]
    · intro z hz
      have hne : z.val ≠ x := fun h => hz (Subtype.ext h)
      simp [hne]
  · have hne (y : W n) : y.val ≠ x := fun h => hx (h ▸ y.property)
    simp [hne, rowDensity, hx]

/-- The top row of a Gibbs tower has exactly its supplied raw row density. -/
theorem rawDensity_top (E : Environment) (n : ℕ) (w : W (n+1) → ℝ)
    (hw : CountingProbability w) (x : Row (n+1)) :
    countingPushforward top (rawDensity E (n+1) w) x = rowDensity (countingPMF w hw) x := by
  unfold rawDensity
  rw [MarkovFunctions.countingPushforward_comp (towerState (n+1)) top
    (towerDensity_countingProbability E _ hw)]
  have he : top ∘ towerState (n+1) = Subtype.val ∘ (fun q : ChamberTower (n+1) => q.2) := by
    funext q
    exact towerState_top n q
  rw [he, ← MarkovFunctions.countingPushforward_comp
    (fun q : ChamberTower (n+1) => q.2) Subtype.val
    (towerDensity_countingProbability E _ hw), towerDensity_top E n w hw]
  exact countingPushforward_chamber (n+1) w hw x

theorem gibbs_top (E : Environment) (n : ℕ) (μ : PMF (W (n+1))) (x : Row (n+1)) :
    countingPushforward top (gibbs E n (rowDensity μ)) x = rowDensity μ x := by
  have hraw : rawDensity E (n+1) (fun y => (μ y).toReal) = gibbs E n (rowDensity μ) :=
    towerDensity_pushforward_gibbs E n μ
  rw [← hraw, rawDensity_top E n _ (pmf_toReal_countingProbability μ)]
  by_cases hx : StrictMono x <;> simp [rowDensity, hx]

end DetStructures.Multilevel.InitialPrefix
