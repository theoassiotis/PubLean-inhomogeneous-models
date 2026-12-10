module

public import InhomogeneousModels.LevelTiltScalar

/-! The drift separation assumptions (16)–(18) in the chamber with
indices starting at zero. -/
@[expose] public section

noncomputable section

namespace InhomogeneousModels.ConditionedSurvival

/-- The three source inequalities, one for each adjacent pair. -/
def DriftSeparation (a : Rates) (kind : LevelTiltKind) {n : ℕ} (γ : Fin (n+1) → ℝ) : Prop :=
  ∀ i : Fin n, match kind with
  | .pureBirth => a.spread < γ i.succ - γ i.castSucc
  | .bernoulli => γ i.succ / γ i.castSucc < (1 - a.upper) / (1 - a.lower)
  | .geometric => (1 + a.upper) / (1 + a.lower) < γ i.succ / γ i.castSucc

/-- Ordered drifts give strictly increasing eigenfunction nodes after
replacing λ by its negative. The Bernoulli bound follows from the
genuine stochasticity premise in Definition 2.27. -/
theorem strictMono_negativeNode (a : Rates) (kind : LevelTiltKind) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, kind.admissible (γ i))
    (hg : DriftSeparation a kind γ) (ha : kind = .bernoulli → a.upper ≤ 1) :
    StrictMono (fun i => -kind.node (γ i)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hs := hg i
  have hlu := (a.lower_le 0).trans (a.le_upper 0)
  cases kind with
  | pureBirth =>
    change a.spread < γ i.succ - γ i.castSucc at hs
    simp only [LevelTiltKind.node, neg_neg]
    linarith [a.spread_nonneg]
  | bernoulli =>
    have hU := ha rfl
    have hp := (hγ i.castSucc).1
    have hq := (hγ i.succ).1
    change γ i.succ / γ i.castSucc < (1 - a.upper) / (1 - a.lower) at hs
    have hL : a.lower < 1 := by
      refine lt_of_le_of_ne (hlu.trans hU) ?_
      intro he
      rw [he, sub_self, div_zero] at hs
      exact (not_lt_of_ge (div_pos hq hp).le) hs
    have hR : (1 - a.upper) / (1 - a.lower) ≤ 1 :=
      (div_le_one (sub_pos.mpr hL)).mpr (sub_le_sub_left hlu 1)
    have ht : γ i.succ < γ i.castSucc := (div_lt_one hp).mp (hs.trans_le hR)
    change -(1 - (γ i.castSucc)⁻¹) < -(1 - (γ i.succ)⁻¹)
    linarith [(inv_lt_inv₀ hp hq).mpr ht]
  | geometric =>
    have hp : 0 < γ i.castSucc := (show 0 < (1 : ℝ) by norm_num).trans_le (hγ i.castSucc)
    have hq : 0 < γ i.succ := (show 0 < (1 : ℝ) by norm_num).trans_le (hγ i.succ)
    change (1 + a.upper) / (1 + a.lower) < γ i.succ / γ i.castSucc at hs
    have hden : 0 < 1 + a.lower := add_pos zero_lt_one a.lowerPositive
    have hR : 1 ≤ (1 + a.upper) / (1 + a.lower) :=
      (one_le_div hden).mpr (add_le_add_right hlu 1)
    have ht : γ i.castSucc < γ i.succ := (one_lt_div hp).mp (hR.trans_lt hs)
    change -((γ i.castSucc)⁻¹ - 1) < -((γ i.succ)⁻¹ - 1)
    linarith [(inv_lt_inv₀ hq hp).mpr ht]

end InhomogeneousModels.ConditionedSurvival
