module

public import InhomogeneousModels.LevelDiscreteArray

/-! The uniform assumptions (24) and (25) for site-and-level
environments. Bernoulli uses the field directly and geometric uses
the odds parameter, so one unit step has the literal source trials. -/
@[expose] public section

open Set
noncomputable section

namespace InhomogeneousModels.HeightDuality

/-- Condition (24), using explicit uniform lower and upper witnesses. -/
def ContinuousEnvironment (θ : ℕ → ℕ → ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ ∀ x n, l ≤ θ x n ∧ θ x n ≤ u

/-- Condition (25), with the uniform upper witness strictly below one. -/
def DiscreteEnvironment (θ : ℕ → ℕ → ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ u < 1 ∧ ∀ x n, l ≤ θ x n ∧ θ x n ≤ u

theorem continuousEnvironment_iff_inf_pos (θ : ℕ → ℕ → ℝ) :
    ContinuousEnvironment θ ↔
      let r := Set.range (fun q : ℕ × ℕ => θ q.1 q.2)
      BddBelow r ∧ BddAbove r ∧ 0 < sInf r := by
  constructor
  · rintro ⟨l,u,hl,hθ⟩
    refine ⟨⟨l,?_⟩,⟨u,?_⟩,?_⟩
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      exact (hθ i j).1
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      exact (hθ i j).2
    · exact hl.trans_le (le_csInf (Set.range_nonempty _) (by
        rintro _ ⟨⟨i,j⟩,rfl⟩
        exact (hθ i j).1))
  · rintro ⟨hl,hu,hpos⟩
    refine ⟨_,sSup (Set.range (fun q : ℕ × ℕ => θ q.1 q.2)),hpos,fun i j => ⟨?_,?_⟩⟩
    · exact csInf_le hl (Set.mem_range_self (i,j))
    · exact le_csSup hu (Set.mem_range_self (i,j))

theorem discreteEnvironment_iff_inf_sup (θ : ℕ → ℕ → ℝ) :
    DiscreteEnvironment θ ↔
      let r := Set.range (fun q : ℕ × ℕ => θ q.1 q.2)
      BddBelow r ∧ BddAbove r ∧ 0 < sInf r ∧ sSup r < 1 := by
  constructor
  · rintro ⟨l,u,hl,hu,hθ⟩
    have h := (continuousEnvironment_iff_inf_pos θ).mp ⟨l,u,hl,hθ⟩
    refine ⟨h.1,h.2.1,h.2.2,?_⟩
    exact (csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact (hθ i j).2)).trans_lt hu
  · rintro ⟨hl,hu,hpos,hlt⟩
    refine ⟨_,_,hpos,hlt,fun i j => ⟨?_,?_⟩⟩
    · exact csInf_le hl (Set.mem_range_self (i,j))
    · exact le_csSup hu (Set.mem_range_self (i,j))

theorem ContinuousEnvironment.transpose {θ : ℕ → ℕ → ℝ} (h : ContinuousEnvironment θ) :
    ContinuousEnvironment (fun x n => θ n x) := by
  obtain ⟨l,u,hl,hθ⟩ := h
  exact ⟨l,u,hl,fun x n => hθ n x⟩

theorem DiscreteEnvironment.transpose {θ : ℕ → ℕ → ℝ} (h : DiscreteEnvironment θ) :
    DiscreteEnvironment (fun x n => θ n x) := by
  obtain ⟨l,u,hl,hu,hθ⟩ := h
  exact ⟨l,u,hl,hu,fun x n => hθ n x⟩

theorem DiscreteEnvironment.continuous {θ : ℕ → ℕ → ℝ} (h : DiscreteEnvironment θ) :
    ContinuousEnvironment θ := by
  obtain ⟨l,u,hl,_,hθ⟩ := h
  exact ⟨l,u,hl,hθ⟩

theorem DiscreteEnvironment.site_pos_lt_one {θ : ℕ → ℕ → ℝ} (h : DiscreteEnvironment θ)
    (x n : ℕ) : 0 < θ x n ∧ θ x n < 1 := by
  obtain ⟨l,u,hl,hu,hθ⟩ := h
  exact ⟨hl.trans_le (hθ x n).1,(hθ x n).2.trans_lt hu⟩

private theorem environment_level_bounds (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ) (n : ℕ) :
    ∃ l u : ℝ, 0 < l ∧ ∀ x, l ≤ θ x n ∧ θ x n ≤ u := by
  obtain ⟨l,u,hl,hθ⟩ := h
  exact ⟨l,u,hl,fun x => hθ x n⟩

/-- The literal rates at physical site x and zero-based level n. -/
def environmentRates (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ) (n : ℕ) : Rates where
  atSite x := θ x n
  boundedBelow := by
    obtain ⟨l,u,hl,hθ⟩ := environment_level_bounds θ h n
    exact ⟨l, by rintro _ ⟨x,rfl⟩; exact (hθ x).1⟩
  boundedAbove := by
    obtain ⟨l,u,hl,hθ⟩ := environment_level_bounds θ h n
    exact ⟨u, by rintro _ ⟨x,rfl⟩; exact (hθ x).2⟩
  lowerPositive := by
    obtain ⟨l,u,hl,hθ⟩ := environment_level_bounds θ h n
    exact hl.trans_le (le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨x,rfl⟩
      exact (hθ x).1))

@[simp] theorem environmentRates_atSite (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ)
    (x n : ℕ) : (environmentRates θ h n).atSite x = θ x n := rfl

theorem environmentRates_upper_of_le (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ)
    {u : ℝ} (hθ : ∀ x n, θ x n ≤ u) (n : ℕ) :
    (environmentRates θ h n).upper ≤ u := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact hθ x n

theorem environmentRates_uniform_upper (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, (environmentRates θ h n).upper ≤ R := by
  have hh := h
  obtain ⟨l,u,hl,hθ⟩ := hh
  exact ⟨u,(hl.trans_le ((hθ 0 0).1.trans (hθ 0 0).2)).le,
    fun n => environmentRates_upper_of_le θ h (fun x n => (hθ x n).2) n⟩

/-- The actual Bernoulli step uses alpha one and the source probabilities. -/
theorem bernoulliEnvironment_admissible (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ) :
    LevelDiscreteArray.Admissible (environmentRates θ h.continuous) (.bernoulli 1) := by
  intro n
  refine ⟨zero_le_one,?_⟩
  apply (one_le_inv₀ ((environmentRates θ h.continuous n).upper_pos)).mpr
  exact environmentRates_upper_of_le θ h.continuous
    (fun x n => (h.site_pos_lt_one x n).2.le) n

private theorem odds_mono {p q : ℝ} (hp : p < 1) (hq : q < 1) (hle : p ≤ q) :
    p / (1-p) ≤ q / (1-q) := by
  apply (div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)).mpr
  nlinarith

theorem odds_environment {θ : ℕ → ℕ → ℝ} (h : DiscreteEnvironment θ) :
    ContinuousEnvironment (fun x n => θ x n / (1-θ x n)) := by
  obtain ⟨l,u,hl,hu,hθ⟩ := h
  have hlt : l < 1 := ((hθ 0 0).1.trans (hθ 0 0).2).trans_lt hu
  refine ⟨l/(1-l),u/(1-u),div_pos hl (sub_pos.mpr hlt), fun x n => ?_⟩
  have hi := (hθ x n).2.trans_lt hu
  exact ⟨odds_mono hlt hi (hθ x n).1,odds_mono hi hu (hθ x n).2⟩

/-- The actual geometric step uses beta one and these odds at each site. -/
def geometricEnvironmentRates (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ) : ℕ → Rates :=
  environmentRates (fun x n => θ x n / (1-θ x n)) (odds_environment h)

@[simp] theorem geometricEnvironmentRates_atSite (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x n : ℕ) : (geometricEnvironmentRates θ h n).atSite x = θ x n / (1-θ x n) := rfl

theorem geometricEnvironment_pass (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x n : ℕ) :
    (geometricEnvironmentRates θ h n).atSite x /
      (1 + (geometricEnvironmentRates θ h n).atSite x) = θ x n := by
  have hp := (sub_pos.mpr (h.site_pos_lt_one x n).2).ne'
  simp only [geometricEnvironmentRates_atSite]
  field_simp [hp]
  ring

theorem geometricEnvironment_stop (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x n : ℕ) :
    1 / (1 + (geometricEnvironmentRates θ h n).atSite x) = 1 - θ x n := by
  have hp := (sub_pos.mpr (h.site_pos_lt_one x n).2).ne'
  simp only [geometricEnvironmentRates_atSite]
  field_simp [hp]
  ring

end InhomogeneousModels.HeightDuality
