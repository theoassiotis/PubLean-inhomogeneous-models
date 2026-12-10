module

public import InhomogeneousModels.HeightDualityDiscreteWindowPathColumns
public import DetStructures.Uniformization.Lumping
public import InhomogeneousModels.HeightDualityBirthWindowGenerator

/-! Exact stochastic window/overflow kernel of the actual discrete update.
The live-to-live entries are the selectedColumnMass source marginal. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityDiscreteWindowPath
open HeightDuality HeightDualityBirthWindow

abbrev WindowState (K L D : ℕ) := Option (Window K L D)

/-- Canonical live rows are actual pushforwards; overflow is absorbing. -/
def kernel (b : ℕ → Rates) (step : DiscreteStep) {K L D N : ℕ} (hN : K+L ≤ N) :
    WindowState K L D → WindowState K L D → ℝ
  | none,v => DetStructures.delta none v
  | some u,v => DetStructures.countingPushforward (observe (D:=D) hN)
      (LevelDiscreteArray.mass b step (u.extend.val.truncate N)) v

theorem kernel_countingProbability (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {K L D N : ℕ} (hN : K+L ≤ N) (u : WindowState K L D) :
    DetStructures.CountingProbability (kernel b step hN u) := by
  cases u with
  | none => exact DetStructures.delta_countingProbability none
  | some u =>
    have he : kernel b step hN (some u) = DetStructures.countingPushforward (observe (D:=D) hN)
        (LevelDiscreteArray.mass b step (u.extend.val.truncate N)) := by
      funext v
      rfl
    rw [he]
    exact DetStructures.countingPushforward_countingProbability (observe (D:=D) hN)
      (LevelDiscreteArray.countingProbability b step hs (u.extend.val.truncate N))

/-- Literal live-to-live formula on the same-depth canonical stable extensions. -/
theorem kernel_some_some (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {K L D N : ℕ} (hN : K+L ≤ N) (u v : Window K L D) :
    kernel b step hN (some u) (some v) =
      selectedColumnMass b step K N (u.extend.val.truncate N).val (v.extend.val.truncate N).val :=
  by simpa only [kernel] using live_target_pushforward hN b step hs (u.extend.val.truncate N) v

/-- Observing any actual old array gives the same stochastic row as observing
its canonical first-column extension. In particular cemetery cannot return live. -/
theorem oneStep_projection (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {K L D N : ℕ} (hN : K+L ≤ N)
    (x : Array N) (v : WindowState K L D) :
    DetStructures.countingPushforward (observe (D:=D) hN) (LevelDiscreteArray.mass b step x) v =
      kernel b step hN (observe hN x) v := by
  cases hx : observe (D:=D) hN x with
  | none =>
    have hz (y : Array N) (hy : observe (D:=D) hN y ≠ none) : LevelDiscreteArray.mass b step x y = 0 := by
      by_contra hm
      exact hy (observe_none_of_le hN (mass_mono_of_ne_zero b step x y hm) hx)
    cases v with
    | none =>
      rw [show kernel b step hN none none = 1 by simp [kernel,DetStructures.delta]]
      unfold DetStructures.countingPushforward
      trans ∑' y : Array N, LevelDiscreteArray.mass b step x y
      · apply tsum_congr
        intro y
        by_cases hy : observe (D:=D) hN y = none <;> simp [hy,hz y]
      · exact (LevelDiscreteArray.countingProbability b step hs x).2.2
    | some v =>
      rw [show kernel b step hN none (some v) = 0 by simp [kernel,DetStructures.delta]]
      unfold DetStructures.countingPushforward
      trans ∑' _y : Array N, (0:ℝ)
      · apply tsum_congr
        intro y
        by_cases hy : observe (D:=D) hN y = some v
        · have hn : observe (D:=D) hN y ≠ none := by rw [hy]; simp
          simp only [hy,ite_true,hz y hn]
        · simp only [hy,ite_false]
      · exact tsum_zero
  | some u =>
    have hlive (w : Window K L D) :
        DetStructures.countingPushforward (observe (D:=D) hN) (LevelDiscreteArray.mass b step x) (some w) =
        DetStructures.countingPushforward (observe (D:=D) hN)
          (LevelDiscreteArray.mass b step (u.extend.val.truncate N)) (some w) := by
      calc
        _ = selectedColumnMass b step K N x.val (w.extend.val.truncate N).val :=
          live_target_pushforward hN b step hs x w
        _ = selectedColumnMass b step K N (u.extend.val.truncate N).val (w.extend.val.truncate N).val :=
          selectedColumnMass_eq_of_columnsAgree b step K
            ((observe_some_iff_columnsAgree hN x u).1 hx) (fun _ _ _ => rfl)
        _ = _ := (live_target_pushforward hN b step hs (u.extend.val.truncate N) w).symm
    change DetStructures.countingPushforward (observe (D:=D) hN) (LevelDiscreteArray.mass b step x) v =
      DetStructures.countingPushforward (observe (D:=D) hN)
        (LevelDiscreteArray.mass b step (u.extend.val.truncate N)) v
    cases v with
    | some v => exact hlive v
    | none =>
      have h₁ := (DetStructures.countingPushforward_countingProbability (observe (D:=D) hN)
        (LevelDiscreteArray.countingProbability b step hs x)).2.2
      have h₂ := (DetStructures.countingPushforward_countingProbability (observe (D:=D) hN)
        (LevelDiscreteArray.countingProbability b step hs (u.extend.val.truncate N))).2.2
      rw [tsum_fintype,Fintype.sum_option] at h₁ h₂
      simp_rw [hlive] at h₁
      linarith

/-- The projected one-step density has a genuine sum under the actual law. -/
theorem oneStep_hasSum (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {K L D N : ℕ} (hN : K+L ≤ N)
    (x : Array N) (v : WindowState K L D) :
    HasSum (fun y : Array N => if observe hN y = v then LevelDiscreteArray.mass b step x y else 0)
      (kernel b step hN (observe hN x) v) := by
  have hp := LevelDiscreteArray.countingProbability b step hs x
  have hs' : Summable (fun y : Array N => if observe hN y = v then LevelDiscreteArray.mass b step x y else 0) :=
    hp.2.1.of_nonneg_of_le (fun y => by split_ifs; exact hp.1 y; exact le_rfl)
      (fun y => by split_ifs; exact le_rfl; exact hp.1 y)
  apply hs'.hasSum_iff.mpr
  calc
    _ = DetStructures.countingPushforward (observe hN) (LevelDiscreteArray.mass b step x) v := by
      unfold DetStructures.countingPushforward
      apply tsum_congr
      intro y
      by_cases hy : observe hN y = v <;> simp [hy]
    _ = _ := oneStep_projection b step hs hN x v

@[simp] theorem kernel_none (b : ℕ → Rates) (step : DiscreteStep) {K L D N : ℕ}
    (hN : K+L ≤ N) (v : WindowState K L D) : kernel b step hN none v = DetStructures.delta none v := rfl

/-- Exact overflow mass obtained from the stochastic live row. -/
theorem kernel_some_none (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {K L D N : ℕ} (hN : K+L ≤ N) (u : Window K L D) :
    kernel b step hN (some u) none = 1-∑ v : Window K L D, kernel b step hN (some u) (some v) := by
  have h := (kernel_countingProbability b step hs hN (some u)).2.2
  rw [tsum_fintype,Fintype.sum_option] at h
  linarith

def transition (b : ℕ → Rates) (step : DiscreteStep) {K L D N : ℕ} (hN : K+L ≤ N)
    (s t : ℕ) : WindowState K L D → WindowState K L D → ℝ :=
  DetStructures.matrixPower (kernel b step hN) (t-s)

theorem matrixPower_projection (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) {K L D N : ℕ} (hN : K+L ≤ N)
    (m : ℕ) (x : Array N) (v : WindowState K L D) :
    DetStructures.countingPushforward (observe (D:=D) hN)
      (DetStructures.matrixPower (LevelDiscreteArray.mass b step) m x) v =
      DetStructures.matrixPower (kernel b step hN) m (observe hN x) v :=
  DetStructures.matrixPower_lumping (LevelDiscreteArray.countingProbability b step hs)
    (kernel_countingProbability b step hs hN) (observe hN) (oneStep_projection b step hs hN) m x v

end InhomogeneousModels.HeightDualityDiscreteWindowPath
