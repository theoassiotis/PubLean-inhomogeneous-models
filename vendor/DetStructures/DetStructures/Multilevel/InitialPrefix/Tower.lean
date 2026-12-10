module
public import DetStructures.MarkovFunctions.Lumping
public import DetStructures.Gibbs

/-! Marginals of the actual descending chamber-tower probability. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel.InitialPrefix

/-- Turn an already proved counting probability into an actual PMF. -/
def countingPMF {α : Type*} (w : α → ℝ) (hw : CountingProbability w) : PMF α :=
  ⟨fun a => ENNReal.ofReal (w a), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hw.1 hw.2.1, hw.2.2, ENNReal.ofReal_one]⟩

@[simp] theorem countingPMF_toReal {α : Type*} (w : α → ℝ)
    (hw : CountingProbability w) (a : α) :
    (countingPMF w hw a).toReal = w a := ENNReal.toReal_ofReal (hw.1 a)

/-- Remove `r` top rows from a chamber tower. -/
def drop (m : ℕ) : (r : ℕ) → ChamberTower (m+r) → ChamberTower m
  | 0 => fun q => q
  | r+1 => fun q => drop m r q.1

/-- The actual iterated mixture of links giving the retained top-row law. -/
def descend (E : Environment) (m : ℕ) : (r : ℕ) → (W (m+r) → ℝ) → W m → ℝ
  | 0, w => w
  | r+1, w => descend E m r (fun y => ∑' x : W (m+r+1), w x * doobLink E x.val y.val)

theorem descend_countingProbability (E : Environment) (m r : ℕ)
    (w : W (m+r) → ℝ) (hw : CountingProbability w) :
    CountingProbability (descend E m r w) := by
  induction r with
  | zero => exact hw
  | succ r ih =>
    exact ih _ (countingProbability_mixture hw (fun x => (linkFoundation E (m+r) x).2))

theorem towerState_drop (m r : ℕ) (q : ChamberTower (m+r)) :
    towerState m (drop m r q) = project m (towerState (m+r) q) := by
  induction r with
  | zero =>
    funext i j
    simp [drop, project, entry, i.isLt, j.isLt]
  | succ r ih =>
    change towerState m (drop m r q.1) = project m (stack (towerState (m+r) q.1) q.2.val)
    rw [ih]
    rw [← project_project (Nat.le_add_right m r) (stack (towerState (m+r) q.1) q.2.val),
      project_stack]

theorem towerDensity_factor (E : Environment) (n : ℕ) (w : W n → ℝ)
    (q : ChamberTower n) :
    towerDensity E n w q = w (towerTop n q) * towerDensity E n (fun _ => 1) q := by
  cases n <;> simp [towerDensity, towerTop]

theorem towerDensity_mixture (E : Environment) (n : ℕ) {ι : Type*}
    (w : ι → ℝ) (K : ι → W n → ℝ) (q : ChamberTower n) :
    towerDensity E n (fun y => ∑' i, w i * K i y) q =
      ∑' i, w i * towerDensity E n (K i) q := by
  rw [towerDensity_factor E n (fun y => ∑' i, w i * K i y) q, ← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [towerDensity_factor E n (K i) q]
  ring

/-- The first component of a summable joint density has its genuine fibre sum. -/
theorem countingPushforward_fst {α β : Type*} (w : α × β → ℝ)
    (hw : CountingProbability w) (a : α) :
    countingPushforward Prod.fst w a = ∑' b, w (a,b) := by
  have hs : Summable (fun p : α × β => if p.1 = a then w p else 0) := by
    apply Summable.of_nonneg_of_le _ _ hw.2.1
    · intro p
      split_ifs <;> first | exact hw.1 p | exact le_rfl
    · intro p
      split_ifs <;> first | exact le_rfl | exact hw.1 p
  unfold countingPushforward
  rw [hs.tsum_prod]
  rw [tsum_eq_single a]
  · simp
  · intro c hc
    simp [hc]

/-- Dropping one top row preserves the actual tower form. -/
theorem towerDensity_drop_one (E : Environment) (n : ℕ) (w : W (n+1) → ℝ)
    (hw : CountingProbability w) (q : ChamberTower n) :
    countingPushforward Prod.fst (towerDensity E (n+1) w) q =
      towerDensity E n (fun y => ∑' x : W (n+1), w x * doobLink E x.val y.val) q := by
  rw [countingPushforward_fst _ (towerDensity_countingProbability E _ hw),
    towerDensity_mixture]
  rfl

/-- Every lower prefix has a Gibbs tower law with its actual descended top law. -/
theorem towerDensity_drop (E : Environment) (m r : ℕ) (w : W (m+r) → ℝ)
    (hw : CountingProbability w) (q : ChamberTower m) :
    countingPushforward (drop m r) (towerDensity E (m+r) w) q =
      towerDensity E m (descend E m r w) q := by
  induction r with
  | zero =>
    simp [countingPushforward, drop, descend]
  | succ r ih =>
    let V : ChamberTower (m+r) × W (m+r+1) → ℝ := fun p =>
      w p.2 * towerDensity E (m+r) (fun y => doobLink E p.2.val y.val) p.1
    have hV : CountingProbability V := towerDensity_countingProbability E _ hw
    change countingPushforward (drop m r ∘ Prod.fst) V q = _
    rw [← MarkovFunctions.countingPushforward_comp Prod.fst (drop m r) hV]
    have he : countingPushforward Prod.fst V =
        towerDensity E (m+r) (fun y => ∑' x : W (m+r+1), w x * doobLink E x.val y.val) := by
      funext p
      exact towerDensity_drop_one E (m+r) w hw p
    rw [he]
    exact ih _ (countingProbability_mixture hw (fun x => (linkFoundation E (m+r) x).2))

end DetStructures.Multilevel.InitialPrefix
