module

public import InhomogeneousModels.HeightDualityDiscreteColumnLaw
public import InhomogeneousModels.HeightDualityDiscreteColumnSupport
public import InhomogeneousModels.HeightDualityDiscreteWindowPath
public import InhomogeneousModels.HeightDualityWindowCylinders

/-! The geometric and Bernoulli window kernels are conjugate at the
actual transposed environment, including the full overflow probability. -/
@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDualityDiscreteWindowPath

open HeightDuality HeightDualityBirthWindow FiniteColumn

private theorem extend_tail {K L D : ℕ} (w : Window K L D) :
    ∀ i<K, ∀ r, L≤r → (column w.extend i).value r=0 := by
  intro i hi r hr
  rw [w.column_extend_of_lt hi]
  exact w.tail ⟨i,hi⟩ r hr

private theorem extend_cutoff {K L D N : ℕ} (w : Window K L D) (hN : K+L+1 ≤ N)
    (i : Fin K) : (column w.extend i).cutoff 0 < N-i.val := by
  have hk : (column w.extend i).cutoff 0 ≤ L := by
    by_contra hn
    have hp := ((column w.extend i).lt_cutoff_iff 0 L).1 (Nat.lt_of_not_ge hn)
    rw [extend_tail w i i.isLt L le_rfl] at hp
    omega
  have hi := i.isLt
  omega

private theorem kernel_height_live {K L D N : ℕ} (hL : K+L+1 ≤ N) (hD : K+D+1 ≤ N)
    (θ : ℕ → ℕ → ℝ) (hθ : DiscreteEnvironment θ) (u v : Window K L D) :
    kernel (geometricEnvironmentRates θ hθ) (.geometric 1) (show K+L≤N by omega) (some u) (some v) =
    kernel (environmentRates (fun x n => θ n x) hθ.transpose.continuous) (.bernoulli 1)
      (show K+D≤N by omega) (some u.transpose) (some v.transpose) := by
  let G := geometricEnvironmentRates θ hθ
  let B := environmentRates (fun x n => θ n x) hθ.transpose.continuous
  have hG : LevelDiscreteArray.Admissible G (.geometric 1) := zero_le_one
  have hB : LevelDiscreteArray.Admissible B (.bernoulli 1) := bernoulliEnvironment_admissible _ hθ.transpose
  rw [kernel_some_some G _ hG, kernel_some_some B _ hB]
  by_cases hs : ∀ i : Fin K,
      GeometricSupport (column u.extend i) (previousColumn v.extend i) (column v.extend i)
  · have hdual (i : Fin K) : (column (height v.extend) i).cutoff 0 < N-i.val := by
      rw [Window.extend_transpose]
      exact extend_cutoff v.transpose hD i
    have hh := supported_selectedMass_height θ hθ u.extend v.extend K N N hs (extend_cutoff u hL) hdual
    simpa only [Window.extend_transpose] using hh
  · have hg : selectedColumnMass G (.geometric 1) K N
        (u.extend.val.truncate N).val (v.extend.val.truncate N).val = 0 := by
      by_contra hn
      exact hs fun i => geometricSupport_of_selectedColumnMass_ne_zero G 1 zero_le_one
        u.extend v.extend K L N hL (extend_tail u) (extend_tail v) hn i i.isLt
    have hb : selectedColumnMass B (.bernoulli 1) K N
        (u.transpose.extend.val.truncate N).val (v.transpose.extend.val.truncate N).val = 0 := by
      by_contra hn
      apply hs
      intro i
      have he := bernoulliSupport_of_selectedColumnMass_ne_zero B 1 hB
        u.transpose.extend v.transpose.extend K D N hD (extend_tail u.transpose)
        (extend_tail v.transpose) hn i i.isLt
      rw [← Window.extend_transpose u, ← Window.extend_transpose v,
        column_height, previousColumn_height, column_height] at he
      exact (geometricSupport_iff_bernoulliSupport_transpose _ _ _).2 he
    rw [hg,hb]

/-- Exact one-step conjugacy at any containing pair of finite depths.
Overflow is recovered from the actual stochastic row sums. -/
theorem kernel_height {K L D N M : ℕ} (hN : K+L≤N) (hM : K+D≤M)
    (θ : ℕ → ℕ → ℝ) (hθ : DiscreteEnvironment θ) (u v : State K L D) :
    kernel (environmentRates (fun x n => θ n x) hθ.transpose.continuous) (.bernoulli 1) hM
      (Window.stateTranspose K L D u) (Window.stateTranspose K L D v) =
    kernel (geometricEnvironmentRates θ hθ) (.geometric 1) hN u v := by
  let B := environmentRates (fun x n => θ n x) hθ.transpose.continuous
  let G := geometricEnvironmentRates θ hθ
  have hG : LevelDiscreteArray.Admissible G (.geometric 1) := zero_le_one
  have hB : LevelDiscreteArray.Admissible B (.bernoulli 1) := bernoulliEnvironment_admissible _ hθ.transpose
  have hlive (u v : Window K L D) : kernel B (.bernoulli 1) hM (some u.transpose) (some v.transpose) =
      kernel G (.geometric 1) hN (some u) (some v) := by
    let T := K+L+D+1
    have hL : K+L+1≤T := by omega
    have hD : K+D+1≤T := by omega
    rw [kernel_depth_eq B _ hB hM (show K+D≤T by omega),
      kernel_depth_eq G _ hG hN (show K+L≤T by omega)]
    exact (kernel_height_live hL hD θ hθ u v).symm
  cases u with
  | none => cases v <;> simp [Window.stateTranspose_apply,DetStructures.delta]
  | some u =>
    cases v with
    | some v => exact hlive u v
    | none =>
      change kernel B (.bernoulli 1) hM (some u.transpose) none =
        kernel G (.geometric 1) hN (some u) none
      rw [kernel_some_none B _ hB, kernel_some_none G _ hG]
      congr 1
      let e : Window K L D ≃ Window K D L := Window.transposeEquiv
      rw [← e.sum_comp (fun v => kernel B (.bernoulli 1) hM (some u.transpose) (some v))]
      exact Finset.sum_congr rfl (fun v _ => hlive u v)

private theorem matrixPower_congr_equiv {S T : Type*} (e : S ≃ T)
    (P : S → S → ℝ) (Q : T → T → ℝ) (h : ∀ u v, Q (e u) (e v) = P u v)
    (m : ℕ) (u v : S) : DetStructures.matrixPower Q m (e u) (e v) =
      DetStructures.matrixPower P m u v := by
  induction m generalizing u v with
  | zero => simp [DetStructures.matrixPower,DetStructures.delta,e.injective.eq_iff]
  | succ m ih =>
    simp only [DetStructures.matrixPower]
    rw [← e.tsum_eq (fun z => Q (e u) z * DetStructures.matrixPower Q m z (e v))]
    simp only [h,ih]

/-- Integer-time transitions preserve the conjugacy at every duration. -/
theorem transition_height {K L D N M : ℕ} (hN : K+L≤N) (hM : K+D≤M)
    (θ : ℕ → ℕ → ℝ) (hθ : DiscreteEnvironment θ) (s t : ℕ) (u v : State K L D) :
    transition (environmentRates (fun x n => θ n x) hθ.transpose.continuous) (.bernoulli 1) hM s t
      (Window.stateTranspose K L D u) (Window.stateTranspose K L D v) =
    transition (geometricEnvironmentRates θ hθ) (.geometric 1) hN s t u v :=
  matrixPower_congr_equiv (Window.stateTranspose K L D) _ _ (kernel_height hN hM θ hθ) _ _ _

end InhomogeneousModels.HeightDualityDiscreteWindowPath
