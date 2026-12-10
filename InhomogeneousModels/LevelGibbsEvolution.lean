module

public import InhomogeneousModels.LevelDiscreteGibbs
public import DetStructures.MarkovFunctions.Projection
public import DetStructures.Uniformization.Semigroup

/-! Probability, powers, and finite-history projection for normalized
supported Gibbs fibres. These arguments apply to either time regime. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Filter
open scoped BigOperators
namespace InhomogeneousModels.LevelGibbsEvolution

/-- The proposed row operator is the actual pushforward of an evolved
normalized fibre; no positivity assumption on that operator is needed. -/
theorem mixture_projection {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P : A → A → ℝ) (U : B → B → ℝ)
    (hlink : ∀ y z, HasSum (fun q => L y q * P q z) (U y (π z) * L (π z) z))
    (y w : B) :
    DetStructures.countingPushforward π (fun z => ∑' q, L y q * P q z) w = U y w := by
  unfold DetStructures.countingPushforward
  simp_rw [(hlink _ _).tsum_eq]
  have he (z : A) : (if π z = w then U y (π z) * L (π z) z else 0) = U y w * L w z := by
    by_cases hz : π z = w
    · simp [hz]
    · simp [hz, hsupport w z hz]
  simp_rw [he, tsum_mul_left, (hL w).2.2, mul_one]

/-- A normalized supported fibre and a stochastic array transition force the
linked row operator to be a counting probability. -/
theorem row_countingProbability {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P : A → A → ℝ) (hP : ∀ z, DetStructures.CountingProbability (P z))
    (U : B → B → ℝ)
    (hlink : ∀ y z, HasSum (fun q => L y q * P q z) (U y (π z) * L (π z) z))
    (y : B) : DetStructures.CountingProbability (U y) := by
  have hm := DetStructures.countingProbability_mixture (hL y) hP
  have hp := DetStructures.countingPushforward_countingProbability π hm
  have he : DetStructures.countingPushforward π (fun z => ∑' q, L y q * P q z) = U y :=
    funext (mixture_projection π L hL hsupport P U hlink y)
  rw [he] at hp
  exact hp

/-- The actual level-dependent fibre supplies all the normalization/support
inputs to the generic row-probability theorem. -/
theorem level_row_countingProbability (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (P : Array (n + 1) → Array (n + 1) → ℝ)
    (hP : ∀ z, DetStructures.CountingProbability (P z)) (U : W (n + 1) → W (n + 1) → ℝ)
    (hlink : ∀ y z, HasSum (fun q => levelGibbsFibre a u y q * P q z)
      (U y (topRow z) * levelGibbsFibre a u (topRow z) z)) (y : W (n + 1)) :
    DetStructures.CountingProbability (U y) :=
  row_countingProbability topRow (levelGibbsFibre a u) (levelGibbsFibre_countingProbability a hu)
    (levelGibbsFibre_support a u) P hP U hlink y

/-- Compose genuine fibre links; the source probabilities justify every
interchange of the row and array sums. -/
theorem compose_link {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P Q : A → A → ℝ) (U V : B → B → ℝ)
    (hP : ∀ z, DetStructures.CountingProbability (P z))
    (hQ : ∀ z, DetStructures.CountingProbability (Q z))
    (hfirst : ∀ y z, HasSum (fun q => L y q * P q z) (U y (π z) * L (π z) z))
    (hsecond : ∀ y z, HasSum (fun q => L y q * Q q z) (V y (π z) * L (π z) z))
    (y : B) (z : A) :
    HasSum (fun q => L y q * compose P Q q z) (compose U V y (π z) * L (π z) z) := by
  have hU := row_countingProbability π L hL hsupport P hP U hfirst
  have hPQ (q : A) : DetStructures.CountingProbability (compose P Q q) :=
    DetStructures.countingProbability_mixture (hP q) hQ
  have hs : Summable (fun q => L y q * compose P Q q z) :=
    (hL y).2.1.of_nonneg_of_le (fun q => mul_nonneg ((hL y).1 q) ((hPQ q).1 z))
      (fun q => mul_le_of_le_one_right ((hL y).1 q) (DetStructures.countingProbability_le_one (hPQ q) z))
  apply hs.hasSum_iff.mpr
  calc
    _ = ∑' r, (∑' q, L y q * P q r) * Q r z :=
      (DetStructures.counting_matrix_assoc hL hP hQ y z).symm
    _ = ∑' r, (U y (π r) * L (π r) r) * Q r z := by
      apply tsum_congr
      intro r
      rw [(hfirst y r).tsum_eq]
    _ = ∑' w, U y w * (∑' r, L w r * Q r z) := by
      rw [← DetStructures.counting_matrix_assoc hU hL hQ y z]
      apply tsum_congr
      intro r
      rw [DetStructures.MarkovFunctions.linked_density π L hsupport (U y) r]
    _ = _ := by
      simp_rw [(hsecond _ _).tsum_eq, ← mul_assoc, tsum_mul_right]
      rfl

/-- The zero-step link is the literal delta identity on the supported fibre. -/
theorem delta_link {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hsupport : ∀ y z, π z ≠ y → L y z = 0) (y : B) (z : A) :
    HasSum (fun q => L y q * DetStructures.delta q z) (DetStructures.delta y (π z) * L (π z) z) := by
  have he (q : A) : L y q * DetStructures.delta q z = if q = z then L y z else 0 := by
    by_cases hq : q = z <;> simp [DetStructures.delta, hq]
  simp_rw [he]
  have hv : DetStructures.delta y (π z) * L (π z) z = L y z := by
    by_cases hz : π z = y
    · subst y; simp [DetStructures.delta]
    · simp [DetStructures.delta, Ne.symm hz, hsupport y z hz]
  rw [hv]
  exact hasSum_ite_eq z _

/-- Every finite matrix power preserves the actual conditional Gibbs fibre. -/
theorem power_link {A B : Type*} (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P : A → A → ℝ) (hP : ∀ z, DetStructures.CountingProbability (P z))
    (U : B → B → ℝ)
    (hlink : ∀ y z, HasSum (fun q => L y q * P q z) (U y (π z) * L (π z) z))
    (k : ℕ) (y : B) (z : A) :
    HasSum (fun q => L y q * DetStructures.matrixPower P k q z)
      (DetStructures.matrixPower U k y (π z) * L (π z) z) := by
  induction k generalizing y z with
  | zero => exact delta_link π L hsupport y z
  | succ k ih =>
    have hp := DetStructures.matrixPower_countingProbability hP k
    have h := compose_link π L hL hsupport P (DetStructures.matrixPower P k) U
      (DetStructures.matrixPower U k) hP hp hlink ih y z
    exact h

/-- Every observed finite history projects to the row Markov history from a
packed conditional fibre. Only valid ordered intervals are used, allowing
this theorem to serve both discrete and continuous time. -/
theorem packed_history_projection {A B τ : Type*} [Zero τ] [Preorder τ]
    (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (K : τ → τ → A → A → ℝ) (Q : τ → τ → B → B → ℝ)
    (hK : ∀ s t, s ≤ t → ∀ z, DetStructures.CountingProbability (K s t z))
    (hlink : ∀ s t, s ≤ t → ∀ y z, HasSum (fun q => L y q * K s t q z)
      (Q s t y (π z) * L (π z) z))
    (a0 : A) (b0 : B) (hπ : π a0 = b0) (hpacked : L b0 = delta a0)
    {m : ℕ} (times : Fin (m + 1) → τ) (htimes : Monotone times) (hzero : 0 ≤ times 0)
    (x : Fin (m + 1) → B) :
    (∑' b : Fin (m + 1) → A, if (fun i => π (b i)) = x then
      finiteHistoryWeight K a0 times b else 0) = finiteHistoryWeight Q b0 times x := by
  let timed : Fin (m + 2) → τ := Fin.cons 0 times
  let obs : Fin (m + 2) → B := Fin.cons b0 x
  let P (i : Fin (m + 1)) := K (timed i.castSucc) (timed i.succ)
  let U (i : Fin (m + 1)) := Q (timed i.castSucc) (timed i.succ)
  have htimed (i : Fin (m + 1)) : timed i.castSucc ≤ timed i.succ := by
    induction i using Fin.cases with
    | zero => exact hzero
    | succ i =>
      simp only [timed, Fin.castSucc_succ, Fin.cons_succ]
      exact htimes (Fin.castSucc_le_succ i)
  have hP (i : Fin (m + 1)) (b : A) : DetStructures.CountingProbability (P i b) :=
    hK _ _ (htimed i) b
  have hinter (i : Fin (m + 1)) (v : B) (b : A) :
      HasSum (fun q => L v q * P i q b) (U i v (π b) * L (π b) b) :=
    hlink _ _ (htimed i) v b
  have hproj := DetStructures.MarkovFunctions.path_projection_link π L hL hsupport P U hP hinter obs
  let F (b : Fin (m + 1 + 1) → A) :=
    @ite ℝ ((fun i => π (b i)) = obs) (Classical.propDecidable _)
      (DetStructures.MarkovFunctions.pathWeight (L (obs 0)) P b) 0
  let push (b : Fin (m + 1) → A) : Fin (m + 2) → A := Fin.cons a0 b
  have hinj : Function.Injective push := by
    intro b c h
    funext i
    exact congrFun h i.succ
  have hsup : Function.support F ⊆ Set.range push := by
    intro b hb
    have he : b 0 = a0 := by
      by_contra hn
      exact hb (by simp [F, obs, DetStructures.MarkovFunctions.pathWeight, hpacked, delta, Ne.symm hn])
    refine ⟨fun i => b i.succ, ?_⟩
    funext i
    induction i using Fin.cases with
    | zero => exact he.symm
    | succ _ => rfl
  have hmark (b : Fin (m + 1) → A) : (fun i => π (push b i)) = obs ↔ (fun i => π (b i)) = x := by
    constructor
    · intro he
      funext i
      exact congrFun he i.succ
    · intro he
      funext i
      induction i using Fin.cases with
      | zero => exact hπ
      | succ i => exact congrFun he i
  have hweight (b : Fin (m + 1) → A) :
      DetStructures.MarkovFunctions.pathWeight (L (obs 0)) P (push b) = finiteHistoryWeight K a0 times b := by
    unfold DetStructures.MarkovFunctions.pathWeight finiteHistoryWeight
    rw [Fin.prod_univ_succ]
    simp only [obs, P, timed, push, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
      Fin.castSucc_succ, hpacked, delta, ite_true, one_mul]
  have hprojF : (∑' b, F b) = ∏ j : Fin (m + 1), U j (obs j.castSucc) (obs j.succ) := by
    convert hproj using 1
    congr 1
    funext b
    by_cases hb : (fun j => π (b j)) = obs <;> simp [F, hb]
  rw [← hinj.tsum_eq hsup] at hprojF
  have he (b : Fin (m + 1) → A) : F (push b) =
      if (fun i => π (b i)) = x then finiteHistoryWeight K a0 times b else 0 := by
    by_cases hb : (fun i => π (b i)) = x
    · simp [F, (hmark b).2 hb, hweight, hb]
    · simp [F, mt (hmark b).1 hb, hb]
  simp only [he] at hprojF
  rw [hprojF, Fin.prod_univ_succ]
  simp only [finiteHistoryWeight, U, obs, timed, Fin.cons_zero, Fin.castSucc_zero,
    Fin.cons_succ, Fin.castSucc_succ]

/-- Homogeneous discrete dynamics give the literal finite-history projection
with elapsed-time powers, including repeated observation times. -/
theorem packed_power_history_projection {A B : Type*}
    (π : A → B) (L : B → A → ℝ)
    (hL : ∀ y, DetStructures.CountingProbability (L y))
    (hsupport : ∀ y z, π z ≠ y → L y z = 0)
    (P : A → A → ℝ) (hP : ∀ z, DetStructures.CountingProbability (P z))
    (U : B → B → ℝ)
    (hlink : ∀ y z, HasSum (fun q => L y q * P q z) (U y (π z) * L (π z) z))
    (a0 : A) (b0 : B) (hπ : π a0 = b0) (hpacked : L b0 = delta a0)
    {m : ℕ} (times : Fin (m + 1) → ℕ) (htimes : Monotone times)
    (x : Fin (m + 1) → B) :
    (∑' b : Fin (m + 1) → A, if (fun i => π (b i)) = x then
      finiteHistoryWeight (fun s t => DetStructures.matrixPower P (t - s)) a0 times b else 0) =
    finiteHistoryWeight (fun s t => DetStructures.matrixPower U (t - s)) b0 times x :=
  packed_history_projection π L hL hsupport
    (fun s t : ℕ => DetStructures.matrixPower P (t - s))
    (fun s t : ℕ => DetStructures.matrixPower U (t - s))
    (fun s t _ => DetStructures.matrixPower_countingProbability hP (t - s))
    (fun s t _ => power_link π L hL hsupport P hP U hlink (t - s))
    a0 b0 hπ hpacked times htimes (Nat.zero_le _) x

end InhomogeneousModels.LevelGibbsEvolution
