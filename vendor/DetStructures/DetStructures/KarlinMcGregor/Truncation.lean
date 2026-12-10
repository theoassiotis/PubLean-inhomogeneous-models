module
public import DetStructures.KarlinMcGregor.Generator

/-! Exact finite truncation of the independently killed sequential birth chain.
Every trajectory is coordinatewise increasing, so endpoint-containing boxes
retain every contribution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.KM

theorem scanStep_mono (E : Environment) {n : ℕ} (x y : Row n)
    (h : scanStep E x y ≠ 0) : x ≤ y := by
  have hj (i : Fin n) : x ≤ rowJump x i := by
    intro k
    by_cases hk : k = i <;> simp [rowJump, hk]
  by_cases he : x = y
  · exact he.le
  by_cases he' : ∃ i, rowJump x i = y
  · obtain ⟨i, rfl⟩ := he'
    exact hj i
  · push Not at he'
    exact (h (by simp [scanStep, delta, he, he'])).elim

theorem killed_matrixPower_eq_zero_of_not_le (E : Environment) {n : ℕ}
    (m : ℕ) (x y : W n) (hxy : ¬ x.val ≤ y.val) :
    matrixPower (killedStep E) m x y = 0 := by
  induction m generalizing x with
  | zero =>
    have hh : x ≠ y := by rintro rfl; exact hxy le_rfl
    simp [matrixPower, delta, hh]
  | succ m ih =>
    change (∑' z : W n, killedStep E x z * matrixPower (killedStep E) m z y) = 0
    have hz : ∀ z : W n, killedStep E x z * matrixPower (killedStep E) m z y = 0 := by
      intro z
      by_cases hxz : x.val ≤ z.val
      · have hzy : ¬ z.val ≤ y.val := fun h => hxy (hxz.trans h)
        rw [ih z hzy, mul_zero]
      · have hh : killedStep E x z = 0 := by
          by_contra hh
          exact hxz (scanStep_mono E x.val z.val hh)
        rw [hh, zero_mul]
    simp only [hz, tsum_zero]

def chamberEmbed {n B : ℕ} (x : Chamber n B) : W n :=
  ⟨natConfig x, x.property⟩

theorem chamberEmbed_injective (n B : ℕ) : Function.Injective (@chamberEmbed n B) := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun (congrArg Subtype.val h) i

/-- Every finite restriction containing the target is exact at every step count. -/
theorem killed_matrixPower_eq_finite (E : Environment) (n B m : ℕ) (x y : Chamber n B) :
    matrixPower (killedStep E) m (chamberEmbed x) (chamberEmbed y) =
      (chamberStep E n B ^ m) x y := by
  induction m generalizing x with
  | zero =>
    simp [matrixPower, delta, Matrix.one_apply, (chamberEmbed_injective n B).eq_iff]
  | succ m ih =>
    rw [matrixPower, pow_succ', Matrix.mul_apply]
    have hz (z : W n) (hn : z ∉ Set.range (@chamberEmbed n B)) :
        killedStep E (chamberEmbed x) z * matrixPower (killedStep E) m z (chamberEmbed y) = 0 := by
      have hzy : ¬ z.val ≤ (chamberEmbed y).val := by
        intro hzy
        apply hn
        let z' : Chamber n B := ⟨fun i => ⟨z.val i, (hzy i).trans_lt (y.val i).isLt⟩,
          fun _ _ hij => z.property hij⟩
        exact ⟨z', rfl⟩
      rw [killed_matrixPower_eq_zero_of_not_le E m z (chamberEmbed y) hzy, mul_zero]
    have hs := ((chamberEmbed_injective n B).hasSum_iff hz).mp
      (hasSum_fintype (fun z : Chamber n B => killedStep E (chamberEmbed x) (chamberEmbed z) *
        matrixPower (killedStep E) m (chamberEmbed z) (chamberEmbed y)))
    change (∑' z : W n, killedStep E (chamberEmbed x) z *
      matrixPower (killedStep E) m z (chamberEmbed y)) = _
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih]
    rfl

theorem killed_eq_finitePoissonFlow (E : Environment) (n B : ℕ) (t : ℝ)
    (x y : Chamber n B) :
    killedKernel E n t (chamberEmbed x) (chamberEmbed y) =
      finitePoissonFlow (jointClock E n) (chamberStep E n B) t x y :=
  poissonEvolution_eq_finitePoissonFlow _ _ _ chamberEmbed
    (fun m => killed_matrixPower_eq_finite E n B m) t x y

/-- The compound exponential equals the independently killed Poisson law. -/
theorem killed_eq_karlinMcGregor_finite (E : Environment) (n B : ℕ) (t : ℝ)
    (x y : Chamber n B) :
    killedKernel E n t (chamberEmbed x) (chamberEmbed y) =
      karlinMcGregor E n t (natConfig x) (natConfig y) := by
  rw [killed_eq_finitePoissonFlow, finitePoissonFlow_eq_exp_generator]
  change NormedSpace.exp (t • chamberGenerator E n B) x y = _
  rw [← liftGenerator_eq_chamber, ← MinorSemigroup.compound_exp]
  unfold MinorSemigroup.compound karlinMcGregor
  congr 1
  ext i j
  change NormedSpace.exp (t • generatorMatrix E B) (x.val i) (y.val j) =
    birth E t (x.val i).val (y.val j).val
  rw [birth_eq_finitePoissonFlow, finitePoissonFlow_eq_exp_generator]
  rfl

/-- The determinant identity on the full unbounded strict chamber. Its left
side is defined by the killed clock series independently of all determinants. -/
theorem killed_eq_karlinMcGregor (E : Environment) {n : ℕ} (t : ℝ) (x y : W n) :
    killedKernel E n t x y = karlinMcGregor E n t x.val y.val := by
  let B := (∑ i, (x.val i + y.val i)) + 1
  have hb (i : Fin n) : x.val i < B ∧ y.val i < B := by
    have hh := Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j + y.val j))
      (Finset.mem_univ i)
    dsimp only [B]
    omega
  let a : Chamber n B := ⟨fun i => ⟨x.val i, (hb i).1⟩, fun _ _ hij => x.property hij⟩
  let b : Chamber n B := ⟨fun i => ⟨y.val i, (hb i).2⟩, fun _ _ hij => y.property hij⟩
  exact killed_eq_karlinMcGregor_finite E n B t a b

end DetStructures.KM
