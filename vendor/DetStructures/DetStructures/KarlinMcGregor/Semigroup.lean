module
public import DetStructures.KarlinMcGregor.Truncation

/-! The independently killed chamber kernel is a countable semigroup.
Endpoint-containing finite truncations justify the intermediate-state sum,
including its summability, without a formal exchange of divergent series. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.KM

theorem killedKernel_eq_zero_of_not_le (E : Environment) {n : ℕ} (t : ℝ)
    (x y : W n) (hxy : ¬ x.val ≤ y.val) : killedKernel E n t x y = 0 := by
  unfold killedKernel poissonEvolution
  simp only [killed_matrixPower_eq_zero_of_not_le E _ x y hxy, mul_zero, tsum_zero]

theorem finitePoissonFlow_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (p : Matrix ι ι ℝ) (s t : ℝ) :
    finitePoissonFlow c p (s + t) = finitePoissonFlow c p s * finitePoissonFlow c p t := by
  simp only [finitePoissonFlow_eq_exp_generator]
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl (c • (p - 1))).smul_left s).smul_right t)

theorem killedKernel_semigroup_finite (E : Environment) (n B : ℕ) (s t : ℝ)
    (x y : Chamber n B) :
    Summable (fun z : W n => killedKernel E n s (chamberEmbed x) z *
      killedKernel E n t z (chamberEmbed y)) ∧
    killedKernel E n (s + t) (chamberEmbed x) (chamberEmbed y) =
      ∑' z : W n, killedKernel E n s (chamberEmbed x) z * killedKernel E n t z (chamberEmbed y) := by
  have hz (z : W n) (hn : z ∉ Set.range (@chamberEmbed n B)) :
      killedKernel E n s (chamberEmbed x) z * killedKernel E n t z (chamberEmbed y) = 0 := by
    have hzy : ¬ z.val ≤ (chamberEmbed y).val := by
      intro hzy
      apply hn
      let z' : Chamber n B := ⟨fun i => ⟨z.val i, (hzy i).trans_lt (y.val i).isLt⟩,
        fun _ _ hij => z.property hij⟩
      exact ⟨z', rfl⟩
    rw [killedKernel_eq_zero_of_not_le E t z (chamberEmbed y) hzy, mul_zero]
  have hs := ((chamberEmbed_injective n B).hasSum_iff hz).mp
    (hasSum_fintype (fun z : Chamber n B =>
      killedKernel E n s (chamberEmbed x) (chamberEmbed z) *
        killedKernel E n t (chamberEmbed z) (chamberEmbed y)))
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, killed_eq_finitePoissonFlow, finitePoissonFlow_add, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [killed_eq_finitePoissonFlow, killed_eq_finitePoissonFlow]

theorem exists_common_chamber {n : ℕ} (x y : W n) :
    ∃ B : ℕ, ∃ a b : Chamber n B, chamberEmbed a = x ∧ chamberEmbed b = y := by
  let B := (∑ i, (x.val i + y.val i)) + 1
  have hb (i : Fin n) : x.val i < B ∧ y.val i < B := by
    have hh := Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j + y.val j))
      (Finset.mem_univ i)
    dsimp only [B]
    omega
  let a : Chamber n B := ⟨fun i => ⟨x.val i, (hb i).1⟩, fun _ _ hij => x.property hij⟩
  let b : Chamber n B := ⟨fun i => ⟨y.val i, (hb i).2⟩, fun _ _ hij => y.property hij⟩
  exact ⟨B, a, b, rfl, rfl⟩

/-- Actual countable Chapman–Kolmogorov identity, with explicit summability. -/
theorem killedKernel_semigroup (E : Environment) {n : ℕ} (s t : ℝ) (x y : W n) :
    Summable (fun z : W n => killedKernel E n s x z * killedKernel E n t z y) ∧
      killedKernel E n (s + t) x y = ∑' z : W n, killedKernel E n s x z * killedKernel E n t z y := by
  obtain ⟨B, a, b, rfl, rfl⟩ := exists_common_chamber x y
  exact killedKernel_semigroup_finite E n B s t a b

@[simp] theorem killedKernel_zero (E : Environment) (n : ℕ) (x y : W n) :
    killedKernel E n 0 x y = delta x y :=
  poissonEvolution_zero _ _ x y

end DetStructures.KM
