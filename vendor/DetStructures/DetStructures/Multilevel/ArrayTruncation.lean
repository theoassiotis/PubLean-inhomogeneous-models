module
public import DetStructures.Multilevel.FiniteArray
public import DetStructures.Uniformization.Admissibility

/-! Exact bounded admissible-array restrictions and finite Gibbs-fibre support. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.Multilevel

theorem array_matrixPower_eq_finite (E : Environment) (N B m : ℕ) (a b : ArrayBox N B) :
    matrixPower (discreteStep E N) m a.val b.val = (arrayStep E N B ^ m) a b := by
  induction m generalizing a with
  | zero => simp [matrixPower, delta, Matrix.one_apply, Subtype.val_injective.eq_iff]
  | succ m ih =>
    rw [matrixPower, pow_succ', Matrix.mul_apply]
    have hz (z : State N) (hn : z ∉ Set.range (Subtype.val : ArrayBox N B → State N)) :
        discreteStep E N a.val z * matrixPower (discreteStep E N) m z b.val = 0 := by
      by_cases ha : Admissible z
      · have hnb : ¬ z ≤ b.val := by
          intro hle
          exact hn ⟨⟨z, ha, fun r i => (hle r i).trans_lt (b.property.2 r i)⟩, rfl⟩
        rw [matrixPower_eq_zero_of_not_le (discreteStep_eq_zero_of_not_le E N)
          m z b.val hnb, mul_zero]
      · rw [discreteStep_eq_zero_of_not_admissible E N a.val z a.property.1 ha, zero_mul]
    have hs := (Subtype.val_injective.hasSum_iff hz).mp
      (hasSum_fintype (fun z : ArrayBox N B => discreteStep E N a.val z.val *
        matrixPower (discreteStep E N) m z.val b.val))
    change (∑' z : State N, discreteStep E N a.val z * matrixPower (discreteStep E N) m z b.val) = _
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih]
    rfl

theorem pushBlock_eq_array_exp (E : Environment) (N B : ℕ) (t : ℝ) (a b : ArrayBox N B) :
    pushBlock E N t a.val b.val = NormedSpace.exp (t • arrayGenerator E N B) a b := by
  change poissonEvolution (clockBound E N) (discreteStep E N) t a.val b.val = _
  rw [poissonEvolution_eq_finitePoissonFlow _ _ _ Subtype.val
    (fun m => array_matrixPower_eq_finite E N B m), finitePoissonFlow_eq_exp_generator]
  rfl

/-- Bounding the top row bounds every true particle and every zero padding cell. -/
theorem admissible_bounded_of_top {N B : ℕ} (a : State (N + 1)) (ha : Admissible a)
    (hb : ∀ j, top a j < B) : ∀ r i, a r i < B := by
  induction N with
  | zero =>
    intro r i
    have hr : r = 0 := Fin.fin_one_eq_zero r
    subst r
    simpa [top, row, entry, Fin.fin_one_eq_zero i] using hb 0
  | succ N ih =>
    let c := project (N + 1) a
    have hc : Admissible c := project_admissible (Nat.le_succ _) a ha
    have hi := lastRow_project_interlaces a ha
    have hcb (j : Fin (N + 1)) : top c j < B := by
      have hj := (hi j).2
      have he : lastRow (project (N + 1) a) = top c := rfl
      rw [he] at hj
      exact lt_trans hj (hb j.succ)
    have hbelow := ih c hc hcb
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hb 0)
    rw [← stack_project_top a ha]
    intro r i
    by_cases hr : r.val < N + 1
    · by_cases hi : i.val < N + 1
      · simpa [stack, hr, hi] using hbelow ⟨r.val, hr⟩ ⟨i.val, hi⟩
      · simpa [stack, hr, hi] using hB
    · simpa [stack, hr] using hb i

theorem arrayFibre_bounded (E : Environment) (N B : ℕ) (x : KM.Chamber (N + 1) B)
    (a : State (N + 1)) (ha : arrayFibre E N (KM.chamberEmbed x) a ≠ 0) :
    Admissible a ∧ ∀ r i, a r i < B := by
  obtain ⟨had, htop⟩ := arrayFibre_ne_zero E N (KM.chamberEmbed x) a ha
  refine ⟨had, admissible_bounded_of_top a had ?_⟩
  intro j
  rw [htop]
  exact (x.val j).isLt

/-- The initial fixed-top Gibbs fibre has finite support in every containing box. -/
theorem arrayFibre_hasSum_finite (E : Environment) (N B : ℕ) (x : KM.Chamber (N + 1) B)
    (f : State (N + 1) → ℝ) :
    HasSum (fun a => arrayFibre E N (KM.chamberEmbed x) a * f a)
      (∑ a : ArrayBox (N + 1) B, arrayFibre E N (KM.chamberEmbed x) a.val * f a.val) := by
  apply (Subtype.val_injective.hasSum_iff ?_).mp (hasSum_fintype _)
  intro a hn
  have hz : arrayFibre E N (KM.chamberEmbed x) a = 0 := by
    by_contra hz
    exact hn ⟨⟨a, arrayFibre_bounded E N B x a hz⟩, rfl⟩
  rw [hz, zero_mul]

end DetStructures.Multilevel
