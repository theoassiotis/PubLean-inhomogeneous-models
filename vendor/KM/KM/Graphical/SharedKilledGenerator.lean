module

public import KM.Graphical.NaturalDualFiniteLaw
public import KM.FiniteKarlinMcGregor

/-! A site clock can move at most one coordinate of a strictly ordered row.
This identifies the first variation of the shared-clock row on the live box
with the literal killed generator, retaining loss at every forbidden jump. -/
@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Operator

namespace KM.Graphical.SharedKilledGenerator

open FiniteArrows FiniteGraphicalLaw FiniteGraphicalExpansion InfiniteFlow

theorem active_lattice (R : Rates) (dual : Bool) :
    (activeRates R dual).lattice = R.lattice := by
  cases dual <;> rfl

theorem active_channel_nonneg (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (x : ℤ) (d : Direction) : 0 ≤ channelRate (activeRates R dual) x d := by
  cases dual with
  | false => exact FiniteGraphicalGeneral.channel_nonneg R hR x d
  | true =>
    cases hL : R.lattice with
    | halfLine => exact NaturalDualFiniteLaw.dual_channel_nonneg R hR hL x d
    | bilateral =>
      cases d with
      | left =>
        simpa [activeRates, channelRate, dualRates, InLattice, hL] using
          (hR.1 x (Or.inl hL)).le
      | right =>
        simpa [activeRates, channelRate, dualRates, InLattice, hL] using
          (hR.2.1 (x + 1) (Or.inl hL) (Or.inl hL)).le

theorem boxConfig_injective (n B : ℕ) : Function.Injective (@boxConfig n B) := by
  intro a b hab
  funext i
  exact boxSite_injective B (congrFun hab i)

theorem arrow_on_row {n : ℕ} (x : Fin n → ℤ) (hx : StrictMono x)
    (i : Fin n) (d : Direction) :
    (fun j => update ⟨x i, d⟩ (x j)) =
      Function.update x i (match d with | .right => x i + 1 | .left => x i - 1) := by
  funext j
  by_cases h : j = i
  · subst j
    cases d <;> simp [update]
  · have hne : x j ≠ x i := fun e => h (hx.injective e)
    simp [update, hne, Function.update_of_ne h]

theorem arrow_off_row {n : ℕ} (x : Fin n → ℤ) (c : ℤ × Direction)
    (hc : c.1 ∉ Set.range x) : (fun j => update ⟨c.1, c.2⟩ (x j)) = x := by
  funext j
  exact ite_eq_right (fun e => hc ⟨j, e⟩)

theorem sum_occupied_channels {n : ℕ} (sites : Finset ℤ) (x : Fin n → ℤ)
    (hx : StrictMono x) (hsite : ∀ i, x i ∈ sites)
    (F : ℤ × Direction → ℝ) (hF : ∀ c, c.1 ∉ Set.range x → F c = 0) :
    ∑ c ∈ channels sites, F c = ∑ i, (F (x i, .right) + F (x i, .left)) := by
  classical
  let f : Fin n × Direction → ℤ × Direction := fun p => (x p.1, p.2)
  have hf : Function.Injective f := by
    rintro ⟨i, d⟩ ⟨j, e⟩ h
    change (x i, d) = (x j, e) at h
    exact Prod.ext (hx.injective (congrArg Prod.fst h)) (congrArg (fun z : ℤ × Direction => z.2) h)
  have hsub : Finset.univ.image f ⊆ channels sites := by
    intro c hc
    obtain ⟨⟨i, d⟩, _, rfl⟩ := Finset.mem_image.mp hc
    simp [channels, f, hsite i]
  calc
    _ = ∑ c ∈ Finset.univ.image f, F c := by
      symm
      apply Finset.sum_subset hsub
      intro c _ hc
      apply hF
      rintro ⟨i, hi⟩
      exact hc (Finset.mem_image.mpr ⟨(i, c.2), Finset.mem_univ _, Prod.ext hi rfl⟩)
    _ = ∑ p : Fin n × Direction, F (f p) :=
      Finset.sum_image (fun _ _ _ _ h => hf h)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      have he : (Finset.univ : Finset Direction) = {.right, .left} := by decide
      simp [f, he]

theorem update_add_ne_self {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    Function.update x i (x i + 1) ≠ x := by
  intro h
  have hi := congrFun h i
  simp at hi

theorem update_sub_ne_self {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    Function.update x i (x i - 1) ≠ x := by
  intro h
  have hi := congrFun h i
  simp at hi

                                                                           
                                                                                  
theorem arrow_sum_eq_killedGenerator (R : Rates) (dual : Bool) {n B : ℕ}
    (a b : BoxConfig n B) (ha : validConfig R (boxConfig a))
    (hb : validConfig R (boxConfig b)) :
    (∑ c ∈ channels (box B), channelRate (activeRates R dual) c.1 c.2 *
      ((if (fun i => update ⟨c.1, c.2⟩ (boxConfig a i)) = boxConfig b then (1 : ℝ) else 0) -
        (if a = b then 1 else 0))) =
      killedGenerator R dual n B a b := by
  classical
  have he : boxConfig a = boxConfig b ↔ a = b := (boxConfig_injective n B).eq_iff
  rw [sum_occupied_channels (box B) (boxConfig a) ha.1 (fun i => boxSite_mem B (a i))]
  · simp only [arrow_on_row _ ha.1, channelRate, active_lattice, ha.2, ↓reduceIte]
    simp only [killedGenerator, ha, hb, and_self, ↓reduceIte]
    by_cases hab : a = b
    · subst b
      simp only [ite_true, ite_eq_right (update_add_ne_self _ _), ite_eq_right (update_sub_ne_self _ _)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    · simp only [ite_eq_right hab, sub_zero]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_ite, mul_one, mul_zero,
        eq_comm (a := boxConfig b)]
  · intro c hc
    simp only [arrow_off_row (boxConfig a) c hc, he, sub_self, mul_zero]

end KM.Graphical.SharedKilledGenerator
