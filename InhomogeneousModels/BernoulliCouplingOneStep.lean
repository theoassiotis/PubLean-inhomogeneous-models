module

public import InhomogeneousModels.BernoulliCouplingResolution

/-! The one-step case of Proposition 5.10. We first apply the independent
backward recursion (70), resolve every summand using (71)--(73), and only
then sum the two atoms in each coordinate to recover the literal row mass. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

theorem delta_function_eq_prod {ι : Type*} [Fintype ι]
    (f g : ι → ℕ) : (delta f g : ℝ) = ∏ i, delta (f i) (g i) := by
  by_cases h : f = g
  · subst g; simp [delta]
  · have hn : ∃ i, f i ≠ g i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta, hi])]
    simp [delta, h]

/-- Finite independent atom marginalization, including degenerate atoms. -/
theorem sum_bool_draws {ι : Type*} [Fintype ι] [DecidableEq ι] (weight : ι → Bool → ℝ)
    (output : ι → Bool → ℕ) (z : ι → ℕ) :
    (∑ draw : ι → Bool, (∏ i, weight i (draw i)) * delta (fun i => output i (draw i)) z) =
      ∏ i, (weight i false * delta (output i false) (z i) +
        weight i true * delta (output i true) (z i)) := by
  calc
    _ = ∑ draw : ι → Bool, ∏ i, weight i (draw i) * delta (output i (draw i)) (z i) := by
      apply Finset.sum_congr rfl
      intro draw _
      rw [delta_function_eq_prod, Finset.prod_mul_distrib]
    _ = _ := by
      have hp := Fintype.prod_sum (fun (i : ι) (b : Bool) =>
        weight i b * delta (output i b) (z i))
      convert hp.symm.trans ?_ using 1
      apply Finset.prod_congr rfl
      intro i _
      simp [add_comm]

/-- Summing independent draws, after substituting the terminal lower row
in the clipping bounds, gives precisely the declared upper Bernoulli mass. -/
theorem sum_drawWeight_delta_clipped (a : Rates) (α : ℝ) {n : ℕ}
    (x x' : Row n) (y y' : Row (n + 1)) :
    (∑ draw : Index n → Bool, drawWeight a α x y draw *
      ((delta (drawnLower x draw) x' : ℝ) *
        delta (bernoulliRowUpdate y (drawnLower x draw)
          (fun j => if draw (Sum.inl j) then 1 else 0)) y')) =
      (∏ i, bernoulliMass a α (x i) (x' i)) * bernoulliRowMass a α y x' y' := by
  let out (c : Index n) (b : Bool) : ℕ := Sum.elim
    (fun j => capAt (rowCap x' j) (max (y j + if b then 1 else 0) (rowFloor x' j)))
    (fun i => x i + if b then 1 else 0) c
  let z : Index n → ℕ := Sum.elim y' x'
  have hs := sum_bool_draws (fun c b =>
    if b then α * a.atSite (sourceValue x y c) else 1 - α * a.atSite (sourceValue x y c)) out z
  have he (draw : Index n → Bool) :
      (delta (drawnLower x draw) x' : ℝ) *
        delta (bernoulliRowUpdate y (drawnLower x draw)
          (fun j => if draw (Sum.inl j) then 1 else 0)) y' =
      delta (fun c => out c (draw c)) z := by
    by_cases hx : drawnLower x draw = x'
    · rw [hx]
      simp only [delta, ite_true, one_mul]
      congr 1
      apply propext
      constructor
      · intro hy
        funext c
        cases c with
        | inl j => exact congr_fun hy j
        | inr i => exact congr_fun hx i
      · intro hy
        funext j
        exact congr_fun hy (Sum.inl j)
    · have ho : (fun c => out c (draw c)) ≠ z := by
        intro he
        apply hx
        funext i
        exact congr_fun he (Sum.inr i)
      simp [delta, hx, ho]
  simp_rw [he]
  change (∑ draw : Index n → Bool, (∏ c, _) * _) = _
  convert hs.trans ?_ using 1
  rw [Fintype.prod_sum_type]
  simp only [out, z, sourceValue, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
    ite_false, ite_true, Nat.add_zero]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    exact (bernoulliMass_eq_atoms a α (x i) (x' i)).symm

                                                                     
                                                                      
                                                                 
theorem Q_singleton_eq_killed_coupling (a : Rates) (α : ℝ) {n : ℕ}
    (x x' : W n) (y y' : W (n + 1))
    (hint : Interlaces x.val y.val) (hint' : Interlaces x'.val y'.val) :
    Q a [α] x.val x'.val y.val y'.val =
      KilledDiscrete.killedMass a (.bernoulli α) x.val x'.val *
        bernoulliRowMass a α y.val x'.val y'.val := by
  rw [Q_cons]
  simp_rw [Q_nil_resolve a x x' y y' hint hint']
  rw [sum_drawWeight_delta_clipped]
  simp [KilledDiscrete.killedMass, KilledDiscrete.SurvivesStep, x.property, x'.property,
    KilledDiscrete.independentMass, KilledDiscrete.mass]

end BernoulliCoupling
end InhomogeneousModels
