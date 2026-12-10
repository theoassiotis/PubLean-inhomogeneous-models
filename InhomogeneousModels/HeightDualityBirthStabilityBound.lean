module

public import InhomogeneousModels.HeightDualityBirthStabilityDiagonals

/-! Finite proposal coupling gives an actual upper bound for simultaneously
moving every initially packed target on the selected diagonals. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityBirthStability

def eventMass {A : Type*} (B : A → Prop) (w : A → ℝ) : ℝ := ∑' a, if B a then w a else 0

theorem eventMass_eq_pushforward {A : Type*} (B : A → Prop) (w : A → ℝ) :
    eventMass B w = DetStructures.countingPushforward (fun a => decide (B a)) w true := by
  unfold eventMass DetStructures.countingPushforward
  apply tsum_congr
  intro a
  by_cases ha : B a <;> simp [ha]

theorem eventMass_pushforward {A B : Type*} (π : A → B) (P : B → Prop) (w : A → ℝ)
    (hw : DetStructures.CountingProbability w) :
    eventMass P (DetStructures.countingPushforward π w) = eventMass (fun a => P (π a)) w := by
  simp_rw [eventMass_eq_pushforward]
  exact DetStructures.MarkovFunctions.countingPushforward_comp π (fun b => decide (P b)) hw true

theorem eventMass_le_fibre {A B : Type*} (P : A → Prop) (π : A → B) (w : A → ℝ)
    (hw : DetStructures.CountingProbability w) (b : B)
    (himp : ∀ a, w a ≠ 0 → P a → π a = b) :
    eventMass P w ≤ DetStructures.countingPushforward π w b := by
  unfold eventMass DetStructures.countingPushforward
  have hs (Q : A → Prop) : Summable (fun a => if Q a then w a else 0) :=
    hw.2.1.of_nonneg_of_le (fun a => by split_ifs; exact hw.1 a; exact le_rfl)
      (fun a => by split_ifs; exact le_rfl; exact hw.1 a)
  apply Summable.tsum_le_tsum _ (hs P) (hs (fun a => π a = b))
  intro a
  by_cases hwa : w a = 0
  · simp [hwa]
  · by_cases hP : P a
    · simp [hP,himp a hwa hP]
    · simp only [hP,ite_false]
      split_ifs
      · exact hw.1 a
      · rfl

/-- A true physical move at every selected target forces every dominating
flag to have been hit. This is an actual transition probability bound. -/
theorem squareBirth_eventMass_le_flags {N m : ℕ} (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ n, (b n).upper ≤ R) (label : Square N → Option (Fin m))
    (target : Fin m → Square N) (v : Fin m → ℕ)
    (hcover : ∀ q j, Influences q (target j) → label q = some j)
    (a : DetStructures.State N) (hinit : ∀ j, a (target j).1 (target j).2 = v j)
    (P : DetStructures.State N → Prop) (hP : ∀ a, P a → ∀ j, a (target j).1 (target j).2 ≠ v j)
    (t : ℝ) (ht : 0 ≤ t) :
    eventMass P (LevelBirthArray.squareBirth b N t a) ≤
      DetStructures.poissonEvolution (proposalClock N R) (flagsStep R label) t (fun _ => 0) (fun _ => 1) := by
  let z : MarkedState N m := (a,fun _ => 0)
  let w := markedBirth b R label t z
  have hw := markedBirth_countingProbability b R hR hb label t ht z
  have ha : DetStructures.countingPushforward Prod.fst w = LevelBirthArray.squareBirth b N t a :=
    funext (markedBirth_array_projection b R hR hb label t ht z)
  have hf : DetStructures.countingPushforward Prod.snd w (fun _ => 1) =
      DetStructures.poissonEvolution (proposalClock N R) (flagsStep R label) t (fun _ => 0) (fun _ => 1) :=
    markedBirth_flags_projection b R hR hb label t ht z _
  rw [←ha,eventMass_pushforward Prod.fst P w hw,←hf]
  apply eventMass_le_fibre _ Prod.snd w hw (fun _ => 1)
  intro y hwy hPy
  have hz : UnhitUnchanged target v z := fun j _ => hinit j
  have hy : UnhitUnchanged target v y := by
    by_contra hn
    exact hwy (markedBirth_unhitUnchanged_support b R label target v hcover z y hz hn t)
  funext j
  have hn : y.2 j ≠ 0 := fun hzero => (hP y.1 hPy j) (hy j hzero)
  apply Fin.ext
  have hzero : (y.2 j).val ≠ 0 := fun h => hn (Fin.ext h)
  have hlt := (y.2 j).isLt
  omega

/-- Exact diagonal coupon estimate with the literal first k+1 slot labels. -/
theorem squareBirth_diagonal_bound {N m k r : ℕ} (hN : k+r+m ≤ N)
    (b : ℕ → Rates) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ n, (b n).upper ≤ R)
    (a : DetStructures.State N)
    (hinit : ∀ j : Fin m, a (diagonalTarget N m k r hN j).1 (diagonalTarget N m k r hN j).2 = k)
    (t : ℝ) (ht : 0 ≤ t) :
    eventMass (fun y => ∀ j : Fin m, k < y (diagonalTarget N m k r hN j).1 (diagonalTarget N m k r hN j).2)
      (LevelBirthArray.squareBirth b N t a) ≤ (1-Real.exp (-(R*(k+1))*t))^m := by
  have h := squareBirth_eventMass_le_flags b R hR hb (diagonalLabel N m k r)
    (diagonalTarget N m k r hN) (fun _ => k) (diagonalLabel_covers hN) a hinit
    (fun y => ∀ j : Fin m, k < y (diagonalTarget N m k r hN j).1 (diagonalTarget N m k r hN j).2)
    (fun y hy j => Nat.ne_of_gt (hy j)) t ht
  rw [flagsPoisson_all_hit R (diagonalLabel N m k r) (k+1) (diagonalLabel_card hN)] at h
  simpa only [Nat.cast_add,Nat.cast_one] using h

end InhomogeneousModels.HeightDualityBirthStability
