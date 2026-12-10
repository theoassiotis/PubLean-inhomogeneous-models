module
public import DetStructures.Multilevel.ArrayTruncation
public import DetStructures.Multilevel.ArrayGenerator

/-! The actual Gibbs generator identity implies the exact full-array
semigroup fibre identity. Initial fixed-top fibres have genuine finite
support; endpoint-containing boxes lose no transition contribution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.Multilevel

theorem fibreMatrix_target_support (E : Environment) (N B : ℕ)
    (x : KM.Chamber (N + 1) B) (a : ArrayBox (N + 1) B) (hx : x ≠ arrayTop a) :
    fibreMatrix E (N + 1) B x a = 0 := by
  by_contra hn
  obtain ⟨_, ht⟩ := arrayFibre_ne_zero E N (KM.chamberEmbed x) a.val hn
  apply hx
  apply KM.chamberEmbed_injective (N + 1) B
  apply Subtype.ext
  exact ht.symm

theorem finite_fibre_intertwining (E : Environment) (N B : ℕ) (t : ℝ)
    (x : KM.Chamber (N + 1) B) (b : ArrayBox (N + 1) B) :
    (∑ a : ArrayBox (N + 1) B, arrayFibre E N (KM.chamberEmbed x) a.val *
        pushBlock E (N + 1) t a.val b.val) =
      chamberKM E (N + 1) t (KM.chamberEmbed x) (KM.chamberEmbed (arrayTop b)) *
        arrayFibre E N (KM.chamberEmbed (arrayTop b)) b.val := by
  have he := FiniteIntertwining.matrix_exp_intertwining
    (fibreMatrix E (N + 1) B) (arrayGenerator E (N + 1) B) (rowGenerator E (N + 1) B)
    (fibreMatrix_generator_intertwining E (N + 1) B) t
  have hl : (∑ a : ArrayBox (N + 1) B, arrayFibre E N (KM.chamberEmbed x) a.val *
      pushBlock E (N + 1) t a.val b.val) =
      (fibreMatrix E (N + 1) B * NormedSpace.exp (t • arrayGenerator E (N + 1) B)) x b := by
    simp_rw [pushBlock_eq_array_exp]
    rfl
  rw [hl, he, Matrix.mul_apply, Finset.sum_eq_single (arrayTop b)]
  · rw [rowGenerator_succ, ← FiniteDoob.chamberKM_eq_exp]
    rfl
  · intro y _ hy
    rw [fibreMatrix_target_support E N B y b hy, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

                                                                        
                                                                                 
theorem arrayFibre_pushBlock_hasSum_allReal (E : Environment) (N : ℕ) (t : ℝ)
    (x : W (N + 1)) (b : State (N + 1)) :
    HasSum (fun a => arrayFibre E N x a * pushBlock E (N + 1) t a b)
      (gibbs E N (fun z => doobKM E (N + 1) t x.val z) b) := by
  by_cases hb : Admissible b
  · let B := max (x.val (Fin.last N)) (top b (Fin.last N)) + 1
    have hx (j : Fin (N + 1)) : x.val j < B :=
      lt_of_le_of_lt ((x.property.monotone (Fin.le_last j)).trans (Nat.le_max_left _ _))
        (Nat.lt_succ_self _)
    have hbtop (j : Fin (N + 1)) : top b j < B :=
      lt_of_le_of_lt (((admissible_top_strictMono b hb).monotone (Fin.le_last j)).trans
        (Nat.le_max_right _ _)) (Nat.lt_succ_self _)
    let xb : KM.Chamber (N + 1) B := ⟨fun j => ⟨x.val j, hx j⟩, x.property⟩
    let bb : ArrayBox (N + 1) B := ⟨b, hb, admissible_bounded_of_top b hb hbtop⟩
    have hxb : KM.chamberEmbed xb = x := Subtype.ext rfl
    have hbb : KM.chamberEmbed (arrayTop bb) = topChamber b := by
      apply Subtype.ext
      exact (topChamber_val b hb).symm
    have hs := arrayFibre_hasSum_finite E N B xb
      (fun a => pushBlock E (N + 1) t a b)
    rw [hxb] at hs
    have hc := finite_fibre_intertwining E N B t xb bb
    rw [hxb, hbb] at hc
    rw [gibbs_eq_fibre_density]
    change HasSum (fun a => arrayFibre E N x a * pushBlock E (N + 1) t a b)
      (chamberKM E (N + 1) t x (topChamber b) * arrayFibre E N (topChamber b) b)
    exact hc ▸ hs
  · have hz (a : State (N + 1)) : arrayFibre E N x a * pushBlock E (N + 1) t a b = 0 := by
      by_cases ha : Admissible a
      · rw [pushBlock_eq_zero_of_not_admissible E (N + 1) a b ha hb t, mul_zero]
      · rw [arrayFibre_eq_zero_of_not_admissible E N x a ha, zero_mul]
    simpa only [hz, gibbs, ite_eq_right hb] using (hasSum_zero : HasSum (fun _ : State (N + 1) => (0 : ℝ)) 0)

/-- The nonnegative-time source-facing fibre identity. -/
theorem arrayFibre_pushBlock_hasSum (E : Environment) (N : ℕ) (t : ℝ) (_ht : 0 ≤ t)
    (x : W (N + 1)) (b : State (N + 1)) :
    HasSum (fun a => arrayFibre E N x a * pushBlock E (N + 1) t a b)
      (gibbs E N (fun z => doobKM E (N + 1) t x.val z) b) :=
  arrayFibre_pushBlock_hasSum_allReal E N t x b

end DetStructures.Multilevel
