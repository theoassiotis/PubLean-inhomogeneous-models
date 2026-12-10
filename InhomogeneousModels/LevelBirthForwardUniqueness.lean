module

public import InhomogeneousModels.LevelBirthArrayDifferentiation

/-! Forward uniqueness follows from the strict increase of a finite array's
particle sum at every nontrivial clock attempt. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Filter
open scoped BigOperators
namespace InhomogeneousModels.LevelBirthArray

/-- Uniqueness of a scalar linear ODE with a common inhomogeneous term. -/
theorem scalar_linear_unique (d : ℝ) (f g h : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (d * f t + h t) t)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (d * g t + h t) t)
    (hzero : f 0 = g 0) (t : ℝ) (ht : 0 ≤ t) : f t = g t := by
  let F (s : ℝ) := Real.exp (-d*s) * (f s - g s)
  have hF (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F 0 s := by
    have he := (((hasDerivAt_id s).const_mul (-d)).exp)
    convert he.mul ((hf s hs).sub (hg s hs)) using 1
    · rfl
    · simp only [id_eq, mul_one, Pi.sub_apply]
      ring
  have hconst := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun _ => 0) (C := 0)
    (fun s hs => (hF s hs).hasDerivWithinAt) (fun _ _ => by simp)
    (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht)
  have hval : F t = 0 := by
    have hnorm : ‖F t - F 0‖ = 0 := le_antisymm (by simpa using hconst) (norm_nonneg _)
    simpa [F, hzero] using sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left (Real.exp_ne_zero _))

                                                                             
                                                                          
theorem rank_forward_unique {A : Type*} (rank : A → ℕ) (S : A → Finset A)
    (hlower : ∀ z q, q ∈ S z → rank q < rank z)
    (diag : A → ℝ) (R : A → A → ℝ) (F G : ℝ → A → ℝ)
    (hF : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (fun s => F s z)
      (diag z * F t z + ∑ q ∈ S z, R q z * F t q) t)
    (hG : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (fun s => G s z)
      (diag z * G t z + ∑ q ∈ S z, R q z * G t q) t)
    (hzero : ∀ z, F 0 z = G 0 z) (t : ℝ) (ht : 0 ≤ t) (z : A) : F t z = G t z := by
  suffices H : ∀ n z, rank z = n → ∀ t, 0 ≤ t → F t z = G t z from H (rank z) z rfl t ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz t ht
    have he (s : ℝ) (hs : 0 ≤ s) :
        (∑ q ∈ S z, R q z * F s q) = ∑ q ∈ S z, R q z * G s q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [ih (rank q) (by simpa [hz] using hlower z q hq) q rfl s hs]
    exact scalar_linear_unique (diag z) (fun s => F s z) (fun s => G s z)
      (fun s => ∑ q ∈ S z, R q z * F s q)
      (fun s hs => hF s hs z) (fun s hs => by rw [he s hs]; exact hG s hs z)
      (hzero z) t ht

                                                                                
def rank {N : ℕ} (z : Array N) : ℕ := ∑ q : Slot N, z.val q.1 q.2

theorem rank_lt_of_le_ne {N : ℕ} (q z : Array N) (hle : q.val ≤ z.val) (hne : q ≠ z) :
    rank q < rank z := by
  apply Finset.sum_lt_sum (fun r _ => hle r.1 r.2)
  by_contra hn
  push_neg at hn
  apply hne
  apply Subtype.ext
  funext n i
  exact le_antisymm (hle n i) (hn ⟨n,i⟩ (Finset.mem_univ _))

                                                                              
                                                                    
theorem forward_unique (b : ℕ → Rates) {N : ℕ} (F G : ℝ → Array N → ℝ)
    (hF : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (fun s => F s z)
      (∑ q ∈ predecessors z, F t q * generator b q z) t)
    (hG : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (fun s => G s z)
      (∑ q ∈ predecessors z, G t q * generator b q z) t)
    (hzero : ∀ z, F 0 z = G 0 z) (t : ℝ) (ht : 0 ≤ t) (z : Array N) : F t z = G t z := by
  have hlower (z q : Array N) (hq : q ∈ (predecessors z).erase z) : rank q < rank z :=
    rank_lt_of_le_ne q z ((mem_predecessors q z).mp (Finset.mem_of_mem_erase hq))
      (Finset.ne_of_mem_erase hq)
  have he (H : Array N → ℝ) (z : Array N) :
      (∑ q ∈ predecessors z, H q * generator b q z) =
        generator b z z * H z + ∑ q ∈ (predecessors z).erase z, generator b q z * H q := by
    rw [← Finset.add_sum_erase (predecessors z) (fun q => H q * generator b q z)
      (show z ∈ predecessors z by simp)]
    simp_rw [mul_comm]
  exact rank_forward_unique rank (fun z => (predecessors z).erase z) hlower
    (fun z => generator b z z) (generator b) F G
    (fun t ht z => by simpa only [he] using hF t ht z)
    (fun t ht z => by simpa only [he] using hG t ht z) hzero t ht z

end InhomogeneousModels.LevelBirthArray
