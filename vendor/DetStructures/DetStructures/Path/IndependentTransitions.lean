module

public import DetStructures.Path.ProductSemigroup
public import DetStructures.KarlinMcGregor.Generator

                                                                        
                                                                         
                                                                    

                                                                    
                                         
                                                                              
                                                                          
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator

namespace DetStructures.Path

def embedRow {N B : ℕ} (x : Fin N → Fin B) : Row N := fun i => (x i).val

theorem embedRow_injective (N B : ℕ) : Function.Injective (@embedRow N B) := by
  intro x y h
  funext i
  exact Fin.ext (congrFun h i)

def fullStep (E : Environment) (N B : ℕ) :
    Matrix (Fin N → Fin B) (Fin N → Fin B) ℝ :=
  fun x y => KM.scanStep E (embedRow x) (embedRow y)

theorem prod_delta {N : ℕ} (x y : Row N) : (∏ i, delta (x i) (y i)) = delta x y := by
  by_cases h : x = y
  · subst y
    simp [delta]
  · have hi : ∃ i, x i ≠ y i := by simpa only [funext_iff, not_forall] using h
    obtain ⟨i, hi⟩ := hi
    rw [show delta x y = 0 by simp [delta, h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta, hi])

theorem prod_delta_update {N : ℕ} (x y : Row N) (i : Fin N) (v : ℕ) :
    (∏ k ∈ Finset.univ.erase i, delta (x k) (y k)) * delta v (y i) =
      delta (Function.update x i v) y := by
  rw [← prod_delta]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · simp

theorem product_generator_eq_scan (E : Environment) (N B : ℕ) :
    ProductSemigroup.generator N (KM.generatorMatrix E B) =
      KM.jointClock E N • (fullStep E N B - 1) := by
  ext x y
  let a : Row N := embedRow x
  let b : Row N := embedRow y
  have heq : a = b ↔ x = y :=
    ⟨fun h => embedRow_injective N B h, fun h => congrArg embedRow h⟩
  have hd : delta a b = if x = y then 1 else 0 := by simp only [delta, heq]
  have hp (i : Fin N) : (∏ k ∈ Finset.univ.erase i, if x k = y k then (1 : ℝ) else 0) =
      ∏ k ∈ Finset.univ.erase i, delta (a k) (b k) := by
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : x k = y k
    · simp [delta, a, b, embedRow, hk]
    · have hv : (x k).val ≠ (y k).val := fun h => hk (Fin.ext h)
      simp [delta, a, b, embedRow, hk, hv]
  simp only [ProductSemigroup.generator, KM.generatorMatrix_delta, hp]
  have hterm (i : Fin N) :
      (∏ k ∈ Finset.univ.erase i, delta (a k) (b k)) *
        (E.rate (a i) * (delta (a i + 1) (b i) - delta (a i) (b i))) =
      E.rate (a i) * (delta (KM.rowJump a i) b - delta a b) := by
    rw [mul_comm (E.rate (a i)), ← mul_assoc, mul_sub,
      prod_delta_update, prod_delta_update, Function.update_eq_self]
    change (delta (KM.rowJump a i) b - delta a b) * E.rate (a i) = _
    ring
  change (∑ i, (∏ k ∈ Finset.univ.erase i, delta (a k) (b k)) *
    (E.rate (a i) * (delta (a i + 1) (b i) - delta (a i) (b i)))) = _
  simp only [hterm]
  rw [← KM.scan_generator E a b, hd]
  rfl

private theorem scanStep_mono (E : Environment) {N : ℕ} (x y : Row N)
    (h : KM.scanStep E x y ≠ 0) : x ≤ y := by
  have hj (i : Fin N) : x ≤ KM.rowJump x i := by
    intro k
    by_cases hk : k = i <;> simp [KM.rowJump, hk]
  by_cases he : x = y
  · exact he.le
  by_cases he' : ∃ i, KM.rowJump x i = y
  · obtain ⟨i, rfl⟩ := he'
    exact hj i
  · push Not at he'
    exact (h (by simp [KM.scanStep, delta, he, he'])).elim

theorem scan_matrixPower_eq_zero_of_not_le (E : Environment) {N : ℕ}
    (m : ℕ) (x y : Row N) (hxy : ¬ x ≤ y) :
    matrixPower (KM.scanStep E) m x y = 0 :=
  matrixPower_eq_zero_of_not_le (fun a b hab => by
    by_contra h
    exact hab (scanStep_mono E a b h)) m x y hxy

/-- An endpoint-containing finite box retains all unrestricted scan histories. -/
theorem scan_matrixPower_eq_finite (E : Environment) (N B m : ℕ)
    (x y : Fin N → Fin B) :
    matrixPower (KM.scanStep E) m (embedRow x) (embedRow y) =
      (fullStep E N B ^ m) x y := by
  induction m generalizing x with
  | zero =>
    simp [matrixPower, delta, Matrix.one_apply, (embedRow_injective N B).eq_iff]
  | succ m ih =>
    rw [matrixPower, pow_succ', Matrix.mul_apply]
    have hz (z : Row N) (hn : z ∉ Set.range (@embedRow N B)) :
        KM.scanStep E (embedRow x) z * matrixPower (KM.scanStep E) m z (embedRow y) = 0 := by
      have hzy : ¬ z ≤ embedRow y := by
        intro hzy
        apply hn
        exact ⟨fun i => ⟨z i, (hzy i).trans_lt (y i).isLt⟩, rfl⟩
      rw [scan_matrixPower_eq_zero_of_not_le E m z (embedRow y) hzy, mul_zero]
    have hs := ((embedRow_injective N B).hasSum_iff hz).mp
      (hasSum_fintype (fun z : Fin N → Fin B => KM.scanStep E (embedRow x) (embedRow z) *
        matrixPower (KM.scanStep E) m (embedRow z) (embedRow y)))
    change (∑' z : Row N, KM.scanStep E (embedRow x) z *
      matrixPower (KM.scanStep E) m z (embedRow y)) = _
    rw [hs.tsum_eq]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih]
    rfl

theorem scan_poisson_eq_product_finite (E : Environment) (N B : ℕ) (t : ℝ)
    (x y : Fin N → Fin B) :
    poissonEvolution (KM.jointClock E N) (KM.scanStep E) t (embedRow x) (embedRow y) =
      ∏ i, birth E t (x i).val (y i).val := by
  rw [poissonEvolution_eq_finitePoissonFlow _ _ _ embedRow
    (fun m => scan_matrixPower_eq_finite E N B m)]
  rw [finitePoissonFlow_eq_exp_generator, ← product_generator_eq_scan,
    ← ProductSemigroup.product_exp]
  change (∏ i, NormedSpace.exp (t • KM.generatorMatrix E B) (x i) (y i)) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [birth_eq_finitePoissonFlow, finitePoissonFlow_eq_exp_generator]
  rfl

/-- The actual unrestricted Poisson series has independent birth transition
weights, for every particle count including zero. This algebraic identity is
valid at all real times; process probabilities use t ≥ 0. -/
theorem independent_poissonEvolution (E : Environment) {N : ℕ} (t : ℝ) (x y : Row N) :
    poissonEvolution (KM.jointClock E N) (KM.scanStep E) t x y =
      ∏ i, birth E t (x i) (y i) := by
  let B := (∑ i, (x i + y i)) + 1
  have hb (i : Fin N) : x i < B ∧ y i < B := by
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le (x j + y j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  let a : Fin N → Fin B := fun i => ⟨x i, (hb i).1⟩
  let b : Fin N → Fin B := fun i => ⟨y i, (hb i).2⟩
  exact scan_poisson_eq_product_finite E N B t a b

/-- Finite products of the actual unrestricted transition weights factor by
particle. A Markov path construction may use this to identify its cylinders. -/
theorem scan_cylinder_factorization (E : Environment) (N m : ℕ)
    (duration : Fin m → ℝ) (states : Fin (m + 1) → Row N) :
    (∏ k : Fin m, poissonEvolution (KM.jointClock E N) (KM.scanStep E)
      (duration k) (states k.castSucc) (states k.succ)) =
      ∏ i : Fin N, ∏ k : Fin m,
        birth E (duration k) (states k.castSucc i) (states k.succ i) := by
  simp only [independent_poissonEvolution]
  exact Finset.prod_comm

end DetStructures.Path
