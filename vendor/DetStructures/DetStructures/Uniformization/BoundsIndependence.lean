module

public import DetStructures.Uniformization.BirthTruncation
public import DetStructures.Uniformization.FiniteTruncation
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed

                                                                            
                                                                            
                                                                  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures

def finitePoissonFlow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (p : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  Real.exp (-c * t) • NormedSpace.exp ((c * t) • p)

theorem finitePoissonFlow_eq_exp_generator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (p : Matrix ι ι ℝ) (t : ℝ) :
    finitePoissonFlow c p t = NormedSpace.exp (t • (c • (p - 1))) := by
  have hs (v : ℝ) : NormedSpace.exp (v • (1 : Matrix ι ι ℝ)) =
      Real.exp v • (1 : Matrix ι ι ℝ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix ι ι ℝ) v).symm
  have hc : Commute ((-c * t) • (1 : Matrix ι ι ℝ)) ((c * t) • p) :=
    ((Commute.one_left p).smul_left _).smul_right _
  calc
    finitePoissonFlow c p t = NormedSpace.exp ((-c * t) • (1 : Matrix ι ι ℝ)) *
        NormedSpace.exp ((c * t) • p) := by
      rw [hs, smul_mul_assoc, one_mul]
      rfl
    _ = NormedSpace.exp ((-c * t) • (1 : Matrix ι ι ℝ) + (c * t) • p) :=
      (NormedSpace.exp_add_of_commute hc).symm
    _ = NormedSpace.exp (t • (c • (p - 1))) := by
      congr 1
      module

theorem poissonEvolution_eq_finitePoissonFlow {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (p : α → α → ℝ) (q : Matrix ι ι ℝ) (e : ι → α)
    (he : ∀ n i j, matrixPower p n (e i) (e j) = (q ^ n) i j)
    (t : ℝ) (i j : ι) :
    poissonEvolution c p t (e i) (e j) = finitePoissonFlow c q t i j := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((c * t) • q)
  have h' := ((Pi.hasSum.mp ((Pi.hasSum.mp h) i)) j)
  have hsum : (∑' n : ℕ, (c * t) ^ n / (n.factorial : ℝ) *
      matrixPower p n (e i) (e j)) = NormedSpace.exp ((c * t) • q) i j := by
    convert h'.tsum_eq using 1
    congr 1
    funext n
    simp only [he, smul_pow, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [poissonEvolution, hsum]
  rfl

theorem birth_eq_finitePoissonFlow (E : Environment) (B : ℕ) (t : ℝ) (i j : Fin B) :
    birth E t i.val j.val = finitePoissonFlow (E.upper + 1) (birthStepMatrix E B) t i j :=
  poissonEvolution_eq_finitePoissonFlow _ _ _ Fin.val (birth_matrixPower_eq_finite E B) t i j

theorem pushBlock_eq_finitePoissonFlow (E : Environment) (N B : ℕ) (t : ℝ)
    (a b : FiniteBox N B) :
    pushBlock E N t (unbox a) (unbox b) =
      finitePoissonFlow (clockBound E N) (pushBlockStepMatrix E N B) t a b :=
  poissonEvolution_eq_finitePoissonFlow _ _ _ unbox
    (fun n => pushBlock_matrixPower_eq_finite E N B n) t a b

theorem birth_generator_eq (E : Environment) (x y : ℕ) :
    (E.upper + 1) * (birthStep E x y - delta x y) =
      E.rate x * (delta (x + 1) y - delta x y) :=
  (poissonEvolution_hasDerivAt_zero (birthStep_countingProbability E) (E.upper + 1) x y).unique
    (birth_hasDerivAt_zero E x y)

theorem pushBlock_generator_eq (E : Environment) (N : ℕ) (a b : State N) :
    clockBound E N * (discreteStep E N a b - delta a b) =
      ∑ c : Fin N × Fin N,
        clockRate E a c * (delta (jump a c.1 c.2) b - delta a b) :=
  (poissonEvolution_hasDerivAt_zero (discreteStep_countingProbability E N)
    (clockBound E N) a b).unique (pushBlock_hasDerivAt_zero E N a b)

theorem birth_finite_generator_congr (E F : Environment) (h : E.rate = F.rate) (B : ℕ) :
    (E.upper + 1) • (birthStepMatrix E B - 1) =
      (F.upper + 1) • (birthStepMatrix F B - 1) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    birthStepMatrix]
  have hd : delta i.val j.val = if i = j then 1 else 0 := by
    simp only [delta, Fin.val_injective.eq_iff]
  rw [← hd, birth_generator_eq, birth_generator_eq, h]

theorem pushBlock_finite_generator_congr (E F : Environment) (h : E.rate = F.rate)
    (N B : ℕ) : clockBound E N • (pushBlockStepMatrix E N B - 1) =
      clockBound F N • (pushBlockStepMatrix F N B - 1) := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    pushBlockStepMatrix]
  have hd : delta (unbox a) (unbox b) = if a = b then 1 else 0 := by
    simp only [delta, (unbox_injective N B).eq_iff]
  rw [← hd, pushBlock_generator_eq, pushBlock_generator_eq]
  simp only [clockRate, h]

theorem birth_bounds_independent (E F : Environment) (h : E.rate = F.rate) : birth E = birth F := by
  funext t x y
  let B := max x y + 1
  let i : Fin B := ⟨x, by dsimp only [B]; omega⟩
  let j : Fin B := ⟨y, by dsimp only [B]; omega⟩
  change birth E t i.val j.val = birth F t i.val j.val
  rw [birth_eq_finitePoissonFlow E B, birth_eq_finitePoissonFlow F B,
    finitePoissonFlow_eq_exp_generator, finitePoissonFlow_eq_exp_generator,
    birth_finite_generator_congr E F h]

theorem exists_common_finiteBox {N : ℕ} (a b : State N) :
    ∃ B : ℕ, ∃ a' b' : FiniteBox N B, unbox a' = a ∧ unbox b' = b := by
  let A := Finset.univ.sup (fun c : Fin N × Fin N => a c.1 c.2)
  let C := Finset.univ.sup (fun c : Fin N × Fin N => b c.1 c.2)
  let B := max A C + 1
  have ha (n i : Fin N) : a n i < B := by
    have h := Finset.le_sup (s := Finset.univ) (f := fun c : Fin N × Fin N => a c.1 c.2)
      (Finset.mem_univ (n, i))
    change a n i ≤ A at h
    dsimp only [B]
    omega
  have hb (n i : Fin N) : b n i < B := by
    have h := Finset.le_sup (s := Finset.univ) (f := fun c : Fin N × Fin N => b c.1 c.2)
      (Finset.mem_univ (n, i))
    change b n i ≤ C at h
    dsimp only [B]
    omega
  exact ⟨B, (fun n i => ⟨a n i, ha n i⟩), (fun n i => ⟨b n i, hb n i⟩), rfl, rfl⟩

theorem pushBlock_bounds_independent (E F : Environment) (h : E.rate = F.rate) (N : ℕ) :
    pushBlock E N = pushBlock F N := by
  funext t a b
  obtain ⟨B, a', b', rfl, rfl⟩ := exists_common_finiteBox a b
  rw [pushBlock_eq_finitePoissonFlow E N B, pushBlock_eq_finitePoissonFlow F N B,
    finitePoissonFlow_eq_exp_generator, finitePoissonFlow_eq_exp_generator,
    pushBlock_finite_generator_congr E F h]

theorem boundsIndependence : BoundsIndependenceTarget := by
  intro E F h
  exact ⟨birth_bounds_independent E F h, pushBlock_bounds_independent E F h⟩

end DetStructures
