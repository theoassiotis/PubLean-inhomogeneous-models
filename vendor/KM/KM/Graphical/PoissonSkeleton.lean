module
public import KM.Graphical.LocalJumpLaw
public import KM.BoundedPaths

/-! An actual all-integer Poisson skeleton for the site-arrow rates.
Negative sites are absorbing, the wall death channel is exactly zero,
and the nonnegative component agrees with the existing source chain. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped ENNReal
namespace KM.Graphical.PoissonSkeleton
open LocalJumpLaw

def atom (x : ℤ) (c : ℝ) (y : ℤ) : ℝ := if y=x then c else 0

theorem atom_hasSum (x : ℤ) (c : ℝ) : HasSum (atom x c) c := hasSum_ite_eq x c

theorem atom_mul (x y : ℤ) (c : ℝ) (f : ℤ → ℝ) :
    atom x c y * f y = atom x (c * f x) y := by
  by_cases h : y=x <;> simp [atom,h]

def holding (E : BoundedPaths.Environment) (x y : ℤ) : ℝ :=
  atom (x+1) (channelRate E.rates x .right / E.clock) y +
  atom (x-1) (channelRate E.rates x .left / E.clock) y +
  atom x (1-(channelRate E.rates x .right + channelRate E.rates x .left)/E.clock) y

theorem totalRate_le (E : BoundedPaths.Environment) (x : ℤ) :
    channelRate E.rates x .right + channelRate E.rates x .left ≤ E.clock := by
  by_cases hx : 0 ≤ x
  · have hl : InLattice E.rates.lattice x := Or.inr hx
    simpa only [channelRate,hl,ite_true,Int.toNat_of_nonneg hx] using E.original_bound x.toNat
  · have hl : ¬ InLattice E.rates.lattice x := by simpa [InLattice,E.halfLine] using hx
    simp only [channelRate,hl,ite_false,zero_add]
    exact E.clock_pos.le

theorem holding_nonneg (E : BoundedPaths.Environment) (x y : ℤ) : 0 ≤ holding E x y := by
  have hr := div_nonneg (channelRate_nonneg E x .right) E.clock_pos.le
  have hl := div_nonneg (channelRate_nonneg E x .left) E.clock_pos.le
  have hs : 0 ≤ 1-(channelRate E.rates x .right+channelRate E.rates x .left)/E.clock :=
    sub_nonneg.mpr ((div_le_one E.clock_pos).mpr (totalRate_le E x))
  unfold holding atom
  split_ifs <;> positivity

def holdingAction (E : BoundedPaths.Environment) (x : ℤ) (f : ℤ → ℝ) : ℝ :=
  channelRate E.rates x .right/E.clock * f (x+1) +
  channelRate E.rates x .left/E.clock * f (x-1) +
  (1-(channelRate E.rates x .right+channelRate E.rates x .left)/E.clock) * f x

theorem holdingAction_hasSum (E : BoundedPaths.Environment) (x : ℤ) (f : ℤ → ℝ) :
    HasSum (fun y => holding E x y * f y) (holdingAction E x f) := by
  simp only [holding,add_mul,atom_mul]
  exact ((atom_hasSum (x+1) _).add (atom_hasSum (x-1) _)).add (atom_hasSum x _)

theorem holdingAction_eq_tsum (E : BoundedPaths.Environment) (x : ℤ) (f : ℤ → ℝ) :
    (∑' y, holding E x y * f y) = holdingAction E x f := (holdingAction_hasSum E x f).tsum_eq

theorem holding_hasSum (E : BoundedPaths.Environment) (x : ℤ) : HasSum (holding E x) 1 := by
  have h := holdingAction_hasSum E x (fun _ => 1)
  have he : holdingAction E x (fun _ => 1) = 1 := by unfold holdingAction; ring
  simpa only [mul_one,he] using h

theorem holding_countingProbability (E : BoundedPaths.Environment) (x : ℤ) :
    DetStructures.CountingProbability (holding E x) :=
  ⟨holding_nonneg E x,(holding_hasSum E x).summable,(holding_hasSum E x).tsum_eq⟩

def kernel (E : BoundedPaths.Environment) : ℝ → ℤ → ℤ → ℝ :=
  DetStructures.poissonEvolution E.clock (holding E)

theorem kernel_stochasticSemigroup (E : BoundedPaths.Environment) :
    DetStructures.StochasticSemigroup (kernel E) :=
  DetStructures.poissonEvolution_stochasticSemigroup (holding_countingProbability E) E.clock E.clock_pos.le

def embed : BoundedPaths.State → ℤ
  | none => -1
  | some n => n

@[simp] theorem embed_none : embed none = -1 := rfl
@[simp] theorem embed_some (n : ℕ) : embed (some n) = n := rfl

theorem embed_injective : Function.Injective embed := by
  intro x y h
  cases x <;> cases y <;> simp only [embed] at h
  · rfl
  · omega
  · omega
  · exact congrArg some (Int.ofNat_inj.mp h)

@[simp] theorem embed_down (n : ℕ) : embed (BoundedPaths.down n) = (n : ℤ)-1 := by
  cases n <;> simp [embed,BoundedPaths.down]

theorem holdingAction_embed (E : BoundedPaths.Environment) (x : BoundedPaths.State) (f : ℤ → ℝ) :
    holdingAction E (embed x) f = BoundedPaths.holdingAction E false x (f ∘ embed) := by
  cases x with
  | none =>
    have hn : ¬ InLattice E.rates.lattice (-1) := by simp [InLattice,E.halfLine]
    simp [holdingAction,embed,channelRate,hn,BoundedPaths.holdingAction]
  | some n =>
    have hn : InLattice E.rates.lattice (n : ℤ) := Or.inr (Int.natCast_nonneg n)
    simp only [holdingAction,embed_some,channelRate,hn,ite_true,BoundedPaths.holdingAction,
      BoundedPaths.birthRate,BoundedPaths.deathRate,Bool.false_eq_true,ite_false,
      Function.comp_apply,embed_down,Nat.cast_add,Nat.cast_one]
    ring

theorem matrixPower_embed (E : BoundedPaths.Environment) (m : ℕ) (x y : BoundedPaths.State) :
    DetStructures.matrixPower (holding E) m (embed x) (embed y) =
      DetStructures.matrixPower (BoundedPaths.holding E false) m x y := by
  induction m generalizing x with
  | zero => simp [DetStructures.matrixPower,DetStructures.delta,embed_injective.eq_iff]
  | succ m ih =>
    change (∑' z, holding E (embed x) z * DetStructures.matrixPower (holding E) m z (embed y)) =
      ∑' z, BoundedPaths.holding E false x z * DetStructures.matrixPower (BoundedPaths.holding E false) m z y
    rw [holdingAction_eq_tsum,BoundedPaths.holdingAction_eq_tsum,holdingAction_embed]
    have he : ((fun z : ℤ => DetStructures.matrixPower (holding E) m z (embed y)) ∘ embed) =
        fun z => DetStructures.matrixPower (BoundedPaths.holding E false) m z y := funext fun z => ih z
    rw [he]

theorem kernel_embed (E : BoundedPaths.Environment) (t : ℝ) (x y : BoundedPaths.State) :
    kernel E t (embed x) (embed y) = BoundedPaths.kernel E false t x y := by
  unfold kernel BoundedPaths.kernel DetStructures.poissonEvolution
  simp_rw [matrixPower_embed]

end KM.Graphical.PoissonSkeleton
