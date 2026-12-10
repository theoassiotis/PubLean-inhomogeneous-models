module

public import KM.Graphical.PoissonSkeleton

/-! The actual conservative sparse generator of the all-integer skeleton.
The channel rates erase off-lattice arrows and the reflecting-wall death
channel. Every row has a genuine finite signed sum and absolute row norm
at most twice the actual common clock bound. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal
namespace KM.Graphical.PoissonGenerator
open PoissonSkeleton LocalJumpLaw

def generator (E : BoundedPaths.Environment) (x y : ℤ) : ℝ :=
  atom (x+1) (channelRate E.rates x .right) y +
  atom (x-1) (channelRate E.rates x .left) y -
  atom x (channelRate E.rates x .right+channelRate E.rates x .left) y

def action (E : BoundedPaths.Environment) (x : ℤ) (f : ℤ → ℝ) : ℝ :=
  channelRate E.rates x .right * (f (x+1)-f x) +
  channelRate E.rates x .left * (f (x-1)-f x)

theorem generator_action_hasSum (E : BoundedPaths.Environment) (x : ℤ) (f : ℤ → ℝ) :
    HasSum (fun y => generator E x y * f y) (action E x f) := by
  have h := ((atom_hasSum (x+1) (channelRate E.rates x .right * f (x+1))).add
    (atom_hasSum (x-1) (channelRate E.rates x .left * f (x-1)))).sub
    (atom_hasSum x ((channelRate E.rates x .right+channelRate E.rates x .left)*f x))
  have he : channelRate E.rates x .right * f (x+1) +
      channelRate E.rates x .left * f (x-1) -
      (channelRate E.rates x .right+channelRate E.rates x .left)*f x = action E x f := by
    unfold action
    ring
  rw [he] at h
  simpa only [generator,sub_mul,add_mul,atom_mul] using h

theorem generator_hasSum (E : BoundedPaths.Environment) (x : ℤ) : HasSum (generator E x) 0 := by
  have h := generator_action_hasSum E x (fun _ => 1)
  simpa only [mul_one,action,sub_self,mul_zero,add_zero] using h

theorem generator_eq_clock_holding (E : BoundedPaths.Environment) (x y : ℤ) :
    generator E x y = E.clock * (holding E x y - DetStructures.delta x y) := by
  simp only [generator,holding,atom,DetStructures.delta,eq_comm]
  split_ifs <;> field_simp [E.clock_pos.ne'] <;> ring

theorem abs_generator (E : BoundedPaths.Environment) (x y : ℤ) :
    |generator E x y| = atom (x+1) (channelRate E.rates x .right) y +
      atom (x-1) (channelRate E.rates x .left) y +
      atom x (channelRate E.rates x .right+channelRate E.rates x .left) y := by
  have hr := channelRate_nonneg E x .right
  have hl := channelRate_nonneg E x .left
  by_cases hup : y=x+1
  · subst y
    simp [generator,atom,show x+1≠x-1 by omega,show x+1≠x by omega,abs_of_nonneg hr]
  · by_cases hdown : y=x-1
    · subst y
      simp [generator,atom,hup,show x-1≠x by omega,abs_of_nonneg hl]
    · by_cases hself : y=x
      · subst y
        simpa only [generator,atom,hup,hdown,ite_false,ite_true,zero_add,zero_sub,abs_neg] using
          abs_of_nonneg (add_nonneg hr hl)
      · simp [generator,atom,hup,hdown,hself]

theorem abs_generator_hasSum (E : BoundedPaths.Environment) (x : ℤ) :
    HasSum (fun y => |generator E x y|)
      (2*(channelRate E.rates x .right+channelRate E.rates x .left)) := by
  simp_rw [abs_generator]
  have h := ((atom_hasSum (x+1) (channelRate E.rates x .right)).add
    (atom_hasSum (x-1) (channelRate E.rates x .left))).add
    (atom_hasSum x (channelRate E.rates x .right+channelRate E.rates x .left))
  convert h using 1
  ring

theorem generator_summable (E : BoundedPaths.Environment) (x : ℤ) :
    Summable (generator E x) := (generator_hasSum E x).summable

theorem abs_generator_summable (E : BoundedPaths.Environment) (x : ℤ) :
    Summable (fun y => |generator E x y|) := (abs_generator_hasSum E x).summable

theorem generator_row_norm_bound (E : BoundedPaths.Environment) (x : ℤ) :
    (∑' y, |generator E x y|) ≤ 2*E.clock := by
  rw [(abs_generator_hasSum E x).tsum_eq]
  exact mul_le_mul_of_nonneg_left (PoissonSkeleton.totalRate_le E x) (by norm_num)

end KM.Graphical.PoissonGenerator
