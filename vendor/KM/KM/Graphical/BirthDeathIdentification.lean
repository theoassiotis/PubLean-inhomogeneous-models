module
public import KM.Graphical.JumpKernelBounds
public import KM.Graphical.PoissonGenerator
public import KM.StochasticOperators
public import KM.Graphical.BanachSemigroupUniqueness
public import KM.Graphical.ContractiveSemigroupContinuity

                                                                       
                                                                        
                                                 

                                                           
                                                                   
                                                                      
                                                                            
                                                                        
                                                                          
                                                                           
                                                                              
                                                        
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped BigOperators Topology BoundedContinuousFunction
namespace KM.Graphical.BirthDeathIdentification
open LocalJumpLaw PoissonGenerator

local instance : NormedAddCommGroup (ℤ →ᵇ ℝ) := BoundedContinuousFunction.instNormedAddCommGroup
local instance : NormedSpace ℝ (ℤ →ᵇ ℝ) := BoundedContinuousFunction.instNormedSpace

def outsideMass (R : Rates) (t : ℝ) (x : ℤ) : ℝ :=
  ∑' y : ℤ, if y≠x ∧ y≠x+1 ∧ y≠x-1 then RealSemigroup.kernel R t x y else 0

/-- Exact decomposition of the actual stochastic row into its three local
sites and the genuinely summable outside mass. -/
theorem local_mass_partition (R : Rates) (t : ℝ) (x : ℤ) :
    RealSemigroup.kernel R t x x + RealSemigroup.kernel R t x (x+1) +
      RealSemigroup.kernel R t x (x-1) + outsideMass R t x = 1 := by
  have h := (((hasSum_ite_eq x (RealSemigroup.kernel R t x x)).add
    (hasSum_ite_eq (x+1) (RealSemigroup.kernel R t x (x+1)))).add
    (hasSum_ite_eq (x-1) (RealSemigroup.kernel R t x (x-1)))).add
    (JumpKernelBounds.kernel_outside_hasSum R t x).summable.hasSum
  change HasSum _ (RealSemigroup.kernel R t x x + RealSemigroup.kernel R t x (x+1) +
    RealSemigroup.kernel R t x (x-1) + outsideMass R t x) at h
  have hrow : HasSum (RealSemigroup.kernel R t x)
      (RealSemigroup.kernel R t x x + RealSemigroup.kernel R t x (x+1) +
        RealSemigroup.kernel R t x (x-1) + outsideMass R t x) := by
    convert h using 1
    funext y
    by_cases h0 : y=x
    · subst y
      simp [show x≠x+1 by omega,show x≠x-1 by omega]
    · by_cases hu : y=x+1
      · subst y
        simp [show x+1≠x by omega,show x+1≠x-1 by omega]
      · by_cases hd : y=x-1
        · subst y
          simp [show x-1≠x by omega,show x-1≠x+1 by omega]
        · simp [h0,hu,hd]
  exact hrow.unique (RealSemigroup.kernel_hasSum R t x)

/-- Exact absolute row error decomposition, before applying uniform bounds. -/
theorem generator_error_hasSum (E : BoundedPaths.Environment) (t : ℝ) (x : ℤ) :
    HasSum (fun y => |RealSemigroup.kernel E.rates t x y-DetStructures.delta x y-t*PoissonGenerator.generator E x y|)
      (|RealSemigroup.kernel E.rates t x x-1+
          t*(channelRate E.rates x .right+channelRate E.rates x .left)| +
        |RealSemigroup.kernel E.rates t x (x+1)-channelRate E.rates x .right*t| +
        |RealSemigroup.kernel E.rates t x (x-1)-channelRate E.rates x .left*t| +
        outsideMass E.rates t x) := by
  let D := RealSemigroup.kernel E.rates t x x-1+t*(channelRate E.rates x .right+channelRate E.rates x .left)
  let A := RealSemigroup.kernel E.rates t x (x+1)-channelRate E.rates x .right*t
  let B := RealSemigroup.kernel E.rates t x (x-1)-channelRate E.rates x .left*t
  have h := (((hasSum_ite_eq x |D|).add (hasSum_ite_eq (x+1) |A|)).add
    (hasSum_ite_eq (x-1) |B|)).add (JumpKernelBounds.kernel_outside_hasSum E.rates t x).summable.hasSum
  change HasSum _ (|D|+|A|+|B|+outsideMass E.rates t x) at h
  change HasSum _ (|D|+|A|+|B|+outsideMass E.rates t x)
  convert h using 1
  funext y
  by_cases h0 : y=x
  · subst y
    simp only [PoissonGenerator.generator,PoissonSkeleton.atom,DetStructures.delta,ite_true,
      show ¬ x=x+1 by omega,show ¬ x=x-1 by omega,ite_false,zero_sub,
      ne_eq,not_true_eq_false,false_and,add_zero]
    dsimp only [D]
    congr 1
    ring
  · by_cases hu : y=x+1
    · subst y
      simp [PoissonGenerator.generator,PoissonSkeleton.atom,DetStructures.delta,h0,
        show x+1≠x-1 by omega,show x≠x+1 by omega,A]
      congr 1
      ring
    · by_cases hd : y=x-1
      · subst y
        simp [PoissonGenerator.generator,PoissonSkeleton.atom,DetStructures.delta,h0,hu,
          show x≠x-1 by omega,B]
        congr 1
        ring
      · simp [PoissonGenerator.generator,PoissonSkeleton.atom,DetStructures.delta,h0,hu,hd,Ne.symm h0,
          abs_of_nonneg (RealSemigroup.kernel_nonneg E.rates t x y)]

/-- Genuine summability of the full actual graphical generator error row. -/
theorem generator_error_summable (E : BoundedPaths.Environment) (t : ℝ) (x : ℤ) :
    Summable (fun y => |RealSemigroup.kernel E.rates t x y-DetStructures.delta x y-t*PoissonGenerator.generator E x y|) :=
  (generator_error_hasSum E t x).summable

/-- Uniform quadratic absolute row error for every integer starting site,
including erased negative channels and the reflecting wall. -/
theorem generator_error_bound (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    (∑' y, |RealSemigroup.kernel E.rates t x y-DetStructures.delta x y-t*PoissonGenerator.generator E x y|) ≤
      32*E.clock^2*t^2 := by
  let A := RealSemigroup.kernel E.rates t x (x+1)-channelRate E.rates x .right*t
  let B := RealSemigroup.kernel E.rates t x (x-1)-channelRate E.rates x .left*t
  let D := RealSemigroup.kernel E.rates t x x-1+t*(channelRate E.rates x .right+channelRate E.rates x .left)
  have hm := local_mass_partition E.rates t x
  have hD : D = -(A+B+outsideMass E.rates t x) := by dsimp [D,A,B]; linear_combination hm
  have hT : 0 ≤ outsideMass E.rates t x := tsum_nonneg fun y => by
    split_ifs
    · exact RealSemigroup.kernel_nonneg E.rates t x y
    · exact le_rfl
  have hbD : |D| ≤ |A|+|B|+outsideMass E.rates t x := by
    rw [hD,abs_neg]
    calc
      _ ≤ |A+B|+|outsideMass E.rates t x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hT]; linarith [abs_add_le A B]
  have hA : |A| ≤ 4*E.clock^2*t^2 :=
    JumpKernelBounds.kernel_jump_error_uniform E t ht x .right
  have hB : |B| ≤ 4*E.clock^2*t^2 :=
    JumpKernelBounds.kernel_jump_error_uniform E t ht x .left
  have hOut := JumpKernelBounds.kernel_outside_error_uniform E t ht x
  change outsideMass E.rates t x ≤ 8*E.clock^2*t^2 at hOut
  rw [(generator_error_hasSum E t x).tsum_eq]
  change |D|+|A|+|B|+outsideMass E.rates t x ≤ _
  linarith

/-- Actual stochastic row witness at every real time. -/
theorem kernelProbability (E : BoundedPaths.Environment) (t : ℝ) (x : ℤ) :
    DetStructures.CountingProbability (RealSemigroup.kernel E.rates t x) :=
  ⟨RealSemigroup.kernel_nonneg E.rates t x,(RealSemigroup.kernel_hasSum E.rates t x).summable,
    (RealSemigroup.kernel_hasSum E.rates t x).tsum_eq⟩

/-- Actual graphical stochastic operator on bounded real functions. -/
def graphicalOperator (E : BoundedPaths.Environment) (t : ℝ) : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ) :=
  StochasticOperators.stochasticOperator (RealSemigroup.kernel E.rates t) (kernelProbability E t)

/-- Actual bounded conservative generator operator. -/
def generatorOperator (E : BoundedPaths.Environment) : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ) :=
  StochasticOperators.operator (PoissonGenerator.generator E) (2*E.clock)
    (mul_nonneg (by norm_num) E.clock_pos.le) (generator_summable E)
    (fun x => by simpa only [Real.norm_eq_abs] using generator_row_norm_bound E x)

theorem norm_graphicalOperator_le (E : BoundedPaths.Environment) (t : ℝ) : ‖graphicalOperator E t‖ ≤ 1 :=
  StochasticOperators.norm_stochasticOperator_le _ _

@[simp] theorem graphicalOperator_zero (E : BoundedPaths.Environment) : graphicalOperator E 0 = 1 := by
  ext f x
  simp [graphicalOperator,StochasticOperators.stochasticOperator_apply,RealSemigroup.kernel_zero,
    DetStructures.delta]

/-- Actual graphical CK on the canonical bounded-function operator space. -/
theorem graphicalOperator_add (E : BoundedPaths.Environment) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    graphicalOperator E (s+t) = graphicalOperator E s * graphicalOperator E t := by
  apply StochasticOperators.stochasticOperator_comp
  intro x y
  exact (RealSemigroup.kernel_chapman_kolmogorov E s t hs ht x y).tsum_eq.symm

/-- The sparse actual generator and the uniformized holding generator are
the same bounded operator, not merely the same pointwise matrix entries. -/
theorem generatorOperator_eq (E : BoundedPaths.Environment) :
    generatorOperator E = E.clock •
      (StochasticOperators.stochasticOperator (PoissonSkeleton.holding E)
        (PoissonSkeleton.holding_countingProbability E) - 1) := by
  ext f x
  change (∑' y, PoissonGenerator.generator E x y*f y) =
    E.clock * ((∑' y, PoissonSkeleton.holding E x y*f y)-f x)
  rw [(generator_action_hasSum E x f).tsum_eq,PoissonSkeleton.holdingAction_eq_tsum]
  unfold PoissonGenerator.action PoissonSkeleton.holdingAction
  field_simp [E.clock_pos.ne']
  ring

/-- Uniform actual row error supplies the graphical right derivative in
operator norm at zero. -/
theorem graphicalOperator_hasDerivWithinAt_zero (E : BoundedPaths.Environment) :
    HasDerivWithinAt (graphicalOperator E) (generatorOperator E) (Ici 0) 0 := by
  apply StochasticOperators.hasDerivWithinAt_zero_of_quadratic_remainder
    (graphicalOperator E) (generatorOperator E) (32*E.clock^2)
  intro h hh _hh1
  rw [graphicalOperator_zero]
  apply StochasticOperators.norm_stochasticOperator_remainder_le
  · positivity
  · intro x
    simpa only [Real.norm_eq_abs] using generator_error_bound E h hh x

/-- Actual operator-norm continuity on nonnegative time, supplied by
contractivity, graphical CK and the proved right derivative at zero. -/
theorem graphicalOperator_continuousOn (E : BoundedPaths.Environment) :
    ContinuousOn (graphicalOperator E) (Ici 0) :=
  ContractiveSemigroupContinuity.continuousOn_of_right_zero (graphicalOperator E)
    (graphicalOperator_zero E) (graphicalOperator_add E)
    (fun t _ht => norm_graphicalOperator_le E t)
    (graphicalOperator_hasDerivWithinAt_zero E).continuousWithinAt

/-- The actual graphical bounded operator is the bounded-generator
exponential. Every continuity and generator premise is supplied. -/
theorem graphicalOperator_eq_exp (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) :
    graphicalOperator E t = NormedSpace.exp (t • generatorOperator E) :=
  BanachSemigroupUniqueness.eq_exp_of_right_semigroup (graphicalOperator E) (generatorOperator E)
    (graphicalOperator_zero E) (graphicalOperator_continuousOn E) (graphicalOperator_add E)
    (graphicalOperator_hasDerivWithinAt_zero E) t ht

/-- Actual graphical birth-death identification on the whole integer line.
Negative sites retain their true absorbing Dirac rows; the wall rates are
the actual erased channel rates. No generator identification is assumed. -/
theorem kernel_eq_poisson (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    RealSemigroup.kernel E.rates t x y = PoissonSkeleton.kernel E t x y := by
  have h := congrArg (fun A : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ) => A (StochasticOperators.indicator y) x)
    (graphicalOperator_eq_exp E t ht)
  simp only [graphicalOperator,StochasticOperators.stochasticOperator_indicator] at h
  change RealSemigroup.kernel E.rates t x y =
    (NormedSpace.exp (t • generatorOperator E)) (StochasticOperators.indicator y) x at h
  rw [generatorOperator_eq E] at h
  exact h.trans (StochasticOperators.poissonEvolution_eq_exp_indicator (PoissonSkeleton.holding E)
    (PoissonSkeleton.holding_countingProbability E) E.clock t x y).symm

/-- Live-site specialization of the actual graphical identification with
the original bounded reflecting source chain. -/
theorem kernel_eq_boundedPaths (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    RealSemigroup.kernel E.rates t (n : ℤ) (m : ℤ) =
      BoundedPaths.kernel E false t (some n) (some m) := by
  rw [kernel_eq_poisson E t ht]
  exact PoissonSkeleton.kernel_embed E t (some n) (some m)

end KM.Graphical.BirthDeathIdentification
