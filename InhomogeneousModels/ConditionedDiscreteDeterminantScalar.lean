module

public import InhomogeneousModels.ConditionedDiscreteDeterminant
public import InhomogeneousModels.LevelTiltScalarContour

/-! Local scalar contour identification with no spread assumption. It follows
the finite triangular resolvent recurrence: multiplication by 1+z is the
backward geometric difference operator. This is an efficient proof of the
external scalar input to the source's unchanged determinant/Doob route. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace InhomogeneousModels.ConditionedDiscrete.Determinant

theorem toeplitz_symbol_congr (a : Rates) (C : Contour) {f g : ℂ → ℂ}
    (h : EqOn f g C.trace) (x y : ℕ) : toeplitz a C f x y=toeplitz a C g x y := by
  unfold toeplitz
  congr 1
  exact C.integral_congr (fun z hz => by rw [h hz])

/-- The local multiplication recurrence from p_{x+1}=(1-z/a_x)p_x. -/
theorem toeplitz_affine_mul {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {g : ℂ → ℂ} (hg : ContinuousOn g C.trace) (α β : ℂ) (x y : ℕ) :
    toeplitz a C (fun z => (α+β*z)*g z) x y=
      (α+β*(a.atSite x : ℂ))*toeplitz a C g x y-
        (β*(a.atSite x : ℂ))*toeplitz a C g (x+1) y := by
  have hc (k : ℕ) : ContinuousOn (fun z => p a k z / p a (y+1) z * g z) C.trace :=
    ((differentiable_p a k).continuous.continuousOn.div
      (differentiable_p a (y+1)).continuous.continuousOn (fun z hz => p_ne_zero_on_trace hC (y+1) hz)).mul hg
  have he : EqOn (fun z => p a x z / p a (y+1) z * ((α+β*z)*g z))
      (fun z => (α+β*(a.atSite x : ℂ))*(p a x z / p a (y+1) z*g z)-
        (β*(a.atSite x : ℂ))*(p a (x+1) z / p a (y+1) z*g z)) C.trace := by
    intro z hz
    dsimp only
    simp only [p_succ a x z]
    field_simp [a.atSite_ne_zero x,p_ne_zero_on_trace hC (y+1) hz]
    ring
  unfold toeplitz
  rw [C.integral_congr he,C.integral_sub ((hc x).const_mul (α+β*(a.atSite x : ℂ)))
    ((hc (x+1)).const_mul (β*(a.atSite x : ℂ))),C.integral_const_mul,C.integral_const_mul]
  ring

theorem toeplitz_one_local {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0<R) (hC : RateContour a R C) (x y : ℕ) :
    toeplitz a C (fun _ => 1) x y=((delta x y : ℝ) : ℂ) := by
  have h := lemma314 a R C hR hC 0 x y
  change toeplitz a C (birthSymbol 0) x y=(birthMass a 0 x y : ℂ) at h
  rw [birthMass_zero] at h
  have he : birthSymbol 0=(fun _ : ℂ => 1) := by funext z; simp [birthSymbol]
  rw [he] at h
  by_cases hxy : x=y <;> simpa only [delta,hxy,ite_true,ite_false,Complex.ofReal_one,Complex.ofReal_zero] using h

/-- Literal Bernoulli powers satisfy the local two-term backward equation. -/
theorem bernoulliPower_succ (a : Rates) (t x y : ℕ) :
    kernelPower (bernoulliMass a 1) (t+1) x y=
      (1-a.atSite x)*kernelPower (bernoulliMass a 1) t x y+
        a.atSite x*kernelPower (bernoulliMass a 1) t (x+1) y := by
  have he (z : ℕ) : bernoulliMass a 1 x z=
      a.atSite x*(delta (x+1) z : ℝ)+(1-a.atSite x)*delta x z := by
    by_cases hz : z=x+1
    · subst z; simp [bernoulliMass,delta]
    · by_cases hx : z=x
      · subst z; simp [bernoulliMass,delta]
      · simp [bernoulliMass,delta,hz,hx,Ne.symm hz,Ne.symm hx]
  simp only [kernelPower,compose,he,add_mul]
  have hs (z : ℕ) (b : ℝ) : Summable (fun c => b*delta z c*kernelPower (bernoulliMass a 1) t c y) := by
    apply (hasSum_single z (fun c hc => ?_)).summable
    simp [delta,Ne.symm hc]
  rw [(hs (x+1) _).tsum_add (hs x _)]
  simp [delta,eq_comm,add_comm]

theorem bernoulliPower_eq_toeplitz {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0<R) (hC : RateContour a R C) (t x y : ℕ) :
    ((kernelPower (bernoulliMass a 1) t x y : ℝ) : ℂ)=
      toeplitz a C (fun z => (bernoulliSymbol 1 z)^t) x y := by
  induction t generalizing x with
  | zero => simpa only [kernelPower,pow_zero] using (toeplitz_one_local hR hC x y).symm
  | succ t ih =>
    have hg : ContinuousOn (fun z => (bernoulliSymbol 1 z)^t) C.trace :=
      ((differentiable_bernoulliSymbol 1).pow t).continuous.continuousOn
    have h := toeplitz_affine_mul hC (g := fun z => (bernoulliSymbol 1 z)^t) hg 1 (-1) x y
    have he : (fun z : ℂ => (1+(-1)*z)*(bernoulliSymbol 1 z)^t)=
        (fun z => (bernoulliSymbol 1 z)^(t+1)) := by
      funext z
      simp only [bernoulliSymbol,Complex.ofReal_one,one_mul,pow_succ]
      ring
    rw [he] at h
    rw [bernoulliPower_succ]
    push_cast
    rw [ih,ih]
    rw [h]
    ring

/-- The elementary geometric scalar mass is its first holding atom plus a
passage to x+1 followed by the same geometric law. -/
theorem geometricMass_backward (a : Rates) (x z : ℕ) :
    geometricMass a 1 x z=
      (1/(1+a.atSite x))*(delta x z : ℝ)+
        (a.atSite x/(1+a.atSite x))*geometricMass a 1 (x+1) z := by
  by_cases he : z=x
  · subst z
    simp [geometricMass,geometricTail,delta]
  · by_cases hxz : x<z
    · have ht : geometricTail a 1 x z=
          (a.atSite x/(1+a.atSite x))*geometricTail a 1 (x+1) z := by
        unfold geometricTail
        rw [Finset.prod_eq_prod_Ico_succ_bot hxz]
        simp only [one_mul]
      simp only [geometricMass,show x≤z by omega,show x+1≤z by omega,ite_true,
        one_mul,delta,ite_eq_right (Ne.symm he),mul_zero,zero_add,ht]
      ring
    · have hz : z<x := by omega
      simp [geometricMass,delta,Nat.not_le_of_lt hz,show ¬x+1≤z by omega,Ne.symm he]

/-- Exact finite support at a fixed terminal site justifies the geometric
resolvent recurrence, independently of any infinite-row normalization. -/
theorem geometricPower_resolvent (a : Rates) (t x y : ℕ) :
    (1+a.atSite x)*kernelPower (geometricMass a 1) (t+1) x y-
      a.atSite x*kernelPower (geometricMass a 1) (t+1) (x+1) y=
        kernelPower (geometricMass a 1) t x y := by
  have hu : UpperTriangular (geometricMass a 1) := baseMass_upperTriangular a .geometric
  have hp := power_upperTriangular _ hu t
  have hs (u : ℕ) : Summable (fun z => geometricMass a 1 u z*kernelPower (geometricMass a 1) t z y) := by
    apply summable_of_ne_finset_zero (s := Finset.range (y+1))
    intro z hz
    rw [hp z y (by have := Finset.mem_range.not.mp hz; omega),mul_zero]
  have hd : Summable (fun z => (delta x z : ℝ)*kernelPower (geometricMass a 1) t z y) := by
    apply (hasSum_single x (fun z hz => ?_)).summable
    simp [delta,Ne.symm hz]
  have hrec : kernelPower (geometricMass a 1) (t+1) x y=
      (1/(1+a.atSite x))*kernelPower (geometricMass a 1) t x y+
        (a.atSite x/(1+a.atSite x))*kernelPower (geometricMass a 1) (t+1) (x+1) y := by
    change (∑' z, geometricMass a 1 x z*kernelPower (geometricMass a 1) t z y)=_
    have he : (fun z => geometricMass a 1 x z*kernelPower (geometricMass a 1) t z y)=
        (fun z => ((1/(1+a.atSite x))*(delta x z : ℝ)+
          (a.atSite x/(1+a.atSite x))*geometricMass a 1 (x+1) z)*
            kernelPower (geometricMass a 1) t z y) := by
      funext z
      rw [geometricMass_backward a x z]
    rw [he]
    simp only [add_mul,mul_assoc]
    rw [(hd.mul_left _).tsum_add ((hs (x+1)).mul_left _),tsum_mul_left,tsum_mul_left]
    simp only [delta,ite_mul,zero_mul,one_mul]
    rw [tsum_eq_single x]
    · simp only [ite_true]
      rfl
    · intro z hz
      simp [Ne.symm hz]
  rw [hrec]
  have hn : (1+a.atSite x : ℝ)≠0 := by have := a.atSite_pos x; positivity
  field_simp
  ring

theorem geometric_toeplitz_resolvent {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) (hR1 : R≤1) (t x y : ℕ) :
    (1+(a.atSite x : ℂ))*toeplitz a C (fun z => (geometricSymbol 1 z)^(t+1)) x y-
      (a.atSite x : ℂ)*toeplitz a C (fun z => (geometricSymbol 1 z)^(t+1)) (x+1) y=
        toeplitz a C (fun z => (geometricSymbol 1 z)^t) x y := by
  have hg : DifferentiableOn ℂ (fun z => (geometricSymbol 1 z)^(t+1)) (halfPlane R) :=
    (differentiableOn_geometricSymbol zero_le_one (by simpa using hR1)).pow (t+1)
  have h := toeplitz_affine_mul hC (g := fun z => (geometricSymbol 1 z)^(t+1))
    (hg.continuousOn.mono (fun _ hz => hC.1 (Or.inl hz))) 1 1 x y
  have he : toeplitz a C (fun z => (1+1*z)*(geometricSymbol 1 z)^(t+1)) x y=
      toeplitz a C (fun z => (geometricSymbol 1 z)^t) x y := by
    apply toeplitz_symbol_congr
    intro z hz
    have hn : (1+z : ℂ)≠0 := by
      have hr := hC.1 (Or.inl hz)
      change -R<z.re at hr
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
      linarith
    simp only [geometricSymbol,Complex.ofReal_one,one_mul,pow_succ]
    calc
      _ = ((1+z)*(1+z)⁻¹)*((1+z)⁻¹)^t := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]
  rw [he] at h
  simpa only [one_mul] using h.symm

private theorem backward_unique (a : Rates) (y : ℕ) (F G : ℕ → ℂ)
    (hF : ∀ x, y<x → F x=0) (hG : ∀ x, y<x → G x=0)
    (hr : ∀ x, (1+(a.atSite x : ℂ))*F x-(a.atSite x : ℂ)*F (x+1)=
      (1+(a.atSite x : ℂ))*G x-(a.atSite x : ℂ)*G (x+1)) : ∀ x, F x=G x := by
  have hi (k : ℕ) : ∀ x, y<x+k → F x=G x := by
    induction k with
    | zero => intro x hx; rw [hF x (by omega),hG x (by omega)]
    | succ k ih =>
      intro x hx
      have hs : F (x+1)=G (x+1) := ih (x+1) (by omega)
      have hm := hr x
      rw [hs] at hm
      have hc := sub_left_inj.mp hm
      have hn : (1+(a.atSite x : ℂ))≠0 := by
        exact_mod_cast (by have := a.atSite_pos x; positivity : (1+a.atSite x : ℝ)≠0)
      exact mul_left_cancel₀ hn hc
  exact fun x => hi (y+1) x (by omega)

/-- Actual geometric time powers equal the source contour symbol powers on
any rate contour in Re z>-R, 0<R≤1, with no spread condition. -/
theorem geometricPower_eq_toeplitz {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0<R) (hR1 : R≤1) (hC : RateContour a R C) (t x y : ℕ) :
    ((kernelPower (geometricMass a 1) t x y : ℝ) : ℂ)=
      toeplitz a C (fun z => (geometricSymbol 1 z)^t) x y := by
  induction t generalizing x with
  | zero => simpa only [kernelPower,pow_zero] using (toeplitz_one_local hR hC x y).symm
  | succ t ih =>
    apply backward_unique a y
      (fun u => ((kernelPower (geometricMass a 1) (t+1) u y : ℝ) : ℂ))
      (fun u => toeplitz a C (fun z => (geometricSymbol 1 z)^(t+1)) u y) ?_ ?_ ?_ x
    · intro u hu
      have htri : UpperTriangular (geometricMass a 1) := baseMass_upperTriangular a .geometric
      rw [power_upperTriangular (geometricMass a 1) htri (t+1) u y hu]
      rfl
    · intro u hu
      exact toeplitz_eq_zero_of_lt hC
        ((differentiableOn_geometricSymbol zero_le_one (by simpa using hR1)).pow (t+1)) hu
    · intro u
      have h := congrArg Complex.ofReal (geometricPower_resolvent a t u y)
      push_cast at h
      rw [h,geometric_toeplitz_resolvent hC hR1]
      exact ih u

end InhomogeneousModels.ConditionedDiscrete.Determinant
