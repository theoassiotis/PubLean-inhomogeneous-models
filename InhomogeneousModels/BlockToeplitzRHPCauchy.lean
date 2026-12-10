module

public import InhomogeneousModels.BlockToeplitzRHPDivision

/-! Exact rational-part Cauchy transforms for the constructive source RHP. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
namespace InhomogeneousModels.BlockToeplitzRHP

def cauchy (C : Contour) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  C.integral (fun s => F s*(s-z)⁻¹)

theorem inverse_sub_continuousOn (C : Contour) {z : ℂ} (hz : z∉C.trace) :
    ContinuousOn (fun s : ℂ => (s-z)⁻¹) C.trace :=
  (continuousOn_id.sub continuousOn_const).inv₀ (fun s hs => sub_ne_zero.mpr
    (by intro he; change s=z at he; exact hz (he ▸ hs)))

theorem cauchy_add (C : Contour) (F G : ℂ → ℂ) (hF : ContinuousOn F C.trace)
    (hG : ContinuousOn G C.trace) {z : ℂ} (hz : z∉C.trace) :
    cauchy C (fun s => F s+G s) z=cauchy C F z+cauchy C G z := by
  unfold cauchy
  simp_rw [add_mul]
  exact C.integral_add (hF.mul (inverse_sub_continuousOn C hz))
    (hG.mul (inverse_sub_continuousOn C hz))

theorem cauchy_const_mul (C : Contour) (c : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    cauchy C (fun s => c*F s) z=c*cauchy C F z := by
  unfold cauchy
  simp_rw [mul_assoc]
  exact C.integral_const_mul c _

theorem principalPart_cauchy_inside (C : Contour) (nodes : List ℂ)
    (hn : ∀ b∈nodes,b∈C.inside) (F : ℂ → ℂ) {z : ℂ} (hz : z∈C.inside) :
    cauchy C (principalPart nodes F) z=0 := by
  induction nodes generalizing F with
  | nil => simp [cauchy,principalPart,C.integral_zero]
  | cons b bs ih =>
    have hnbs : ∀ c∈bs,c∈C.inside := fun c hc => hn c (List.mem_cons_of_mem _ hc)
    change cauchy C (fun s => principalPart bs (dslope F b) s+F b*inverseProduct (b::bs) s) z=0
    rw [cauchy_add C _ _ (principalPart_continuousOn C bs (dslope F b) (fun c hc => (hnbs c hc).1))
      ((inverseProduct_continuousOn C (b::bs) (fun c hc => (hn c hc).1)).const_mul (F b)) hz.1,
      cauchy_const_mul,ih hnbs]
    change 0+F b*C.integral (fun s => inverseProduct (b::bs) s*(s-z)⁻¹)=0
    rw [inverseProduct_cauchy_inside C (b::bs) (by simp) hn hz]
    simp

theorem principalPart_cauchy_outside (C : Contour) (nodes : List ℂ)
    (hn : ∀ b∈nodes,b∈C.inside) (F : ℂ → ℂ) {z : ℂ} (hz : z∈C.outside) :
    cauchy C (principalPart nodes F) z=-principalPart nodes F z := by
  induction nodes generalizing F with
  | nil => simp [cauchy,principalPart,C.integral_zero]
  | cons b bs ih =>
    have hnbs : ∀ c∈bs,c∈C.inside := fun c hc => hn c (List.mem_cons_of_mem _ hc)
    change cauchy C (fun s => principalPart bs (dslope F b) s+F b*inverseProduct (b::bs) s) z=
      -(principalPart bs (dslope F b) z+F b*inverseProduct (b::bs) z)
    rw [cauchy_add C _ _ (principalPart_continuousOn C bs (dslope F b) (fun c hc => (hnbs c hc).1))
      ((inverseProduct_continuousOn C (b::bs) (fun c hc => (hn c hc).1)).const_mul (F b)) hz.1,
      cauchy_const_mul,ih hnbs]
    change -principalPart bs (dslope F b) z+F b*C.integral (fun s => inverseProduct (b::bs) s*(s-z)⁻¹)=_
    rw [inverseProduct_cauchy_outside C (b::bs) hn hz]
    simp only [List.cons_ne_nil,ite_false]
    ring

end InhomogeneousModels.BlockToeplitzRHP
