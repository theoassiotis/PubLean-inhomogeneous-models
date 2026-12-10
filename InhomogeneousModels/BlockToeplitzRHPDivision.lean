module

public import InhomogeneousModels.BlockToeplitzPolynomialMonomials
public import InhomogeneousModels.MeromorphicContour
public import InhomogeneousModels.ScalarCircle

/-! Constructive finite-pole division for the source Cauchy blocks in §13.2.
Repeated rate nodes are retained; no distinct-rate or Plemelj premise is used. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzRHP

/-- Successively divide the holomorphic numerator by the prescribed nodes,
using the derivative at a repeated node. -/
def quotient : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [],F => F
  | b::bs,F => quotient bs (dslope F b)

/-- The proper rational principal part discarded by finite division. -/
def principalPart : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [],_ => fun _ => 0
  | b::bs,F => fun z => principalPart bs (dslope F b) z+F b*inverseProduct (b::bs) z

theorem division_identity (nodes : List ℂ) (F : ℂ → ℂ) {z : ℂ}
    (hz : ∀ b∈nodes,z≠b) :
    F z*inverseProduct nodes z=quotient nodes F z+principalPart nodes F z := by
  induction nodes generalizing F with
  | nil => simp [quotient,principalPart]
  | cons b bs ih =>
    have hzb := hz b List.mem_cons_self
    have hbs : ∀ c∈bs,z≠c := fun c hc => hz c (List.mem_cons_of_mem _ hc)
    change F z*((z-b)⁻¹*inverseProduct bs z)=quotient bs (dslope F b) z+
      (principalPart bs (dslope F b) z+F b*((z-b)⁻¹*inverseProduct bs z))
    rw [← add_assoc,← ih (dslope F b) hbs,dslope_of_ne F hzb]
    simp only [slope,smul_eq_mul,vsub_eq_sub]
    field_simp
    ring

theorem quotient_differentiableOn {s : Set ℂ} (ho : IsOpen s) (nodes : List ℂ)
    (hn : ∀ b∈nodes,b∈s) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (quotient nodes F) s := by
  induction nodes generalizing F with
  | nil => exact hF
  | cons b bs ih =>
    exact ih (fun c hc => hn c (List.mem_cons_of_mem _ hc))
      ((Complex.differentiableOn_dslope (f := F) (ho.mem_nhds (hn b List.mem_cons_self))).2 hF)

theorem principalPart_continuousOn (C : Contour) (nodes : List ℂ) (F : ℂ → ℂ)
    (hn : ∀ b∈nodes,b∉C.trace) : ContinuousOn (principalPart nodes F) C.trace := by
  induction nodes generalizing F with
  | nil => exact continuousOn_const
  | cons b bs ih =>
    exact (ih (dslope F b) (fun c hc => hn c (List.mem_cons_of_mem _ hc))).add
      ((inverseProduct_continuousOn C (b::bs) hn).const_mul (F b))

theorem inverseProduct_differentiableOn (nodes : List ℂ) {s : Set ℂ}
    (hn : ∀ z∈s,∀ b∈nodes,z≠b) : DifferentiableOn ℂ (inverseProduct nodes) s := by
  induction nodes with
  | nil => exact differentiableOn_const _
  | cons b bs ih =>
    exact (differentiableOn_id.sub_const b).inv (fun z hz => sub_ne_zero.mpr (hn z hz b List.mem_cons_self)) |>.mul
      (ih (fun z hz c hc => hn z hz c (List.mem_cons_of_mem _ hc)))

theorem principalPart_differentiableOn (nodes : List ℂ) (F : ℂ → ℂ) {s : Set ℂ}
    (hn : ∀ z∈s,∀ b∈nodes,z≠b) : DifferentiableOn ℂ (principalPart nodes F) s := by
  induction nodes generalizing F with
  | nil => exact differentiableOn_const _
  | cons b bs ih =>
    exact (ih (dslope F b) (fun z hz c hc => hn z hz c (List.mem_cons_of_mem _ hc))).add
      ((inverseProduct_differentiableOn (b::bs) hn).const_mul (F b))

/-- Rational Cauchy transforms vanish on the inside because all finite poles,
including the evaluation pole, lie inside and the order is at least two. -/
theorem inverseProduct_cauchy_inside (C : Contour) (nodes : List ℂ)
    (hne : nodes≠[]) (hn : ∀ b∈nodes,b∈C.inside) {z : ℂ} (hz : z∈C.inside) :
    C.integral (fun s => inverseProduct nodes s*(s-z)⁻¹)=0 := by
  have he : (fun s => inverseProduct nodes s*(s-z)⁻¹)=inverseProduct (nodes++[z]) := by
    funext s
    simp [inverseProduct_append]
  rw [he,C.integral_inverseProduct (nodes++[z]) (fun b hb => by
    rcases List.mem_append.mp hb with hb|hb
    · exact hn b hb
    · simpa using (List.mem_singleton.mp hb) ▸ hz)]
  simp [hne]

/-- The exact outside transform of a proper rational term, including
repeated poles. The empty-product case is retained explicitly. -/
theorem inverseProduct_cauchy_outside (C : Contour) (nodes : List ℂ)
    (hn : ∀ b∈nodes,b∈C.inside) {z : ℂ} (hz : z∈C.outside) :
    C.integral (fun s => inverseProduct nodes s*(s-z)⁻¹)=
      if nodes=[] then 0 else -inverseProduct nodes z := by
  have hcz : ContinuousOn (fun s : ℂ => (s-z)⁻¹) C.trace :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun s hs => sub_ne_zero.mpr (by intro he; change s=z at he; exact hz.1 (he ▸ hs)))
  induction nodes with
  | nil => simpa using (C.integral_inv_sub (z := z)).trans hz.2
  | cons b bs ih =>
    have hb := hn b List.mem_cons_self
    have hnbs : ∀ c∈bs,c∈C.inside := fun c hc => hn c (List.mem_cons_of_mem _ hc)
    have hbz : b≠z := by
      intro he
      have hw := hb.2
      rw [he,hz.2] at hw
      norm_num at hw
    have hfull := inverseProduct_continuousOn C (b::bs) (fun c hc => (hn c hc).1)
    have hbs := inverseProduct_continuousOn C bs (fun c hc => (hnbs c hc).1)
    have he : EqOn (fun s => inverseProduct (b::bs) s*(s-z)⁻¹)
        (fun s => (b-z)⁻¹*(inverseProduct (b::bs) s-inverseProduct bs s*(s-z)⁻¹)) C.trace := by
      intro s hs
      have hsb : s-b≠0 := sub_ne_zero.mpr (fun he => hb.1 (he ▸ hs))
      have hsz : s-z≠0 := sub_ne_zero.mpr (fun he => hz.1 (he ▸ hs))
      simp only [inverseProduct_cons]
      field_simp [hsb,hsz,sub_ne_zero.mpr hbz]
      ring
    rw [C.integral_congr he,C.integral_const_mul,C.integral_sub (f := inverseProduct (b::bs)) (g := fun s => inverseProduct bs s*(s-z)⁻¹) hfull (hbs.mul hcz),
      C.integral_inverseProduct (b::bs) hn,ih hnbs]
    have hez : (b-z)⁻¹=-(z-b)⁻¹ := by rw [show b-z=-(z-b) by ring,inv_neg]
    cases bs <;> simp [inverseProduct_cons,hez]

end InhomogeneousModels.BlockToeplitzRHP
