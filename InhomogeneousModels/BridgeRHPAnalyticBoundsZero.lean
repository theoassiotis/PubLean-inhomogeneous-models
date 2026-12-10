module

public import InhomogeneousModels.BridgeRHPAnalyticBoundsEstimates

/-! The c=0 case of Proposition13.16 is literal and nonsingular: a≡1,
A_n=1, p_n(1−z)=z^n, and c_r=r. No endpoint convention for unrelated
parameter reciprocals is involved in these estimates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.BridgeRHP
open BridgeScalar

theorem core_zero_site {a : Rates} (ha : CoreBounds a 0) (k : ℕ) : a.atSite k=1 := by
  have h := site_bounds ha k
  linarith [h.1,h.2]

theorem rateProduct_core_zero {a : Rates} (ha : CoreBounds a 0) (n : ℕ) : rateProduct a n=1 := by
  simp [rateProduct,core_zero_site ha]

theorem p_core_zero {a : Rates} (ha : CoreBounds a 0) (n : ℕ) (z : ℂ) :
    p a n (1-z)=z^n := by
  have he : (1 : ℂ)-(1-z)/1=z := by ring
  simp only [p,core_zero_site ha,Complex.ofReal_one,he,Finset.prod_const,Finset.card_range]

theorem inner_p_bound_zero {a : Rates} (ha : CoreBounds a 0) {r : ℝ}
    (hr : 0<r) (hr1 : r<1) (M N : ℕ) (z : ℂ) (hz : ‖z‖=r) :
    ‖p a (M+N) (1-z)‖=r^M*r^N := by
  rw [p_core_zero ha,norm_pow,hz,pow_add]

theorem outer_p_ratio_bound_zero {a : Rates} (ha : CoreBounds a 0) {r : ℝ}
    (hr : 0<r) (hr1 : r<1) (M N : ℕ) (z : ℂ) (hz : ‖z‖=r⁻¹) :
    ‖p a M (1-z)^2/p a (M+N) (1-z)‖≤(r⁻¹)^M*r^N := by
  simpa only [contraction,zero_add,sub_zero,div_one,add_zero] using
    outer_p_ratio_bound (c := 0) le_rfl (by norm_num) hr (by simpa using hr1) ha M N z hz

end InhomogeneousModels.BridgeRHP
