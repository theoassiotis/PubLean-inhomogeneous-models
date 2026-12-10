module

public import InhomogeneousModels.BridgeRHPAnalyticBoundsProducts

/-! Explicit uniform-on-circle exponential bounds. Constants may depend
on the fixed M,c,r but NEVER on N or the point of the circle. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeRHP
open BridgeScalar

variable {a : Rates} {c r : ℝ}

theorem norm_site (a : Rates) (k : ℕ) : ‖(a.atSite k : ℂ)‖=a.atSite k := by
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a.atSite_pos k)]

theorem outer_radius_pos (hc : 0≤c) (hc3 : c<1/3) (hr : c<r) (hrb : r<1-2*c) :
    0<r⁻¹-c := by
  have hb := radius_bounds hc hc3 hr hrb
  rw [sub_pos,inv_eq_one_div]
  apply (lt_div_iff₀ hb.1).2
  nlinarith [hb.2.2.2.1]

theorem inner_factor_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) (ha : CoreBounds a c) (k : ℕ) (z : ℂ) (hz : ‖z‖=r) :
    ‖(z+(a.atSite k : ℂ)-1)/(a.atSite k : ℂ)‖≤contraction c r := by
  have hb := radius_bounds hc hc3 hr hrb
  rw [norm_div,norm_site]
  apply div_le_div₀ (by linarith [hb.1]) _ hb.2.2.1 (site_bounds ha k).1
  simpa only [hz,add_comm r c] using shifted_norm_le hc ha k z

theorem inner_conjugated_factor_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) (ha : CoreBounds a c) (k : ℕ) (z : ℂ) (hz : ‖z‖=r) :
    ‖(a.atSite k : ℂ)*(z+(a.atSite k : ℂ)-1)‖≤contraction c r := by
  rw [norm_mul,norm_site]
  have hs : ‖z+(a.atSite k : ℂ)-1‖≤c+r := by
    simpa only [hz,add_comm r c] using shifted_norm_le hc ha k z
  exact (mul_le_mul (site_bounds ha k).2 hs (norm_nonneg _) (by linarith)).trans
    (inner_conjugated_scale hc hc3 hr hrb)

theorem outer_prefix_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) (ha : CoreBounds a c) (k : ℕ) (z : ℂ) (hz : ‖z‖=r⁻¹) :
    ‖(z+(a.atSite k : ℂ)-1)/(a.atSite k : ℂ)‖≤(r⁻¹+c)/(1-c) := by
  have hb := radius_bounds hc hc3 hr hrb
  rw [norm_div,norm_site]
  apply div_le_div₀ (add_nonneg (inv_nonneg.mpr hb.1.le) hc) _ hb.2.2.1 (site_bounds ha k).1
  simpa only [hz] using shifted_norm_le hc ha k z

theorem outer_factor_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) (ha : CoreBounds a c) (k : ℕ) (z : ℂ) (hz : ‖z‖=r⁻¹) :
    ‖(a.atSite k : ℂ)/(z+(a.atSite k : ℂ)-1)‖≤contraction c r := by
  have hb := radius_bounds hc hc3 hr hrb
  rw [norm_div,norm_site]
  have hs : r⁻¹-c≤‖z+(a.atSite k : ℂ)-1‖ := by
    simpa only [hz] using shifted_norm_ge hc ha k z
  exact (div_le_div₀ (by linarith) (site_bounds ha k).2
    (outer_radius_pos hc hc3 hr hrb) hs).trans (outer_scale hc hc3 hr hrb)

theorem outer_conjugated_prefix_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) (ha : CoreBounds a c) (k : ℕ) (z : ℂ) (hz : ‖z‖=r⁻¹) :
    ‖(z+(a.atSite k : ℂ)-1)/(a.atSite k : ℂ)^3‖≤(r⁻¹+c)/(1-c)^3 := by
  have hb := radius_bounds hc hc3 hr hrb
  rw [norm_div,norm_pow,norm_site]
  apply div_le_div₀ (add_nonneg (inv_nonneg.mpr hb.1.le) hc) _ (pow_pos hb.2.2.1 3) _
  · simpa only [hz] using shifted_norm_le hc ha k z
  · exact pow_le_pow_left₀ hb.2.2.1.le (site_bounds ha k).1 3

theorem outer_conjugated_factor_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) (ha : CoreBounds a c) (k : ℕ) (z : ℂ) (hz : ‖z‖=r⁻¹) :
    ‖((a.atSite k : ℂ)*(z+(a.atSite k : ℂ)-1))⁻¹‖≤contraction c r := by
  have hb := radius_bounds hc hc3 hr hrb
  have hd := outer_radius_pos hc hc3 hr hrb
  have hs : r⁻¹-c≤‖z+(a.atSite k : ℂ)-1‖ := by
    simpa only [hz] using shifted_norm_ge hc ha k z
  rw [norm_inv,norm_mul,norm_site,inv_eq_one_div]
  have hm := mul_le_mul (site_bounds ha k).1 hs hd.le (a.atSite_pos k).le
  have hl := one_div_le_one_div_of_le (mul_pos hb.2.2.1 hd) hm
  have he : 1/((1-c)*(r⁻¹-c))=r/((1-c)*(1-c*r)) := by
    field_simp [hb.1.ne',hb.2.2.1.ne',hb.2.2.2.1.ne',hd.ne']
    <;> ring
  exact (hl.trans_eq he).trans (outer_conjugated_scale hc hc3 hr hrb)

theorem inner_p_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r) (hrb : r<1-2*c)
    (ha : CoreBounds a c) (M N : ℕ) (z : ℂ) (hz : ‖z‖=r) :
    ‖p a (M+N) (1-z)‖ ≤ contraction c r^M * contraction c r^N := by
  rw [p]
  simp_rw [p_shifted_factor]
  have h := norm_product_le (Finset.range (M+N)) _
    (contraction c r) (radius_bounds hc hc3 hr hrb).2.2.2.2.1.le
    (fun k _ => inner_factor_bound hc hc3 hr hrb ha k z hz)
  simpa only [Finset.card_range,pow_add] using h

theorem inner_conjugated_p_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r) (hrb : r<1-2*c)
    (ha : CoreBounds a c) (M N : ℕ) (z : ℂ) (hz : ‖z‖=r) :
    ‖(rateProduct a (M+N) : ℂ)^2*p a (M+N) (1-z)‖ ≤
      contraction c r^M * contraction c r^N := by
  rw [inner_conjugated_factorization]
  have h := norm_product_le (Finset.range (M+N)) _
    (contraction c r) (radius_bounds hc hc3 hr hrb).2.2.2.2.1.le
    (fun k _ => inner_conjugated_factor_bound hc hc3 hr hrb ha k z hz)
  simpa only [Finset.card_range,pow_add] using h

theorem outer_p_ratio_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r) (hrb : r<1-2*c)
    (ha : CoreBounds a c) (M N : ℕ) (z : ℂ) (hz : ‖z‖=r⁻¹) :
    ‖p a M (1-z)^2/p a (M+N) (1-z)‖ ≤
      ((r⁻¹+c)/(1-c))^M * contraction c r^N := by
  have hz' : c<‖z‖ := by rw [hz]; linarith [outer_radius_pos hc hc3 hr hrb]
  rw [outer_factorization hc ha M N z hz',norm_mul]
  have hb := radius_bounds hc hc3 hr hrb
  have hB : 0≤(r⁻¹+c)/(1-c) := div_nonneg (add_nonneg (inv_nonneg.mpr hb.1.le) hc) hb.2.2.1.le
  have hp := norm_product_le (Finset.range M) _ ((r⁻¹+c)/(1-c)) hB
    (fun k _ => outer_prefix_bound hc hc3 hr hrb ha k z hz)
  have ht := norm_product_le (Finset.Ico M (M+N)) _ (contraction c r)
    (radius_bounds hc hc3 hr hrb).2.2.2.2.1.le
    (fun k _ => outer_factor_bound hc hc3 hr hrb ha k z hz)
  simpa only [Finset.card_range,Nat.card_Ico,Nat.add_sub_cancel_left] using
    mul_le_mul hp ht (norm_nonneg _) (pow_nonneg hB _)

theorem outer_conjugated_p_ratio_bound (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) (ha : CoreBounds a c) (M N : ℕ) (z : ℂ) (hz : ‖z‖=r⁻¹) :
    ‖((rateProduct a (M+N) : ℂ)⁻¹)^2 * (p a M (1-z)^2/p a (M+N) (1-z))‖ ≤
      ((r⁻¹+c)/(1-c)^3)^M * contraction c r^N := by
  have hz' : c<‖z‖ := by rw [hz]; linarith [outer_radius_pos hc hc3 hr hrb]
  rw [outer_conjugated_factorization hc ha M N z hz',norm_mul]
  have hb := radius_bounds hc hc3 hr hrb
  have hB : 0≤(r⁻¹+c)/(1-c)^3 := div_nonneg (add_nonneg (inv_nonneg.mpr hb.1.le) hc) (pow_nonneg hb.2.2.1.le _)
  have hp := norm_product_le (Finset.range M) _ ((r⁻¹+c)/(1-c)^3) hB
    (fun k _ => outer_conjugated_prefix_bound hc hc3 hr hrb ha k z hz)
  have ht := norm_product_le (Finset.Ico M (M+N)) _ (contraction c r)
    (radius_bounds hc hc3 hr hrb).2.2.2.2.1.le
    (fun k _ => outer_conjugated_factor_bound hc hc3 hr hrb ha k z hz)
  simpa only [Finset.card_range,Nat.card_Ico,Nat.add_sub_cancel_left] using
    mul_le_mul hp ht (norm_nonneg _) (pow_nonneg hB _)

end InhomogeneousModels.BridgeRHP
