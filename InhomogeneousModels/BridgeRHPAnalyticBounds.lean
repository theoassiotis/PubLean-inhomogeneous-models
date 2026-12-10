module

public import InhomogeneousModels.BridgeScalarParametersRates

/-! Proposition13.16 step4: exact rate-product estimates, including the
A_(M+N) conjugation. This branch allows literal c=0 and 0<r<1; no
reciprocal at c is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeRHP
open BridgeScalar

def contraction (c r : ℝ) : ℝ := (c+r)/(1-c)

def rateProduct (a : Rates) (n : ℕ) : ℝ := ∏ k∈Finset.range n, a.atSite k

def shiftedProduct (a : Rates) (S : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ k∈S, (z+(a.atSite k : ℂ)-1)

theorem site_bounds {a : Rates} {c : ℝ} (h : CoreBounds a c) (k : ℕ) :
    1-c ≤ a.atSite k ∧ a.atSite k ≤ 1+c :=
  ⟨h.1.trans (a.lower_le k),(a.le_upper k).trans h.2⟩

theorem radius_bounds {c r : ℝ} (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) :
    0<r ∧ r<1 ∧ 0<1-c ∧ 0<1-c*r ∧ 0<contraction c r ∧ contraction c r<1 := by
  have hp : 0<r := hc.trans_lt hr
  have hrl : r<1 := by linarith
  have hc1 : 0<1-c := by linarith
  have hcr : 0<1-c*r := by nlinarith
  refine ⟨hp,hrl,hc1,hcr,div_pos (by linarith) hc1,?_⟩
  apply (div_lt_one hc1).2
  linarith

theorem inner_conjugated_scale {c r : ℝ} (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) : (1+c)*(c+r) ≤ contraction c r := by
  have hb := radius_bounds hc hc3 hr hrb
  apply (le_div_iff₀ hb.2.2.1).2
  have hpos : 0≤c+r := by linarith [hb.1]
  nlinarith [mul_nonneg (sq_nonneg c) hpos]

theorem outer_scale {c r : ℝ} (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) : (1+c)/(r⁻¹-c) ≤ contraction c r := by
  have hb := radius_bounds hc hc3 hr hrb
  have hden : 0<r⁻¹-c := by
    rw [inv_eq_one_div,sub_pos]
    apply (lt_div_iff₀ hb.1).2
    nlinarith [hb.2.2.2.1]
  apply (div_le_div_iff₀ hden hb.2.2.1).2
  have hinv : r*r⁻¹=1 := mul_inv_cancel₀ hb.1.ne'
  have hh : 0≤c*(1-r*r) := mul_nonneg hc (by nlinarith [hb.1,hb.2.1])
  nlinarith

theorem outer_conjugated_scale {c r : ℝ} (hc : 0≤c) (hc3 : c<1/3) (hr : c<r)
    (hrb : r<1-2*c) :
    r/((1-c)*(1-c*r)) ≤ contraction c r := by
  have hb := radius_bounds hc hc3 hr hrb
  apply (div_le_div_iff₀ (mul_pos hb.2.2.1 hb.2.2.2.1) hb.2.2.1).2
  have hh : 0≤c*(1-c)*(1-r*(c+r)) := by
    apply mul_nonneg (mul_nonneg hc hb.2.2.1.le)
    have hsum : c+r<1 := by linarith
    nlinarith [hb.1,hb.2.1]
  nlinarith

theorem site_deviation_norm {a : Rates} {c : ℝ} (hc : 0≤c) (h : CoreBounds a c)
    (k : ℕ) : ‖(a.atSite k : ℂ)-1‖ ≤ c := by
  have hb := site_bounds h k
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem shifted_norm_le {a : Rates} {c : ℝ} (hc : 0≤c) (h : CoreBounds a c)
    (k : ℕ) (z : ℂ) : ‖z+(a.atSite k : ℂ)-1‖ ≤ ‖z‖+c := by
  have ht := norm_add_le z ((a.atSite k : ℂ)-1)
  rw [← add_sub_assoc] at ht
  exact ht.trans (add_le_add le_rfl (site_deviation_norm hc h k))

theorem shifted_norm_ge {a : Rates} {c : ℝ} (hc : 0≤c) (h : CoreBounds a c)
    (k : ℕ) (z : ℂ) : ‖z‖-c ≤ ‖z+(a.atSite k : ℂ)-1‖ := by
  have ht := norm_sub_le (z+((a.atSite k : ℂ)-1)) ((a.atSite k : ℂ)-1)
  rw [add_sub_cancel_right] at ht
  have hd := site_deviation_norm hc h k
  rw [← add_sub_assoc] at ht
  linarith

theorem rateProduct_pos (a : Rates) (n : ℕ) : 0<rateProduct a n :=
  Finset.prod_pos (fun k _ => a.atSite_pos k)

theorem p_shifted_factor (a : Rates) (k : ℕ) (z : ℂ) :
    1-(1-z)/(a.atSite k : ℂ)=(z+(a.atSite k : ℂ)-1)/(a.atSite k : ℂ) := by
  have hn : (a.atSite k : ℂ)≠0 := by exact_mod_cast (a.atSite_pos k).ne'
  field_simp
  ring

theorem p_shifted_eq (a : Rates) (n : ℕ) (z : ℂ) :
    p a n (1-z)=shiftedProduct a (Finset.range n) z/(rateProduct a n : ℂ) := by
  simp only [p,p_shifted_factor,shiftedProduct,rateProduct,Finset.prod_div_distrib,
    Complex.ofReal_prod]

theorem norm_product_le {ι : Type*} (S : Finset ι) (f : ι→ℂ) (B : ℝ)
    (hB : 0≤B) (hf : ∀ i∈S, ‖f i‖≤B) : ‖∏ i∈S,f i‖ ≤ B^S.card := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _i∈S,B := Finset.prod_le_prod₀ (fun i _ => norm_nonneg (f i)) hf
    _ = _ := by simp

end InhomogeneousModels.BridgeRHP
