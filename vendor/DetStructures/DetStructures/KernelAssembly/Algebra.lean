module
public import DetStructures.Convolutions

/-! The finite mixed-degree geometric sum in arXiv:1910.09500v3,
Section 3.2. The level difference is an integer, including negative degrees. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace DetStructures.KA

theorem mixed_geometric_sum (a n : ℕ) (w u : ℂ) (hw : w ≠ 0) (hu : u ≠ 0)
    (hwu : w ≠ u) :
    (∑ k ∈ Finset.range n, w ^ ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) / u ^ (n - k)) =
      w ^ ((a : ℤ) - (n : ℤ)) / u ^ n * (w ^ n - u ^ n) / (w - u) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      w ^ ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) / u ^ (n - k) =
        (w ^ ((a : ℤ) - (n : ℤ)) / u ^ n) * (u ^ k * w ^ (n - 1 - k)) := by
    have hkn : k < n := Finset.mem_range.mp hk
    have he : (a : ℤ) - ((k + 1 : ℕ) : ℤ) =
        ((a : ℤ) - (n : ℤ)) + ((n - 1 - k : ℕ) : ℤ) := by omega
    rw [he, zpow_add₀ hw, zpow_natCast]
    have hp : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn.le]
    rw [hp]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hg := (Commute.all u w).geom_sum₂_mul n
  have hgeo : (∑ k ∈ Finset.range n, u ^ k * w ^ (n - 1 - k)) =
      (w ^ n - u ^ n) / (w - u) := by
    apply (eq_div_iff (sub_ne_zero.mpr hwu)).mpr
    have he : w - u = -(u - w) := by ring
    rw [he, mul_neg, hg]
    ring
  rw [hgeo]
  ring

end DetStructures.KA
