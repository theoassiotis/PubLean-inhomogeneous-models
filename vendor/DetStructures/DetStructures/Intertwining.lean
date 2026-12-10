module

public import DetStructures.Intertwining.CDF
public import DetStructures.HarmonicSemigroup

/-! Proposition 2.17, equation (18), arXiv:1910.09500v3, and its normalized
Doob-link form. Both countable series are proved summable. The proof uses
finite CDF determinants and the checked one-particle spatial duality. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem link_km_summable (E : Environment) (t : ℝ) {n : ℕ}
    (x : W (n + 1)) (y : W n) :
    Summable (fun w : W n => link E x.val w.val * karlinMcGregor E n t w.val y.val) := by
  apply summable_of_ne_finset_zero (s := (interlacingRows x.val).subtype StrictMono)
  intro w hw
  have hw' : ¬ Interlaces w.val x.val := by
    simpa only [Finset.mem_subtype, mem_interlacingRows] using hw
  simp [link, hw']

/-- Proposition 2.17, with actual summability on both sides of (18). -/
theorem karlinMcGregor_link_intertwining (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : W (n + 1)) (y : W n) :
    Summable (fun z : W (n + 1) => karlinMcGregor E (n + 1) t x.val z.val * link E z.val y.val) ∧
    Summable (fun w : W n => link E x.val w.val * karlinMcGregor E n t w.val y.val) ∧
      (∑' z : W (n + 1), karlinMcGregor E (n + 1) t x.val z.val * link E z.val y.val) =
        ∑' w : W n, link E x.val w.val * karlinMcGregor E n t w.val y.val := by
  have hl := IT.km_link_hasSum_CDF E t ht x y
  exact ⟨hl.summable, link_km_summable E t x y,
    hl.tsum_eq.trans (IT.link_km_eq_CDF E t ht x y).symm⟩

/-- The normalized chamber semigroups intertwine the genuine probability links. -/
theorem chamberKM_link_intertwining (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : W (n + 1)) (y : W n) :
    Summable (fun z : W (n + 1) => chamberKM E (n + 1) t x z * doobLink E z.val y.val) ∧
    Summable (fun w : W n => doobLink E x.val w.val * chamberKM E n t w y) ∧
      (∑' z : W (n + 1), chamberKM E (n + 1) t x z * doobLink E z.val y.val) =
        ∑' w : W n, doobLink E x.val w.val * chamberKM E n t w y := by
  let c := h E n y.val / h E (n + 1) x.val
  have hl : (fun z : W (n + 1) => chamberKM E (n + 1) t x z * doobLink E z.val y.val) =
      (fun z => c * (karlinMcGregor E (n + 1) t x.val z.val * link E z.val y.val)) := by
    funext z
    unfold chamberKM doobKM doobLink
    have hz := (h_pos E z.val z.property).ne'
    have hx := (h_pos E x.val x.property).ne'
    dsimp only [c]
    field_simp
  have hr : (fun w : W n => doobLink E x.val w.val * chamberKM E n t w y) =
      (fun w => c * (link E x.val w.val * karlinMcGregor E n t w.val y.val)) := by
    funext w
    unfold chamberKM doobKM doobLink
    have hw := (h_pos E w.val w.property).ne'
    have hx := (h_pos E x.val x.property).ne'
    dsimp only [c]
    field_simp
  have hi := karlinMcGregor_link_intertwining E n t ht x y
  rw [hl, hr]
  refine ⟨hi.1.mul_left c, hi.2.1.mul_left c, ?_⟩
  rw [tsum_mul_left, tsum_mul_left, hi.2.2]

end DetStructures
