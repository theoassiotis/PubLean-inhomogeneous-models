module

public import DetStructures.DoobTransform
public import DetStructures.TwoLevel.Dynamics.Completion
public import DetStructures.HarmonicSemigroup
public import DetStructures.TwoLevel.ClockIdentification
public import DetStructures.TwoLevel.LowerMarginal

/-! The literal two-level Doob kernel is a stochastic semigroup. The checked
clock identification supplies nonnegativity and Chapman–Kolmogorov; the
actual lower marginal and chamber harmonicity supply weighted normalization.
The explicit-input adapters are retained as reusable intermediate lemmas. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

/-- A nonnegative two-level kernel with the literal lower marginal inherits
the checked chamber harmonicity. Nonnegativity justifies the full weighted
series before it is regrouped by its lower endpoint. -/
theorem twoKernel_harmonic_of_lower_marginal (E : Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (q : TwoLevel n)
    (hnonneg : ∀ r : TwoLevel n,
      0 ≤ twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r))
    (hmarginal : ∀ v : W n,
      HasSum (fun z : W (n + 1) => if Interlaces v.val z.val then
        twoKernel E n t (lowerRow q) v.val (upperRow q) z.val else 0)
        (karlinMcGregor E n t (lowerRow q) v.val)) :
    HasSum (fun r : TwoLevel n =>
      twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r) *
        h E n (lowerRow r)) (h E n (lowerRow q)) := by
  let F : W n × W (n + 1) → ℝ := fun p => if Interlaces p.1.val p.2.val then
    twoKernel E n t (lowerRow q) p.1.val (upperRow q) p.2.val * h E n p.1.val else 0
  have hFv (v : W n) : HasSum (fun z : W (n + 1) => F (v, z))
      (karlinMcGregor E n t (lowerRow q) v.val * h E n v.val) := by
    convert (hmarginal v).mul_right (h E n v.val) using 1
    funext z
    simp only [F, ite_mul, zero_mul]
  have hFn (p : W n × W (n + 1)) : 0 ≤ F p := by
    by_cases hp : Interlaces p.1.val p.2.val
    · let r : TwoLevel n := ⟨p, hp⟩
      simpa only [F, ite_eq_left hp, lowerRow, upperRow] using
        mul_nonneg (hnonneg r) (h_pos E p.1.val p.1.property).le
    · simp only [F, ite_eq_right hp, le_refl]
  have hk := karlinMcGregor_harmonic E n t ht q.val.1
  have hsprod : Summable F := (summable_prod_of_nonneg hFn).mpr ⟨fun v => (hFv v).summable, by
    convert hk.summable using 1
    funext v
    exact (hFv v).tsum_eq⟩
  have hsumF : HasSum F (h E n (lowerRow q)) := by
    have he : (∑' p, F p) = h E n (lowerRow q) := by
      rw [hsprod.tsum_prod]
      calc
        _ = ∑' v : W n, karlinMcGregor E n t (lowerRow q) v.val * h E n v.val :=
          tsum_congr (fun v => (hFv v).tsum_eq)
        _ = _ := hk.tsum_eq
    exact he ▸ hsprod.hasSum
  have hsupp : Function.support F ⊆ {p | Interlaces p.1.val p.2.val} := by
    intro p hp
    by_contra hn
    change ¬ Interlaces p.1.val p.2.val at hn
    exact hp (by simp [F, hn])
  have hsub : HasSum (fun r : TwoLevel n => F r.val) (h E n (lowerRow q)) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hsumF
  convert! hsub using 1
  funext r
  simp only [F, ite_eq_left r.property, lowerRow, upperRow]

                                                                            
                                                                           
                                                 
theorem doobTwo_stochasticSemigroup_of_clock_identity (E : Environment) (n : ℕ)
    (hidentity : ∀ t, 0 ≤ t → ∀ q r : TwoLevel n,
      twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r) =
        TwoDynamics.kernel E n t q r)
    (hharmonic : ∀ t, 0 ≤ t → ∀ q : TwoLevel n,
      HasSum (fun r : TwoLevel n =>
        twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r) *
          h E n (lowerRow r)) (h E n (lowerRow q))) :
    StochasticSemigroup (doobTwo E n) := by
  let P : ℝ → TwoLevel n → TwoLevel n → ℝ := fun t q r =>
    twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r)
  let H : TwoLevel n → ℝ := fun q => h E n (lowerRow q)
  have hP (t : ℝ) (ht : 0 ≤ t) : P t = TwoDynamics.kernel E n t := by
    funext q r
    exact hidentity t ht q r
  have hp : ∀ q, 0 < H q := fun q => h_pos E (lowerRow q) q.val.1.property
  change StochasticSemigroup (DoobTransform.transform P H)
  apply DoobTransform.stochasticSemigroup P H hp
  · intro t ht q r
    rw [hP t ht]
    exact TwoDynamics.kernel_nonneg E t ht q r
  · intro q r
    rw [hP 0 (le_refl 0)]
    exact TwoDynamics.kernel_zero E n q r
  · intro s t hs ht q r
    rw [hP s hs, hP t ht, hP (s + t) (add_nonneg hs ht)]
    have hCK := TwoDynamics.kernel_semigroup E s t hs ht q r
    exact hCK.2 ▸ hCK.1.hasSum
  · exact hharmonic

/-- The actual two-level block determinant preserves the lower-row harmonic
function. Both its weighted endpoint summability and its sum are proved. -/
theorem twoKernel_harmonic (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (q : TwoLevel n) :
    HasSum (fun r : TwoLevel n =>
      twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r) *
        h E n (lowerRow r)) (h E n (lowerRow q)) := by
  apply twoKernel_harmonic_of_lower_marginal E n t ht q
  · intro r
    rw [TwoDynamics.twoKernel_eq_clockKernel E n t ht q r]
    exact TwoDynamics.kernel_nonneg E t ht q r
  · exact TL.lower_marginal_hasSum E t ht q

/-- Equation (21) defines an actual stochastic semigroup at every level,
including the empty lower row. No source target is assumed. -/
theorem doobTwo_stochasticSemigroup (E : Environment) (n : ℕ) :
    StochasticSemigroup (doobTwo E n) :=
  doobTwo_stochasticSemigroup_of_clock_identity E n
    (TwoDynamics.twoKernel_eq_clockKernel E n) (twoKernel_harmonic E n)

end DetStructures
