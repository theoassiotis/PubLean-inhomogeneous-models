module

public import InhomogeneousModels.ConditionedDiscreteSurvival

/-! Finite Cauchy–Binet for the identical-base killed laws in Section 8.
Coordinate-monotone scalar support makes every convolution finite at fixed
endpoints. No stochasticity, spread, or contour condition enters this algebra. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.ConditionedDiscrete.Determinant

/-- Increasing-path scalar kernels vanish below the spatial diagonal. -/
def UpperTriangular (p : ℕ → ℕ → ℝ) : Prop := ∀ x y, y<x → p x y=0

def minor (p : ℕ → ℕ → ℝ) {n : ℕ} (x y : W n) : ℝ :=
  Matrix.det (fun i j => p (x.val i) (y.val j))

theorem power_upperTriangular (p : ℕ → ℕ → ℝ) (hp : UpperTriangular p) (t : ℕ) :
    UpperTriangular (kernelPower p t) := by
  induction t with
  | zero => intro x y hy; simp [kernelPower,delta,Nat.ne_of_gt hy]
  | succ t ih =>
    intro x y hy
    simp only [kernelPower,compose]
    have he (z : ℕ) : p x z * kernelPower p t z y=0 := by
      by_cases hz : z<x
      · rw [hp x z hz,zero_mul]
      · rw [ih z y (by omega),mul_zero]
    simp only [he,tsum_zero]

theorem minor_zero_of_large (q : ℕ → ℕ → ℝ) (hq : UpperTriangular q)
    {n M : ℕ} (z y : W n) (hy : ∀ j, y.val j<M) (hz : ¬∀ i, z.val i<M) : minor q z y=0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hz
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact hq _ _ ((hy j).trans_le (Nat.le_of_not_gt hi))

/-- Exact finite-window ordered Cauchy–Binet. The window restriction is
proved from the second kernel's coordinate-monotone support. -/
theorem minor_compose_finite (p q : ℕ → ℕ → ℝ) (hq : UpperTriangular q)
    {n M : ℕ} (x y : W n) (hy : ∀ j, y.val j<M) :
    compose (minor p) (minor q) x y=
      Matrix.det (fun i j : Fin n => ∑ k : Fin M, p (x.val i) k.val * q k.val (y.val j)) := by
  have hs : Function.support (fun z : W n => minor p x z * minor q z y) ⊆
      Set.range (@liftFiniteRow n M) := by
    intro z hz
    have hz' : ∀ i, z.val i<M := by
      by_contra hn
      exact hz (by
        change minor p x z * minor q z y=0
        rw [minor_zero_of_large q hq z y hy hn,mul_zero])
    let w : DetStructures.KM.FiniteCauchyBinet.Increasing n M :=
      ⟨fun i => ⟨z.val i,hz' i⟩,fun _ _ hij => z.property hij⟩
    exact ⟨w,Subtype.ext rfl⟩
  rw [compose,← liftFiniteRow_injective.tsum_eq hs,tsum_fintype]
  exact (DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp
    (fun i k => p (x.val i) k.val) (fun k j => q k.val (y.val j))).symm

/-- The full countable convolution is the exact finite Cauchy–Binet sum. -/
theorem minor_compose (p q : ℕ → ℕ → ℝ) (hq : UpperTriangular q)
    {n : ℕ} (x y : W n) : compose (minor p) (minor q) x y=minor (compose p q) x y := by
  let M := (∑ j : Fin n, y.val j)+1
  have hy : ∀ j, y.val j<M := fun j => Nat.lt_succ_of_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [minor_compose_finite p q hq x y hy]
  unfold minor
  congr 1
  funext i j
  unfold compose
  rw [tsum_eq_sum (f := fun k : ℕ => p (x.val i) k * q k (y.val j)) (s := Finset.range M) ?_]
  · exact Fin.sum_univ_eq_sum_range (fun k : ℕ => p (x.val i) k*q k (y.val j)) M
  · intro k hk
    rw [hq k (y.val j) ((hy j).trans_le (Nat.le_of_not_gt (Finset.mem_range.not.mp hk))),mul_zero]

/-- The scalar identity induces exactly the chamber identity, with no
permutation or ordering factor. -/
theorem minor_delta {n : ℕ} (x y : W n) : minor delta x y=(delta x y : ℝ) := by
  unfold minor
  rw [KilledDiscrete.det_eq_prod_of_ordered_support _ (by
    intro i j k l hjl hij hkl
    have heij : x.val i=y.val j := by
      by_contra hn
      exact hij (by simp [delta,hn])
    have hekl : x.val k=y.val l := by
      by_contra hn
      exact hkl (by simp [delta,hn])
    apply x.property.lt_iff_lt.mp
    rw [heij,hekl]
    exact y.property hjl)]
  simp only [delta]
  rw [KilledDiscrete.prod_delta]
  by_cases he : x=y
  · subst y
    simp
  · have hv : x.val≠y.val := fun h => he (Subtype.ext h)
    simp [he,hv]

/-- Determinants commute with all discrete powers of a coordinate-monotone
scalar kernel. This is the source's repeated finite Cauchy–Binet argument. -/
theorem power_minor (p : ℕ → ℕ → ℝ) (hp : UpperTriangular p) (t : ℕ)
    {n : ℕ} (x y : W n) : kernelPower (minor p) t x y=minor (kernelPower p t) x y := by
  induction t generalizing x with
  | zero => exact (minor_delta x y).symm
  | succ t ih =>
    simp only [kernelPower,compose]
    have he : (fun z : W n => minor p x z * kernelPower (minor p) t z y)=
        (fun z => minor p x z * minor (kernelPower p t) z y) := funext (fun z => by rw [ih])
    rw [he]
    exact minor_compose p (kernelPower p t) (power_upperTriangular p hp t) x y

end InhomogeneousModels.ConditionedDiscrete.Determinant
