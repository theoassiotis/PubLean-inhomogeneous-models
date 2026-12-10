module

public import InhomogeneousModels.DiscreteTwoLevel

/-!
Scalar input to the block determinant proof of Proposition 5.10,
arXiv:2310.18055v2, Section 5.2, equations (70)--(73).
The backward recursions below are written for a general terminal kernel;
iterating them gives the paper's finite Bernoulli schedule. No determinant
identification or two-level intertwining is assumed.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

/-- The cumulative scalar entry used in Definition 5.3. -/
def cumulative (K : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ z ∈ Finset.range (y + 1), K x z

/-- Prepend a single independent Bernoulli update to a terminal scalar kernel. -/
def prepend (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  (1 - α * a.atSite x) * K x y + α * a.atSite x * K (x + 1) y

/-- The C block is the spatial forward difference in Definition 5.3. -/
def cEntry (a : Rates) (K : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  -a.atSite x * (K (x + 1) y - K x y)

/-- The B block, including its fixed row/column-index correction. -/
def bEntry (a : Rates) (K : ℕ → ℕ → ℝ) (x y : ℕ) (θ : ℝ) : ℝ :=
  (a.atSite y)⁻¹ * (cumulative K x y - θ)

/-- The scalar duality (41), in the sign convention used by the B and D blocks. -/
def PrefixDual (a : Rates) (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ x y, a.atSite x * (cumulative K x y - cumulative K (x + 1) y) = a.atSite y * K x y

theorem bernoulliMass_eq_atoms (a : Rates) (α : ℝ) (x y : ℕ) :
    bernoulliMass a α x y =
      (1 - α * a.atSite x) * (delta x y : ℝ) + α * a.atSite x * delta (x + 1) y := by
  by_cases h₁ : y = x + 1
  · subst y; simp [bernoulliMass, delta]
  · by_cases h₀ : y = x
    · subst y; simp [bernoulliMass, delta]
    · simp [bernoulliMass, delta, h₁, h₀, Ne.symm h₀, Ne.symm h₁]

theorem prepend_eq_compose (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) (x y : ℕ) :
    prepend a α K x y = compose (bernoulliMass a α) K x y := by
  have hs (z : ℕ) (b : ℝ) : Summable (fun k => b * delta z k * K k y) := by
    apply (hasSum_single z (fun k hk => ?_)).summable
    simp [delta, Ne.symm hk]
  unfold compose
  simp_rw [bernoulliMass_eq_atoms, add_mul]
  rw [(hs x _).tsum_add (hs (x + 1) _)]
  simp [delta, prepend]

theorem prefix_delta (x y : ℕ) : cumulative (delta : ℕ → ℕ → ℝ) x y = if x ≤ y then 1 else 0 := by
  simp [cumulative, delta]

theorem prefixDual_delta (a : Rates) : PrefixDual a (delta : ℕ → ℕ → ℝ) := by
  intro x y
  rw [prefix_delta, prefix_delta]
  by_cases h : x = y
  · subst y; simp [delta]
  · by_cases hxy : x < y
    · simp [delta, h, hxy.le, Nat.succ_le_of_lt hxy]
    · have hyx : y < x := by omega
      simp [delta, h, not_le.mpr hyx, show ¬ x + 1 ≤ y by omega]

/-- The A/D scalar backward equation in (70). -/
theorem prepend_apply (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) (x y : ℕ) :
    prepend a α K x y = (1 - α * a.atSite x) * K x y +
      α * a.atSite x * K (x + 1) y := rfl

theorem prefix_prepend (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) (x y : ℕ) :
    cumulative (prepend a α K) x y =
      (1 - α * a.atSite x) * cumulative K x y + α * a.atSite x * cumulative K (x + 1) y := by
  simp only [cumulative, prepend, Finset.sum_add_distrib, Finset.mul_sum]

/-- The C block obeys the same Bernoulli backward equation, including the
changed spatial rate at x+1; this is the nontrivial scalar line under (70). -/
theorem cEntry_prepend (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) (x y : ℕ) :
    cEntry a (prepend a α K) x y =
      (1 - α * a.atSite x) * cEntry a K x y +
        α * a.atSite x * cEntry a K (x + 1) y := by
  unfold cEntry prepend
  ring

/-- The index correction in B is preserved because the two Bernoulli weights sum to one. -/
theorem bEntry_prepend (a : Rates) (α : ℝ) (K : ℕ → ℕ → ℝ) (x y : ℕ) (θ : ℝ) :
    bEntry a (prepend a α K) x y θ =
      (1 - α * a.atSite x) * bEntry a K x y θ +
        α * a.atSite x * bEntry a K (x + 1) y θ := by
  unfold bEntry
  rw [prefix_prepend]
  ring

/-- Scalar duality persists under each Bernoulli time step. -/
theorem PrefixDual.prepend {a : Rates} {K : ℕ → ℕ → ℝ} (hK : PrefixDual a K) (α : ℝ) :
    PrefixDual a (prepend a α K) := by
  intro x y
  rw [prefix_prepend, prefix_prepend]
  calc
    _ = (1 - α * a.atSite x) *
        (a.atSite x * (cumulative K x y - cumulative K (x + 1) y)) +
      α * a.atSite x * (a.atSite (x + 1) *
        (cumulative K (x + 1) y - cumulative K (x + 1 + 1) y)) := by ring
    _ = _ := by rw [hK x y, hK (x + 1) y]; unfold BernoulliCoupling.prepend; ring

/-- A finite schedule in backward order, as in the induction from T to t in Proposition 5.10. -/
def scalarKernel (a : Rates) : List ℝ → ℕ → ℕ → ℝ
  | [] => delta
  | α :: rest => prepend a α (scalarKernel a rest)

theorem scalarKernel_prefixDual (a : Rates) (steps : List ℝ) : PrefixDual a (scalarKernel a steps) := by
  induction steps with
  | nil => exact prefixDual_delta a
  | cons α rest ih => exact ih.prepend α

theorem scalarKernel_singleton (a : Rates) (α : ℝ) : scalarKernel a [α] = bernoulliMass a α := by
  funext x y
  simp only [scalarKernel, prepend]
  exact (bernoulliMass_eq_atoms a α x y).symm

/-- The B boundary row difference is exactly minus the D row divided by a_x.
It is the scalar identity used for both the block and push boundaries (71),(72). -/
theorem bEntry_difference {a : Rates} {K : ℕ → ℕ → ℝ} (hK : PrefixDual a K)
    (x y : ℕ) (θ : ℝ) :
    bEntry a K (x + 1) y θ - bEntry a K x y θ = -(a.atSite x)⁻¹ * K x y := by
  have hx : a.atSite x ≠ 0 := (a.atSite_pos x).ne'
  have hy : a.atSite y ≠ 0 := (a.atSite_pos y).ne'
  have h := hK x y
  unfold bEntry
  field_simp
  linear_combination -h

end BernoulliCoupling
end InhomogeneousModels
