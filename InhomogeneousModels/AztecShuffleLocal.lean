module

public import InhomogeneousModels.AztecGeometry

/-! The weighted local square move behind Theorem12.5. The old embedded
edge is replaced by its opposite edge; opposite pairs are deleted and
empty cells are independently recreated with the target pair weights. -/
@[expose] public section
noncomputable section
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def opposite : Side → Side
  | .east => .west | .west => .east | .north => .south | .south => .north

@[simp] theorem opposite_opposite (s : Side) : opposite (opposite s) = s := by cases s <;> rfl

inductive PairDirection | westEast | northSouth
  deriving DecidableEq, Repr

instance : Fintype PairDirection := ⟨{.westEast,.northSouth},by intro p; cases p <;> simp⟩

inductive LocalState | empty | single (s : Side) | pair (p : PairDirection)
  deriving DecidableEq, Repr

instance : Fintype LocalState := ⟨{.empty,.single .east,.single .west,
  .single .north,.single .south,.pair .westEast,.pair .northSouth},by
  intro u
  cases u with
  | empty => simp
  | single s => cases s <;> simp
  | pair p => cases p <;> simp⟩

abbrev CellWeight := Side → ℝ

def pairWeight (w : CellWeight) : PairDirection → ℝ
  | .westEast => w .east * w .west
  | .northSouth => w .north * w .south

def cellFactor (w : CellWeight) : ℝ := pairWeight w .westEast + pairWeight w .northSouth

def localWeight (w : CellWeight) : LocalState → ℝ
  | .empty => 1 | .single s => w s | .pair p => pairWeight w p

/-- The old embedded edge has the target opposite-edge weight divided
by its target cell factor. This is the local urban-renewal weight. -/
def renew (w : CellWeight) (s : Side) : ℝ := w (opposite s) / cellFactor w

def localKernel (w : CellWeight) : LocalState → LocalState → ℝ
  | .empty, .pair p => pairWeight w p / cellFactor w
  | .empty, _ => 0
  | .single s, v => if v = .single (opposite s) then 1 else 0
  | .pair _, v => if v = .empty then 1 else 0

theorem pairWeight_pos (w : CellWeight) (hw : ∀ s, 0 < w s) (p : PairDirection) :
    0 < pairWeight w p := by cases p <;> exact mul_pos (hw _) (hw _)

theorem cellFactor_pos (w : CellWeight) (hw : ∀ s, 0 < w s) : 0 < cellFactor w :=
  add_pos (pairWeight_pos w hw _) (pairWeight_pos w hw _)

theorem renew_pos (w : CellWeight) (hw : ∀ s, 0 < w s) (s : Side) : 0 < renew w s :=
  div_pos (hw _) (cellFactor_pos w hw)

theorem localWeight_pos (w : CellWeight) (hw : ∀ s, 0 < w s) (u : LocalState) :
    0 < localWeight w u := by
  cases u with
  | empty => exact zero_lt_one
  | single s => exact hw s
  | pair p => exact pairWeight_pos w hw p

theorem localKernel_nonneg (w : CellWeight) (hw : ∀ s, 0 < w s) (u v : LocalState) :
    0 ≤ localKernel w u v := by
  cases u <;> cases v <;> simp only [localKernel]
  all_goals first
    | exact div_nonneg (pairWeight_pos w hw _).le (cellFactor_pos w hw).le
    | positivity

theorem localKernel_row_sum (w : CellWeight) (hw : ∀ s, 0 < w s) (u : LocalState) :
    (∑ v, localKernel w u v) = 1 := by
  cases u with
  | empty =>
    change (∑ v ∈ ({.empty,.single .east,.single .west,.single .north,.single .south,
      .pair .westEast,.pair .northSouth} : Finset LocalState), localKernel w .empty v) = 1
    simp [localKernel]
    rw [← add_div,← cellFactor,div_self (cellFactor_pos w hw).ne']
  | single s => simp [localKernel]
  | pair p => simp [localKernel]

theorem pairWeight_renew (w : CellWeight) (p : PairDirection) :
    pairWeight (renew w) p = pairWeight w p / cellFactor w ^ 2 := by
  cases p <;> simp only [pairWeight,renew,opposite] <;> ring

theorem cellFactor_renew (w : CellWeight) (hw : ∀ s, 0 < w s) :
    cellFactor (renew w) = (cellFactor w)⁻¹ := by
  rw [cellFactor,pairWeight_renew,pairWeight_renew,← add_div,← cellFactor]
  field_simp [(cellFactor_pos w hw).ne']

theorem renew_involutive (w : CellWeight) (hw : ∀ s, 0 < w s) : renew (renew w) = w := by
  funext s
  rw [renew,cellFactor_renew w hw,renew,opposite_opposite]
  field_simp [(cellFactor_pos w hw).ne']

/-- Reversing the move uses exactly the same two square creation
probabilities, including nonuniform strictly positive weights. -/
theorem localKernel_renew (w : CellWeight) (hw : ∀ s, 0 < w s) :
    localKernel (renew w) = localKernel w := by
  funext u v
  cases u <;> cases v <;> simp only [localKernel]
  rw [pairWeight_renew,cellFactor_renew w hw]
  field_simp [(cellFactor_pos w hw).ne']

/-- Exact unnormalized reversibility. Summing over an erased opposite
pair produces `1 / cellFactor`, rather than silently dropping its weight. -/
theorem local_weight_balance (w : CellWeight) (hw : ∀ s, 0 < w s) (u v : LocalState) :
    localWeight (renew w) u * localKernel w u v =
      (localWeight w v / cellFactor w) * localKernel (renew w) v u := by
  rw [localKernel_renew w hw]
  cases u with
  | empty =>
    cases v <;> simp [localWeight,localKernel]
  | pair p =>
    cases v <;> simp [localWeight,localKernel,pairWeight_renew]
    field_simp [(cellFactor_pos w hw).ne']
  | single s =>
    cases v with
    | empty => simp [localWeight,localKernel]
    | pair p => simp [localWeight,localKernel]
    | single t =>
      by_cases ht : t = opposite s
      · subst t
        simp [localWeight,localKernel,renew]
      · have hs : s ≠ opposite t := by
          intro h
          apply ht
          simpa only [h,opposite_opposite]
        simp [localWeight,localKernel,ht,hs]

/-- The exact one-square weighted transport, before any graph gluing or
partition-function normalization. -/
theorem local_transport (w : CellWeight) (hw : ∀ s, 0 < w s) (v : LocalState) :
    (∑ u, localWeight (renew w) u * localKernel w u v) = localWeight w v / cellFactor w := by
  simp_rw [local_weight_balance w hw]
  rw [← Finset.mul_sum,localKernel_row_sum (renew w) (renew_pos w hw),mul_one]

end InhomogeneousModels.AztecShuffle
