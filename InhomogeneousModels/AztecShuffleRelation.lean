module

public import InhomogeneousModels.AztecShuffleLocal

/-! Weight-independent local support and vertex-complement rule. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

/-- The deterministic deletion/move and the two possible recreations,
without any probabilities or weights. -/
def Related : LocalState → LocalState → Prop
  | .empty, .pair _ => True
  | .single s, .single t => t = opposite s
  | .pair _, .empty => True
  | _, _ => False

theorem related_symm {u v : LocalState} (h : Related u v) : Related v u := by
  cases u <;> cases v <;> simp_all [Related]

theorem localKernel_ne_zero_iff (w : CellWeight) (hw : ∀ s, 0 < w s) (u v : LocalState) :
    localKernel w u v ≠ 0 ↔ Related u v := by
  cases u <;> cases v <;> simp only [localKernel,Related]
  all_goals simp [div_ne_zero (pairWeight_pos w hw _).ne' (cellFactor_pos w hw).ne']

inductive Corner | northEast | southEast | southWest | northWest
  deriving DecidableEq, Repr

def Occupies : LocalState → Corner → Prop
  | .empty, _ => False
  | .pair _, _ => True
  | .single .east, c => c = .northEast ∨ c = .southEast
  | .single .west, c => c = .southWest ∨ c = .northWest
  | .single .north, c => c = .northEast ∨ c = .northWest
  | .single .south, c => c = .southWest ∨ c = .southEast

/-- A legal local shuffle complements the occupied vertices of its cell.
This is the exact unweighted graph-gluing rule used in Propp transport. -/
theorem related_occupies_complement {u v : LocalState} (h : Related u v) (c : Corner) :
    Occupies v c ↔ ¬ Occupies u c := by
  cases u with
  | empty => cases v <;> simp_all [Related,Occupies]
  | pair p => cases v <;> simp_all [Related,Occupies]
  | single s =>
    cases v with
    | empty => exact h.elim
    | pair p => exact h.elim
    | single t =>
      change t = opposite s at h
      subst t
      cases s <;> cases c <;> simp [Occupies,opposite]

def occupiedBit (u : LocalState) (c : Corner) : ℕ := if Occupies u c then 1 else 0

theorem related_occupiedBit_sum {u v : LocalState} (h : Related u v) (c : Corner) :
    occupiedBit u c + occupiedBit v c = 1 := by
  have hc := related_occupies_complement h c
  unfold occupiedBit
  by_cases hu : Occupies u c <;> simp [hu,hc]

/-- Incidence is explicit: each cell contributes at most one corner to a
given graph vertex. Boundary and interior vertex valences need no weights. -/
def incidentDegree {Q V : Type*} [Fintype Q] (inc : Q → V → Option Corner)
    (u : Q → LocalState) (v : V) : ℕ :=
  ∑ q, match inc q v with | none => 0 | some c => occupiedBit (u q) c

def cellValence {Q V : Type*} [Fintype Q] (inc : Q → V → Option Corner) (v : V) : ℕ :=
  ∑ q, match inc q v with | none => 0 | some _ => 1

theorem related_incidentDegree_sum {Q V : Type*} [Fintype Q]
    (inc : Q → V → Option Corner) (u v : Q → LocalState) (h : ∀ q, Related (u q) (v q)) (z : V) :
    incidentDegree inc u z + incidentDegree inc v z = cellValence inc z := by
  rw [incidentDegree,incidentDegree,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  cases hc : inc q z with
  | none => rfl
  | some c => exact related_occupiedBit_sum (h q) c

end InhomogeneousModels.AztecShuffle
