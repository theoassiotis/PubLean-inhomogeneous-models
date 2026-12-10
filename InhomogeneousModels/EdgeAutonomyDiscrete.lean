module

public import InhomogeneousModels.EdgeAutonomyDiscreteSlots

/-! Literal boundary transition factors and arbitrary-start one-step autonomy. -/
@[expose] public section
open Set
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels

inductive EdgeSide where
  | right
  | left
  deriving DecidableEq

def EdgeSide.index (side : EdgeSide) (n : ℕ) : Fin (n+1) :=
  match side with | .right => Fin.last n | .left => 0

/-- The left case uses increasing row order; reversal is applied only when
returning to the source's leftEdge coordinates. -/
def rawBoundary (side : EdgeSide) {N : ℕ} (x : RawArray N) (n : Fin N) : ℕ :=
  x n (side.index n.val)

@[simp] theorem rawBoundary_prefix (side : EdgeSide) {N : ℕ} (x : RawArray (N+1)) :
    rawBoundary side (rawArrayPrefix x) = fun n : Fin N => rawBoundary side x n.castSucc := rfl

theorem rawBoundary_snoc (side : EdgeSide) {N : ℕ} (lower : RawArray N)
    (z : Fin (N+1) → ℕ) :
    rawBoundary side (rawArraySnoc lower z) = Fin.snoc (rawBoundary side lower) (z (side.index N)) := by
  funext n
  refine Fin.lastCases ?_ (fun j => ?_) n
  · simp [rawBoundary]
  · simp [rawBoundary]

/-- The neighbouring boundary entry just below the new last row. -/
def boundaryPrevious {N : ℕ} (x : Fin N → ℕ) : Option ℕ :=
  if h : 0 < N then some (x ⟨N-1,by omega⟩) else none

/-- One endpoint atom: right pushing uses the updated lower endpoint;
left Bernoulli blocking uses the updated endpoint, geometric the old one. -/
def boundaryAtom (a : Rates) (step : DiscreteStep) (side : EdgeSide) {N : ℕ}
    (old : Fin (N+1) → ℕ) (lower : Fin N → ℕ) (v : ℕ) : ℝ :=
  let own := old (Fin.last N)
  let oldBelow := if h : 0 < N then some (old ⟨N-1,by omega⟩) else none
  let newBelow := boundaryPrevious lower
  match side,step with
  | .right,.bernoulli α => bernoulliClippedMass a α own (newBelow.elim 0 (fun z => z+1)) none v
  | .right,.geometric β => geometricClippedMass a β (max own (newBelow.elim 0 (fun z => z+1))) none v
  | .left,.bernoulli α => bernoulliClippedMass a α own 0 newBelow v
  | .left,.geometric β => geometricClippedMass a β own oldBelow v

/-- The actual independent row factor has exactly this boundary atom. -/
theorem rowAtom_boundary (a : Rates) (step : DiscreteStep) (side : EdgeSide) {N : ℕ}
    (old : RawArray (N+1)) (lower : RawArray N) (v : ℕ) :
    step.rowAtom a old lower (side.index N) v =
      boundaryAtom a step side (rawBoundary side old) (rawBoundary side lower) v := by
  cases N <;> cases side <;> cases step <;>
    simp [DiscreteStep.rowAtom,EdgeSide.index,boundaryAtom,boundaryPrevious,
      rawBoundary,lowerRight,lowerLeftFloor,rawArraySnoc,Fin.snoc]
  all_goals rfl

/-- The sequential boundary transition, without determinant formulas. -/
def boundaryTransition (a : Rates) (step : DiscreteStep) (side : EdgeSide) :
    (N : ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ
  | 0,_,_ => 1
  | N+1,old,next =>
    boundaryTransition a step side N (fun i => old i.castSucc) (fun i => next i.castSucc) *
      boundaryAtom a step side old (fun i => next i.castSucc) (next (Fin.last N))

private theorem rawBoundary_snoc_eq_iff (side : EdgeSide) {N : ℕ}
    (lower : RawArray N) (z : Fin (N+1) → ℕ) (next : Fin (N+1) → ℕ) :
    rawBoundary side (rawArraySnoc lower z) = next ↔
      rawBoundary side lower = (fun i : Fin N => next i.castSucc) ∧
        z (side.index N) = next (Fin.last N) := by
  rw [rawBoundary_snoc]
  constructor
  · intro h
    refine ⟨funext (fun i => ?_),?_⟩
    · simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc
    · simpa only [Fin.snoc_last] using congrFun h (Fin.last N)
  · rintro ⟨hl,ht⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using ht
    · simpa only [Fin.snoc_castSucc] using congrFun hl j

private theorem boundary_fibre_summable (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (side : EdgeSide) {N : ℕ}
    (old : Array N) (next : Fin N → ℕ) :
    Summable (fun z : RawArray N =>
      if rawBoundary side z = next then step.rawArrayMass a old.val z else 0) := by
  apply Summable.of_nonneg_of_le _ _ (step.rawArrayMass_hasSum a hstep old).summable
  · intro z; split_ifs
    · exact step.rawArrayMass_nonneg a hstep _ _
    · exact le_rfl
  · intro z; split_ifs
    · exact le_rfl
    · exact step.rawArrayMass_nonneg a hstep _ _

/-- Exact boundary law of the actual raw-array transition. The sequential
endpoint factors retain the literal old/new clipping conventions. -/
theorem rawArrayMass_boundary_hasSum (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (side : EdgeSide) {N : ℕ}
    (old : Array N) (next : Fin N → ℕ) :
    HasSum (fun z : RawArray N =>
      if rawBoundary side z = next then step.rawArrayMass a old.val z else 0)
      (boundaryTransition a step side N (rawBoundary side old.val) next) := by
  induction N with
  | zero =>
    have he (z : RawArray 0) : rawBoundary side z = next := Subsingleton.elim _ _
    simpa only [he,ite_true,boundaryTransition] using step.rawArrayMass_hasSum a hstep old
  | succ N ih =>
    let nextLower : Fin N → ℕ := fun i => next i.castSucc
    let lastAtom := boundaryAtom a step side (rawBoundary side old.val) nextLower (next (Fin.last N))
    let f : RawArray (N+1) → ℝ := fun z =>
      if rawBoundary side z = next then step.rawArrayMass a old.val z else 0
    have hf : Summable f := boundary_fibre_summable a step hstep side old next
    have hp : Summable (fun p : RawArray N × (Fin (N+1) → ℕ) =>
        f ((rawArraySplit N).symm p)) := hf.comp_injective (rawArraySplit N).symm.injective
    have hinner (lower : RawArray N) :
        (∑' z : Fin (N+1) → ℕ, f (rawArraySnoc lower z)) =
          (if rawBoundary side lower = nextLower then
            step.rawArrayMass a (arrayPrefix old).val lower else 0) * lastAtom := by
      by_cases hl : rawBoundary side lower = nextLower
      · have hs := (step.rowFactor_coordinate_hasSum a hstep old.val lower (side.index N)
          (next (Fin.last N))).mul_left (step.rawArrayMass a (arrayPrefix old).val lower)
        have he : step.rowAtom a old.val lower (side.index N) (next (Fin.last N)) = lastAtom := by
          rw [rowAtom_boundary,hl]
        rw [he] at hs
        rw [ite_eq_left hl]
        calc
          _ = ∑' z : Fin (N+1) → ℕ,
              step.rawArrayMass a (arrayPrefix old).val lower *
                (if z (side.index N) = next (Fin.last N) then step.rowFactor a old.val lower z else 0) := by
            apply tsum_congr
            intro z
            simp only [f,rawBoundary_snoc_eq_iff,hl,nextLower,step.rawArrayMass_snoc]
            by_cases hz : z (side.index N) = next (Fin.last N) <;> simp [hz,arrayPrefix]
          _ = _ := hs.tsum_eq
      · have hz (z : Fin (N+1) → ℕ) : rawBoundary side (rawArraySnoc lower z) ≠ next := by
          intro h
          exact hl ((rawBoundary_snoc_eq_iff side lower z next).mp h).1
        simp only [f,hz,ite_false,tsum_zero,zero_mul,ite_eq_right hl]
    apply hf.hasSum_iff.mpr
    change (∑' z, f z) = _
    rw [← (rawArraySplit N).symm.tsum_eq, hp.tsum_prod]
    change (∑' lower : RawArray N, ∑' z : Fin (N+1) → ℕ, f (rawArraySnoc lower z)) = _
    simp_rw [hinner]
    rw [tsum_mul_right,(ih (arrayPrefix old) nextLower).tsum_eq]
    rfl

/-- Restriction to the legal invariant support gives the same boundary law
for the actual arrayMass, not for an auxiliary killed or conditioned law. -/
theorem arrayMass_boundary_hasSum (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (side : EdgeSide) {N : ℕ}
    (old : Array N) (next : Fin N → ℕ) :
    HasSum (fun z : Array N =>
      if rawBoundary side z.val = next then step.arrayMass a old z else 0)
      (boundaryTransition a step side N (rawBoundary side old.val) next) := by
  let f : RawArray N → ℝ := fun z =>
    if rawBoundary side z = next then step.rawArrayMass a old.val z else 0
  have hs : Function.support f ⊆ {z | Legal z} := by
    intro z hz
    have hm : step.rawArrayMass a old.val z ≠ 0 := by
      intro hm
      exact hz (by simp [f,hm])
    cases step with
    | bernoulli α => exact (bernoulliArrayRawMass_support a α old z hm).1
    | geometric β => exact (geometricArrayRawMass_support a β old z hm).1
  have h := (hasSum_subtype_iff_of_support_subset hs).2
    (rawArrayMass_boundary_hasSum a step hstep side old next)
  exact h.congr_fun (fun z => by cases step <;> rfl)

end InhomogeneousModels
