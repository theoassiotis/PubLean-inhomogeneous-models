module

public import InhomogeneousModels.AztecParticleMarkCovers

/-! Causal independence of the next shuffle-stage marks from the actual
cover already built from all preceding stages. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry AztecParticle

abbrev StageField := (k : ℕ) → Square (k+1) → PairDirection
abbrev PastStageField (k : ℕ) := (j : Set.Iio k) → Square (j.val+1) → PairDirection

def coversFromStages (field : StageField) : CoverTrajectory
  | 0 => canonicalCover 0
  | k+1 => realizeShuffle (coversFromStages field k) (field k)

@[fun_prop] theorem measurable_coversFromStages (k : ℕ) :
    Measurable (fun field : StageField => coversFromStages field k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_of_countable (fun p : DimerCover k ×
      (Square (k+1) → PairDirection) => realizeShuffle p.1 p.2)).comp
      (ih.prodMk (measurable_pi_apply k))

theorem coversFromStages_congr_before (k : ℕ) (v w : StageField)
    (h : ∀ j, j<k → v j = w j) : coversFromStages v k = coversFromStages w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change realizeShuffle (coversFromStages v k) (v k) = realizeShuffle (coversFromStages w k) (w k)
    rw [ih (fun j hj => h j (by omega)),h k (by omega)]

def extendPast (k : ℕ) (past : PastStageField k) : StageField :=
  fun j => if hj : j<k then past ⟨j,hj⟩ else fun _ => .northSouth

@[fun_prop] theorem measurable_extendPast (k : ℕ) : Measurable (extendPast k) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j<k
  · simpa only [extendPast,hj,↓reduceDIte] using
      (measurable_pi_apply (⟨j,hj⟩ : Set.Iio k))
  · simp only [extendPast,hj,↓reduceDIte]
    exact measurable_const

def coverFromPast (k : ℕ) (past : PastStageField k) : DimerCover k :=
  coversFromStages (extendPast k past) k

@[fun_prop] theorem measurable_coverFromPast (k : ℕ) : Measurable (coverFromPast k) :=
  (measurable_coversFromStages k).comp (measurable_extendPast k)

theorem coversFromStages_eq_marked (ω : MarkField) (k : ℕ) :
    coversFromStages (fun j => stageMarks ω j) k = markedCovers ω k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [coversFromStages,markedCovers,ih]

theorem markedCovers_eq_coverFromPast (ω : MarkField) (k : ℕ) :
    markedCovers ω k = coverFromPast k (fun j => stageMarks ω j.val) := by
  rw [← coversFromStages_eq_marked]
  apply coversFromStages_congr_before
  intro j hj
  simp only [extendPast,hj,↓reduceDIte]

theorem stageMarks_iIndepFun (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    iIndepFun (fun k (ω : MarkField) => stageMarks ω k) (markFieldLaw a) := by
  letI := markFieldLaw_probability a ha
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => measurable_stageMarks k)).mpr
  simp_rw [stageMarks_law a ha]
  exact allStageMarks_law a ha

/-- The fresh stage is independent of the actual cover, because that cover
is a measurable function of strictly earlier stages. No independence
assumption about a particle/sheared filtration is used. -/
theorem markedCovers_stageMarks_independent (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (k : ℕ) : IndepFun (fun ω => markedCovers ω k) (fun ω => stageMarks ω k) (markFieldLaw a) := by
  have hd : Disjoint (Set.Iio k) ({k} : Set ℕ) := by
    apply Set.disjoint_left.mpr
    intro j hj hjk
    have he : j=k := hjk
    have hj' : j<k := hj
    exact Nat.lt_irrefl k (he ▸ hj')
  have hind := (stageMarks_iIndepFun a ha).indepFun_set (Set.Iio k) {k} hd
    (fun j => measurable_stageMarks j)
  have hh := hind.comp (measurable_coverFromPast k)
    (measurable_pi_apply (⟨k,rfl⟩ : ({k} : Set ℕ)))
  have he : (fun ω : MarkField =>
      coverFromPast k (fun j : Set.Iio k => stageMarks ω j.val)) = fun ω => markedCovers ω k :=
    funext (fun ω => (markedCovers_eq_coverFromPast ω k).symm)
  simpa only [Function.comp_def,he] using hh

end InhomogeneousModels.AztecShuffle
