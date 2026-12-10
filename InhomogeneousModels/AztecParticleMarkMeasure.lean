module

public import InhomogeneousModels.AztecParticleMarked
public import InhomogeneousModels.AztecShuffleMarks
public import InhomogeneousModels.AztecGeometryNormalized
public import Mathlib.Probability.Independence.InfinitePi

                                                                       
                                                                     
                                    
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

instance : MeasurableSpace AztecShuffle.PairDirection := ⊤
instance : MeasurableSingletonClass AztecShuffle.PairDirection := ⟨fun _ => trivial⟩

def siteMarkLaw (a : ℕ → ℝ) (x : ℕ) : Measure AztecShuffle.PairDirection :=
  ENNReal.ofReal (a x) • Measure.dirac .westEast +
    ENNReal.ofReal (1-a x) • Measure.dirac .northSouth

theorem siteMarkLaw_probability (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) (x : ℕ) :
    IsProbabilityMeasure (siteMarkLaw a x) := by
  constructor
  simp only [siteMarkLaw,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
    (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (ha x).1.le (sub_nonneg.mpr (ha x).2.le)]
  simp

@[simp] theorem siteMarkLaw_westEast (a : ℕ → ℝ) (x : ℕ) :
    siteMarkLaw a x {.westEast} = ENNReal.ofReal (a x) := by
  simp [siteMarkLaw]

@[simp] theorem siteMarkLaw_northSouth (a : ℕ → ℝ) (x : ℕ) :
    siteMarkLaw a x {.northSouth} = ENNReal.ofReal (1-a x) := by
  simp [siteMarkLaw]

abbrev MarkField := (ℕ × ℕ) → ℕ → AztecShuffle.PairDirection

def spatialMarkLaw (a : ℕ → ℝ) : Measure (ℕ → AztecShuffle.PairDirection) :=
  Measure.infinitePi (siteMarkLaw a)

def markFieldLaw (a : ℕ → ℝ) : Measure MarkField :=
  Measure.infinitePi (fun _ : ℕ × ℕ => spatialMarkLaw a)

theorem spatialMarkLaw_probability (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    IsProbabilityMeasure (spatialMarkLaw a) := by
  let := siteMarkLaw_probability a ha
  unfold spatialMarkLaw
  infer_instance

theorem markFieldLaw_probability (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    IsProbabilityMeasure (markFieldLaw a) := by
  let := spatialMarkLaw_probability a ha
  unfold markFieldLaw
  infer_instance

theorem markField_cells_independent (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    iIndepFun (fun (p : (ℕ × ℕ) × ℕ) (ω : MarkField) => ω p.1 p.2) (markFieldLaw a) := by
  let := siteMarkLaw_probability a ha
  exact iIndepFun_uncurry_infinitePi' (fun (_ : ℕ × ℕ) x => siteMarkLaw a x)
    (X := fun _ _ p => p) (by fun_prop)

theorem markField_cell_law (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (p : (ℕ × ℕ) × ℕ) :
    (markFieldLaw a).map (fun ω => ω p.1 p.2) = siteMarkLaw a p.2 := by
  let := siteMarkLaw_probability a ha
  let := spatialMarkLaw_probability a ha
  change (Measure.infinitePi (fun _ : ℕ × ℕ => spatialMarkLaw a)).map
    ((fun f => f p.2) ∘ (fun ω => ω p.1)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),Measure.infinitePi_map_eval]
  exact Measure.infinitePi_map_eval _ _

                                                                
                                                                          
theorem markField_time_blocks (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    (markFieldLaw a).map (fun ω t n x => ω (t,n) x) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => spatialMarkLaw a)) := by
  let := spatialMarkLaw_probability a ha
  exact Measure.infinitePi_map_curry (fun (_ _ : ℕ) => spatialMarkLaw a)

def stageMarks (ω : MarkField) (k : ℕ) (q : Square (k+1)) : AztecShuffle.PairDirection :=
  ω (k-q.2.val,q.2.val) q.1.val

theorem stageIndex_injective : Function.Injective
    (fun p : Σ k : ℕ, Square (k+1) => ((p.1-p.2.2.val,p.2.2.val),p.2.1.val)) := by
  rintro ⟨k,x,n⟩ ⟨l,y,m⟩ h
  have ht := congrArg (fun p : (ℕ × ℕ) × ℕ => p.1.1) h
  have hn := congrArg (fun p : (ℕ × ℕ) × ℕ => p.1.2) h
  have hx := congrArg (fun p : (ℕ × ℕ) × ℕ => p.2) h
  dsimp only at ht hn hx
  have hk : k=l := by have := n.isLt; have := m.isLt; omega
  subst l
  have he : (x,n) = (y,m) := Prod.ext (Fin.ext hx) (Fin.ext hn)
  exact congrArg (Sigma.mk k) he

                                                                     
                                        
theorem stageMarks_independent (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    iIndepFun (fun (p : Σ k : ℕ, Square (k+1)) (ω : MarkField) => stageMarks ω p.1 p.2)
      (markFieldLaw a) :=
  (markField_cells_independent a ha).precomp stageIndex_injective

@[fun_prop] theorem measurable_stageMarks (k : ℕ) :
    Measurable (fun ω : MarkField => stageMarks ω k) := by
  unfold stageMarks
  fun_prop

/-- The complete shuffle-stage mark field has the product law of the
independent target-square Bernoulli marks, simultaneously at all sizes. -/
theorem allStageMarks_law (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    (markFieldLaw a).map (fun ω k q => stageMarks ω k q) =
      Measure.infinitePi (fun k : ℕ => Measure.pi
        (fun q : Square (k+1) => siteMarkLaw a q.1.val)) := by
  let := markFieldLaw_probability a ha
  let := siteMarkLaw_probability a ha
  have h := (stageMarks_independent a ha).map_fun_eq_infinitePi_map
    (fun p => by fun_prop)
  have he (p : Σ k : ℕ, Square (k+1)) :
      (markFieldLaw a).map (fun ω => stageMarks ω p.1 p.2) = siteMarkLaw a p.2.1.val :=
    by simpa only [stageMarks] using
      (markField_cell_law a ha ((p.1-p.2.2.val,p.2.2.val),p.2.1.val))
  simp_rw [he] at h
  have hh := congrArg (fun ν : Measure ((p : Σ k : ℕ, Square (k+1)) → AztecShuffle.PairDirection) =>
    ν.map (MeasurableEquiv.piCurry (fun (k : ℕ) (_ : Square (k+1)) => AztecShuffle.PairDirection))) h
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hh
  have hr := Measure.infinitePi_map_piCurry
    (fun (k : ℕ) (q : Square (k+1)) => siteMarkLaw a q.1.val)
  have hh' := hh.trans hr
  have hc : (MeasurableEquiv.piCurry (fun (k : ℕ) (_ : Square (k+1)) => AztecShuffle.PairDirection) ∘
      (fun ω : MarkField => fun p : Σ k : ℕ, Square (k+1) => stageMarks ω p.1 p.2)) =
      (fun ω k q => stageMarks ω k q) := by rfl
  rw [hc] at hh'
  simp_rw [Measure.infinitePi_eq_pi] at hh'
  exact hh'

theorem stageMarks_law (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1) (k : ℕ) :
    (markFieldLaw a).map (fun ω => stageMarks ω k) =
      Measure.pi (fun q : Square (k+1) => siteMarkLaw a q.1.val) := by
  let := siteMarkLaw_probability a ha
  have h := congrArg (fun ν : Measure ((k : ℕ) → Square (k+1) → AztecShuffle.PairDirection) =>
    ν.map (fun f => f k)) (allStageMarks_law a ha)
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.infinitePi_map_eval] at h
  exact h

theorem siteMarkLaw_normalized_singleton (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    {N : ℕ} (q : Square N) (p : AztecShuffle.PairDirection) :
    siteMarkLaw a q.1.val {p} = ENNReal.ofReal
      (AztecShuffle.pairProbability (AztecShuffle.targetCells (normalizedWeight a N) q) p) := by
  cases p with
  | westEast => rw [siteMarkLaw_westEast,AztecShuffle.pairProbability_westEast,squareProbability_normalized]
  | northSouth =>
    rw [siteMarkLaw_northSouth,AztecShuffle.pairProbability_northSouth
      (normalizedWeight_positive a ha N),squareProbability_normalized]

/-- Exact finite creation-mark mass, on the actual infinite mark space. -/
theorem stageMarks_probability (a : ℕ → ℝ) (ha : ∀ x, 0 < a x ∧ a x < 1)
    (k : ℕ) (marks : Square (k+1) → AztecShuffle.PairDirection) :
    markFieldLaw a {ω | stageMarks ω k = marks} =
      ENNReal.ofReal (AztecShuffle.markMass (normalizedWeight a (k+1)) marks) := by
  let := siteMarkLaw_probability a ha
  change markFieldLaw a ((fun ω => stageMarks ω k) ⁻¹' {marks}) = _
  rw [← Measure.map_apply (measurable_stageMarks k) (measurableSet_singleton marks),
    stageMarks_law a ha,Measure.pi_singleton]
  simp_rw [siteMarkLaw_normalized_singleton a ha]
  exact (ENNReal.ofReal_prod_of_nonneg (fun q _ =>
    (AztecShuffle.pairProbability_pos _
      (AztecShuffle.targetCells_pos (normalizedWeight_positive a ha (k+1)) q) (marks q)).le)).symm

end InhomogeneousModels.AztecParticle
