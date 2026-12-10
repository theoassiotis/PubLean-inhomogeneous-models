module

public import InhomogeneousModels.AztecParticleMarkMeasure
public import InhomogeneousModels.DiscreteArrayNormalization

/-! Independent spatial marks sampled at the OLD particle sites. Strict
order in each legal old row makes all queried (level,site) marks distinct. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InhomogeneousModels.BernoulliSpatialMarks
open AztecParticle AztecShuffle

abbrev LevelStreams (N : ℕ) := Fin N → ℕ → PairDirection

def levelMarkLaw {N : ℕ} (p : ℕ → ℝ) : Measure (LevelStreams N) :=
  Measure.infinitePi (fun _ : Fin N => spatialMarkLaw p)

theorem siteMarkLaw_probability_bounds (p : ℕ → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (x : ℕ) :
    IsProbabilityMeasure (siteMarkLaw p x) := by
  constructor
  simp only [siteMarkLaw,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (hp x).1 (sub_nonneg.mpr (hp x).2)]
  simp

theorem spatialMarkLaw_probability_bounds (p : ℕ → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    IsProbabilityMeasure (spatialMarkLaw p) := by
  letI := siteMarkLaw_probability_bounds p hp
  unfold spatialMarkLaw
  infer_instance

theorem levelMarkLaw_probability {N : ℕ} (p : ℕ → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    IsProbabilityMeasure (levelMarkLaw (N := N) p) := by
  letI := spatialMarkLaw_probability_bounds p hp
  unfold levelMarkLaw
  infer_instance

theorem levelMarkLaw_cells_independent {N : ℕ} (p : ℕ → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    iIndepFun (fun (q : Fin N × ℕ) (streams : LevelStreams N) => streams q.1 q.2)
      (levelMarkLaw p) := by
  letI := siteMarkLaw_probability_bounds p hp
  exact iIndepFun_uncurry_infinitePi' (fun (_ : Fin N) x => siteMarkLaw p x)
    (X := fun _ _ mark => mark) (by fun_prop)

theorem levelMarkLaw_cell_law {N : ℕ} (p : ℕ → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (q : Fin N × ℕ) :
    (levelMarkLaw p).map (fun streams => streams q.1 q.2) = siteMarkLaw p q.2 := by
  letI := siteMarkLaw_probability_bounds p hp
  letI := spatialMarkLaw_probability_bounds p hp
  change (Measure.infinitePi (fun _ : Fin N => spatialMarkLaw p)).map
    ((fun stream => stream q.2) ∘ (fun streams => streams q.1)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),Measure.infinitePi_map_eval]
  exact Measure.infinitePi_map_eval _ _

def selectedIndex {N : ℕ} (old : RawArray N) (q : Slot N) : Fin N × ℕ :=
  (q.1,old q.1 q.2)

theorem selectedIndex_injective {N : ℕ} (old : InhomogeneousModels.Array N) :
    Function.Injective (selectedIndex old.val) := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  have hn : n=m := congrArg Prod.fst h
  cases hn
  have hi : i=j := (old.property.1 n).injective (congrArg Prod.snd h)
  exact congrArg (Sigma.mk n) hi

def selectedMarks {N : ℕ} (old : RawArray N) (streams : LevelStreams N) : Slot N → PairDirection :=
  fun q => streams q.1 (old q.1 q.2)

@[fun_prop] theorem measurable_selectedMarks {N : ℕ} (old : RawArray N) :
    Measurable (selectedMarks old) := by
  unfold selectedMarks
  fun_prop

/-- Exact independent law of the spatial marks queried at all old particle
positions. Independence follows from legal-row strictness, not an assumption. -/
theorem selectedMarks_law {N : ℕ} (p : ℕ → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (old : InhomogeneousModels.Array N) :
    (levelMarkLaw p).map (selectedMarks old.val) =
      Measure.pi (fun q : Slot N => siteMarkLaw p (old.val q.1 q.2)) := by
  letI := levelMarkLaw_probability (N := N) p hp
  have hind := (levelMarkLaw_cells_independent (N := N) p hp).precomp (selectedIndex_injective old)
  have hm := hind.map_fun_eq_pi_map (fun (q : Slot N) => (by fun_prop :
    Measurable (fun streams : LevelStreams N => streams q.1 (old.val q.1 q.2))).aemeasurable)
  change (levelMarkLaw p).map (selectedMarks old.val) = _ at hm
  have hcell (q : Slot N) : (levelMarkLaw p).map
      (fun streams : LevelStreams N => streams q.1 (old.val q.1 q.2)) =
        siteMarkLaw p (old.val q.1 q.2) := levelMarkLaw_cell_law p hp (q.1,old.val q.1 q.2)
  simpa only [hcell] using hm

end InhomogeneousModels.BernoulliSpatialMarks
