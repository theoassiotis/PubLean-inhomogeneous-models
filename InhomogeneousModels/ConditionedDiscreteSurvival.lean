module

public import InhomogeneousModels.ConditionedDiscretePath
public import InhomogeneousModels.ConditionedDiscreteIndependent

/-! Literal finite-time nonintersection events under the actual independent
particle process. The generic edge-event calculation retains the distinction
between Bernoulli endpoint tests and geometric closed-segment tests. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Preorder
open scoped BigOperators ENNReal
namespace InhomogeneousModels.ConditionedDiscrete

/-- Survive precisely the t update edges and finish at y. -/
def EdgeEvent {S : Type*} (R : S → S → Prop) (t : ℕ) (y : S) : Set (ℕ → S) :=
  {ω | ω t=y ∧ ∀ k, k<t → R (ω k) (ω (k+1))}

private def edgeSlice {S : Type*} (R : S → S → Prop) (t : ℕ) (z : S) : Set (Finset.Iic t → S) :=
  {v | v ⟨t,Finset.mem_Iic.mpr le_rfl⟩=z ∧ ∀ k (hk : k<t),
    R (v ⟨k,Finset.mem_Iic.mpr (by omega)⟩) (v ⟨k+1,Finset.mem_Iic.mpr (by omega)⟩)}

private theorem edgeSlice_preimage {S : Type*} (R : S → S → Prop) (t : ℕ) (z : S) :
    frestrictLe t ⁻¹' edgeSlice R t z=EdgeEvent R t z := by
  ext ω
  simp [edgeSlice,EdgeEvent,frestrictLe_apply]

/-- The source survival restriction is imposed on edges of a genuinely
normalized independent chain, before any determinant identity. -/
theorem edgeEvent_succ {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : S → S → ℝ) (hp : ∀ x, DetStructures.CountingProbability (p x))
    (R : S → S → Prop) (x y : S) (t : ℕ) :
    DetStructures.Path.trajectoryMeasure p hp x (EdgeEvent R (t+1) y)=
      ∑' z, DetStructures.Path.trajectoryMeasure p hp x (EdgeEvent R t z) *
        ENNReal.ofReal (if R z y then p z y else 0) := by
  let A : S → Set (ℕ → S) := fun z => {ω | ω ∈ EdgeEvent R t z ∧ ω (t+1)=y ∧ R z y}
  have hm (z : S) : MeasurableSet (A z) := by
    unfold A EdgeEvent
    measurability
  have hd : Pairwise (fun z w => Disjoint (A z) (A w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    rintro ω ⟨⟨hz,_⟩,_,_⟩ ⟨⟨hw,_⟩,_,_⟩
    exact hzw (hz.symm.trans hw)
  have hU : EdgeEvent R (t+1) y=⋃ z, A z := by
    ext ω
    simp only [EdgeEvent,mem_ofPred_eq,mem_iUnion,A]
    constructor
    · rintro ⟨hy,hR⟩
      refine ⟨ω t,⟨rfl,fun k hk => hR k (by omega)⟩,hy,?_⟩
      simpa only [hy] using hR t (by omega)
    · rintro ⟨z,⟨hz,hR⟩,hy,hzy⟩
      refine ⟨hy,?_⟩
      intro k hk
      by_cases hkt : k<t
      · exact hR k hkt
      · have he : k=t := by omega
        simpa only [he,hz,hy] using hzy
  rw [hU,measure_iUnion hd hm]
  apply tsum_congr
  intro z
  by_cases hR : R z y
  · have hfac := DetStructures.Path.trajectoryMeasure_prefix_next_pinned p hp x z y t
      (edgeSlice R t z) (fun v hv => hv.1)
    have he : A z={ω : ℕ → S | frestrictLe t ω ∈ edgeSlice R t z ∧ ω (t+1)=y} := by
      ext ω
      have h := Set.ext_iff.mp (edgeSlice_preimage R t z) ω
      simpa only [A,mem_ofPred_eq,mem_preimage,hR,and_true] using and_congr_left (fun _ => h.symm)
    rw [he,hfac,edgeSlice_preimage,ite_eq_left hR]
  · have he : A z=∅ := by ext ω; simp [A,hR]
    rw [he,measure_empty,ite_eq_right hR,ENNReal.ofReal_zero,mul_zero]

/-- Every finite nonintersection event is computed by the killed kernel,
under the actual infinite independent path probability measure. -/
theorem edgeEvent_eq_ennPower {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : S → S → ℝ) (hp : ∀ x, DetStructures.CountingProbability (p x))
    (R : S → S → Prop) (x y : S) (t : ℕ) :
    DetStructures.Path.trajectoryMeasure p hp x (EdgeEvent R t y)=
      DetStructures.Path.ennPower (fun z w => ENNReal.ofReal (if R z w then p z w else 0)) t x y := by
  induction t generalizing y with
  | zero =>
    have he : EdgeEvent R 0 y=(fun ω : ℕ → S => ω 0) ⁻¹' {y} := by
      ext ω
      simp [EdgeEvent]
    rw [he,← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton y),
      DetStructures.Path.trajectoryMeasure_initial]
    by_cases hxy : x=y <;> simp [DetStructures.Path.ennPower,hxy]
  | succ t ih =>
    rw [edgeEvent_succ,DetStructures.Path.ennPower_succ_right]
    exact tsum_congr (fun z => by rw [ih])

/-- The literal event X(t)=y with every original source update surviving. -/
def NonintersectionEvent (kind : Kind) {n : ℕ} (t : ℕ) (y : KilledDiscrete.Config n) :
    Set (ℕ → KilledDiscrete.Config n) := EdgeEvent (KilledDiscrete.SurvivesStep kind.step) t y

theorem independentMeasure_nonintersection_ennPower (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : KilledDiscrete.Config n) :
    independentMeasure a kind γ hγ hp x (NonintersectionEvent kind t y)=
      DetStructures.Path.ennPower (fun z w => ENNReal.ofReal (killedMass a kind γ hγ z w)) t x y :=
  edgeEvent_eq_ennPower (independentMass a kind γ hγ) (independentMass_probability a kind γ hγ hp)
    (KilledDiscrete.SurvivesStep kind.step) x y t

/-- A surviving strip always lands in the strict chamber. -/
theorem killedMass_zero_of_not_strict (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (x y : KilledDiscrete.Config n)
    (hy : ¬StrictMono y) : killedMass a kind γ hγ x y=0 := by
  have hs : ¬KilledDiscrete.SurvivesStep kind.step x y :=
    fun h => hy (KilledDiscrete.survivesStep_strictMono kind.step x y h)
  simp only [killedMass,ite_eq_right hs]

/-- Restricting to genuine chamber rows loses no nonzero killed path. -/
theorem killedEnnPower_restrict (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (t : ℕ) (x y : W n) :
    DetStructures.Path.ennPower (fun z w => ENNReal.ofReal (killedMass a kind γ hγ z w)) t x.val y.val=
      DetStructures.Path.ennPower
        (fun z w : W n => ENNReal.ofReal (killedMass a kind γ hγ z.val w.val)) t x y := by
  induction t generalizing x with
  | zero =>
    by_cases he : x.val=y.val <;> simp [DetStructures.Path.ennPower,Subtype.ext_iff,he]
  | succ t ih =>
    simp only [DetStructures.Path.ennPower]
    rw [← (Subtype.val_injective : Function.Injective (fun z : W n => z.val)).tsum_eq (by
      intro z hz
      refine ⟨⟨z,?_⟩,rfl⟩
      by_contra hn
      apply hz
      dsimp only
      rw [killedMass_zero_of_not_strict a kind γ hγ x.val z hn,ENNReal.ofReal_zero,zero_mul])]
    exact tsum_congr (fun z => by rw [ih])

theorem killedEnnPower_ne_top (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    DetStructures.Path.ennPower
      (fun z w : W n => ENNReal.ofReal (killedMass a kind γ hγ z.val w.val)) t x y≠∞ := by
  rw [← killedEnnPower_restrict,← independentMeasure_nonintersection_ennPower a kind γ hγ hp]
  exact measure_ne_top _ _

/-- Conversion to the real killed power is justified by the actual finite
probability of the nonintersection event. -/
theorem killedEnnPower_toReal (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    (DetStructures.Path.ennPower
      (fun z w : W n => ENNReal.ofReal (killedMass a kind γ hγ z.val w.val)) t x y).toReal=
      kernelPower (fun z w : W n => killedMass a kind γ hγ z.val w.val) t x y := by
  induction t generalizing x with
  | zero => by_cases he : x=y <;> simp [DetStructures.Path.ennPower,kernelPower,delta,he]
  | succ t ih =>
    simp only [DetStructures.Path.ennPower,kernelPower,compose]
    rw [ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro z
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (killedMass_nonneg a kind γ hγ hp x.val z.val),ih]
    · intro z
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (killedEnnPower_ne_top a kind γ hγ hp t z y)

/-- The killed endpoint formula holds on the original independent path law,
with every original Bernoulli/geometric update edge tested for survival. -/
theorem independentMeasure_nonintersection (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    ((independentMeasure a kind γ hγ hp x.val) (NonintersectionEvent kind t y.val)).toReal=
      kernelPower (fun z w : W n => killedMass a kind γ hγ z.val w.val) t x y := by
  rw [independentMeasure_nonintersection_ennPower,killedEnnPower_restrict,
    killedEnnPower_toReal a kind γ hγ hp]

/-- Section 8's first identity on the actual independent product path law,
using the exact inverse c-products prescribed by Proposition 6.3. -/
theorem independentMeasure_nonintersection_gauge (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    ((independentMeasure a kind γ hγ hp x.val) (NonintersectionEvent kind t y.val)).toReal=
      (∏ i, (kind.eigenvalue t (γ i))⁻¹) *
        (potential a kind γ y.val / potential a kind γ x.val) *
        kernelPower (fun z w : W n => KilledDiscrete.killedMass a kind.step z.val w.val) t x y := by
  rw [independentMeasure_nonintersection,killedPower_gauge,multiplier_eq_inverse_c]

/-- The cemetery construction records exactly the original pathwise killing,
including geometric horizontal endpoint collisions. -/
theorem independentMeasure_nonintersection_eq_cemetery (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ) (t : ℕ) (x y : W n) :
    ((independentMeasure a kind γ hγ hp x.val) (NonintersectionEvent kind t y.val)).toReal=
      ((cemeteryMeasure a kind γ hγ hp x) {ω | ω t=some y}).toReal := by
  rw [independentMeasure_nonintersection,cemeteryMeasure_endpoint]

/-- The same source identity on the literal product of the complete scalar
particle trajectories, with no process-law premise. -/
theorem particlePathProduct_nonintersection_gauge (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ) (t : ℕ) (x y : W n) :
    ((particlePathProduct a kind γ hγ hp x.val)
      (pathRows ⁻¹' NonintersectionEvent kind t y.val)).toReal=
      (∏ i, (kind.eigenvalue t (γ i))⁻¹) *
        (potential a kind γ y.val / potential a kind γ x.val) *
        kernelPower (fun z w : W n => KilledDiscrete.killedMass a kind.step z.val w.val) t x y := by
  have hm : MeasurableSet (NonintersectionEvent kind t y.val) := by
    unfold NonintersectionEvent EdgeEvent
    measurability
  rw [← Measure.map_apply (measurable_pathRows n) hm,particlePathProduct_map]
  exact independentMeasure_nonintersection_gauge a kind γ hγ hp t x y

end InhomogeneousModels.ConditionedDiscrete
