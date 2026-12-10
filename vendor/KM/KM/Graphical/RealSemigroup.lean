module
public import KM.Graphical.TransitionSemigroup
public import DetStructures.Statements

/-! The actual graphical transition probabilities as an honest real
counting-density semigroup. This is the graphical law; no birth--death
identification is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Set
open scoped ENNReal
namespace KM.Graphical.RealSemigroup

def kernel (R : Rates) (t : ℝ) (x y : ℤ) : ℝ :=
  (SiegmundFlow.transition R 0 t x).real {y}

theorem measure_singletons_hasSum (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    HasSum (fun y : ℤ => μ.real {y}) 1 := by
  have hd : Pairwise (fun x y : ℤ => Disjoint ({x} : Set ℤ) {y}) := by
    intro x y hxy
    exact disjoint_singleton.mpr hxy
  have hu : (⋃ y : ℤ, ({y} : Set ℤ)) = univ := by ext y; simp
  have he : (∑' y : ℤ, μ {y}) = 1 := by
    rw [← measure_iUnion hd (fun y => measurableSet_singleton y),hu,measure_univ]
  have hs := ENNReal.hasSum_toReal (show (∑' y : ℤ, μ {y}) ≠ ∞ by rw [he]; simp)
  have ht : (∑' y : ℤ, (μ {y}).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun y => measure_ne_top μ {y}),he]
    rfl
  exact ht ▸ hs

theorem kernel_hasSum (R : Rates) (t : ℝ) (x : ℤ) : HasSum (kernel R t x) 1 :=
  measure_singletons_hasSum _

theorem kernel_nonneg (R : Rates) (t : ℝ) (x y : ℤ) : 0 ≤ kernel R t x y :=
  ENNReal.toReal_nonneg

theorem kernel_le_one (R : Rates) (t : ℝ) (x y : ℤ) : kernel R t x y ≤ 1 := by
  exact (kernel_hasSum R t x).summable.le_tsum y (fun z _ => kernel_nonneg R t x z) |>.trans_eq
    (kernel_hasSum R t x).tsum_eq

@[simp] theorem kernel_zero (R : Rates) (x y : ℤ) :
    kernel R 0 x y = DetStructures.delta x y := by
  simp only [kernel,TransitionSemigroup.transition_same_time]
  by_cases h : x = y
  · subst y
    simp [Measure.real,DetStructures.delta]
  · simp [Measure.real,Measure.dirac_apply',h,DetStructures.delta]

theorem kernel_chapman_kolmogorov (E : BoundedPaths.Environment) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℤ) :
    HasSum (fun z : ℤ => kernel E.rates s x z * kernel E.rates t z y)
      (kernel E.rates (s+t) x y) := by
  have hc := TransitionSemigroup.chapman_kolmogorov E ⟨s,hs⟩ ⟨t,ht⟩ x y
  change SiegmundFlow.transition E.rates 0 (s+t) x {y} =
    ∑' z : ℤ, SiegmundFlow.transition E.rates 0 s x {z} *
      SiegmundFlow.transition E.rates 0 t z {y} at hc
  have hfin : (∑' z : ℤ, SiegmundFlow.transition E.rates 0 s x {z} *
      SiegmundFlow.transition E.rates 0 t z {y}) ≠ ∞ := by
    rw [← hc]
    exact measure_ne_top _ _
  have hr := ENNReal.hasSum_toReal hfin
  have he : (∑' z : ℤ, (SiegmundFlow.transition E.rates 0 s x {z} *
      SiegmundFlow.transition E.rates 0 t z {y}).toReal) = kernel E.rates (s+t) x y := by
    rw [← ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),← hc]
    rfl
  rw [he] at hr
  simpa only [ENNReal.toReal_mul,kernel,Measure.real] using hr

theorem kernel_stochasticSemigroup (E : BoundedPaths.Environment) :
    DetStructures.StochasticSemigroup (kernel E.rates) := by
  refine ⟨fun _ _ x y => kernel_nonneg _ _ x y,
    fun t _ x => ⟨(kernel_hasSum _ t x).summable,(kernel_hasSum _ t x).tsum_eq⟩,
    kernel_zero _, ?_⟩
  intro s t hs ht x y
  exact ⟨(kernel_chapman_kolmogorov E s t hs ht x y).summable,
    (kernel_chapman_kolmogorov E s t hs ht x y).tsum_eq.symm⟩

end KM.Graphical.RealSemigroup
