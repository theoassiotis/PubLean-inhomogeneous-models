module

public import InhomogeneousModels.BernoulliCouplingNormalized
public import InhomogeneousModels.GeometricCoupling
public import InhomogeneousModels.DiscreteGibbsEvolution
public import InhomogeneousModels.ScalarRealMoments
public import InhomogeneousModels.ContinuousTopProcess

/-! The actual row and Gibbs evolution on all scalar interval contours
permitted in Theorems 9.5 and 9.6. No zero-enclosure condition is added. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set
open scoped BigOperators NNReal
namespace InhomogeneousModels

/-- Scalar contour transfer uses only the actual rate and geometric poles;
there is no zero pole in a scalar transition integral. -/
theorem toeplitz_packedSymbol_scalarContour_eq {a : Rates} {C D : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside)
    (α β : List ℝ) (t : ℝ)
    (hpoles : ∀ z ∈ geometricPoles β, z ∈ C.outside ∧ z ∈ D.outside) (x y : ℕ) :
    toeplitz a C (packedSymbol α β t) x y = toeplitz a D (packedSymbol α β t) x y := by
  obtain ⟨F, _, hF, _, hfactor, _⟩ := packedSymbol_finite_poles α β t
  let c : ℂ := ∏ k ∈ Finset.range (y + 1), -(a.atSite k : ℂ)
  let poles := ratePoles a (y + 1) ++ geometricPoles β
  have he (z : ℂ) : p a x z / p a (y + 1) z * packedSymbol α β t z =
      c * ((p a x z * F z) * inverseProduct poles z) := by
    rw [div_eq_mul_inv, p_inv_eq_inverseProduct, hfactor]
    simp only [poles, c, inverseProduct_append]
    ring
  unfold toeplitz
  simp_rw [he, Contour.integral_const_mul]
  congr 2
  apply C.integral_mul_inverseProduct_eq_of_entire D poles _ _ ((differentiable_p a x).mul hF)
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_map.mp hz with ⟨k, _, rfl⟩
      exact ⟨(hC k).1, (hD k).1⟩
    · exact ⟨(hpoles z hz).1.1, (hpoles z hz).2.1⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_map.mp hz with ⟨k, _, rfl⟩
      exact (hC k).2.trans (hD k).2.symm
    · exact (hpoles z hz).1.2.trans (hpoles z hz).2.2.symm

/-- Transfer the actual finite mixed interval to any other source-allowed
scalar interval contour, including contours that do not enclose zero. -/
theorem toeplitz_discreteSymbol_scalarIntervalContour_eq {a : Rates} {C D : Contour}
    {steps : ℕ → DiscreteStep} (hsteps : ∀ k, (steps k).admissible a) (s t : ℕ)
    (hC : ScalarIntervalContour a C (geometricParameters steps s t))
    (hD : ScalarIntervalContour a D (geometricParameters steps s t)) (x y : ℕ) :
    toeplitz a C (discreteSymbol steps s t) x y = toeplitz a D (discreteSymbol steps s t) x y := by
  obtain ⟨RC, hRC, hC, hβC⟩ := hC
  obtain ⟨RD, hRD, hD, hβD⟩ := hD
  obtain ⟨α, β, hsymbol, _, hβ⟩ := exists_discreteSymbol_packedSymbol steps s t
  rw [hsymbol]
  apply toeplitz_packedSymbol_scalarContour_eq hC.2 hD.2 α β 0
  intro z hz
  rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
  have hb' : b ∈ β ∧ b ≠ 0 := by simpa only [List.mem_filter, decide_eq_true_eq] using hb
  have hparam : b ∈ geometricParameters steps s t := by rw [← hβ]; exact hb'.1
  have hBC := hβC b hparam
  have hBD := hβD b hparam
  obtain ⟨k, _, _, hk⟩ := hparam
  have hbound : GeometricBound a b := by simpa only [hk, DiscreteStep.admissible] using hsteps k
  have hbpos := lt_of_le_of_ne hbound.1 (Ne.symm hb'.2)
  exact ⟨geometricPole_outside_rateContour hC hbpos hBC,
    geometricPole_outside_rateContour hD hbpos hBD⟩

private theorem discrete_twoLevelLink_all {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ k, (steps k).admissible a) : ∀ k, DiscreteTwoLevelLink a (steps k) := by
  intro k
  cases hs : steps k with
  | bernoulli b => exact BernoulliCoupling.bernoulli_discreteTwoLevelLink a b
  | geometric b =>
    have hb : GeometricBound a b := by simpa only [hs, DiscreteStep.admissible] using hsteps k
    exact proposition515_geometric_hasSum a hb.1

private def singletonEdgeRow (x : ℕ) : W 1 :=
  ⟨fun _ => x, fun _i _j hij => False.elim ((ne_of_lt hij) (Subsingleton.elim _ _))⟩

private theorem rowTransition_one_eq_toeplitz (a : Rates) (C : Contour) (f : ℂ → ℂ) (x y : ℕ) :
    rowTransition a C f (singletonEdgeRow x) (singletonEdgeRow y) = toeplitz a C f x y := by
  rw [rowTransition_eq_rowHKernel, rowHKernel, rowH_one, rowH_one]
  simp only [Complex.ofReal_one, div_one, one_mul, rowMinor, Matrix.det_fin_one, singletonEdgeRow]

private theorem realScalarKernel_of_row_stochastic {a : Rates} {C : Contour} {f : ℂ → ℂ}
    (hs : Stochastic (rowTransition a C f (N := 1))) : RealScalarKernel a C f := by
  intro x y
  simpa only [rowTransition_one_eq_toeplitz] using ((hs (singletonEdgeRow x)).1 (singletonEdgeRow y)).1

/-- A finite discrete interval has a good analytic contour with margin above
the spread, and its actual stochastic row and Gibbs-fibre evolutions. -/
theorem exists_discrete_edge_interval_data (a : Rates) (steps : ℕ → DiscreteStep)
    (hsteps : ∀ k, (steps k).admissible a) (s t : ℕ) (hst : s ≤ t) :
    ∃ (R : ℝ) (D : Contour), a.spread < R ∧ RateContour a R D ∧
      ScalarIntervalContour a D (geometricParameters steps s t) ∧
      DifferentiableOn ℂ (discreteSymbol steps s t) (halfPlane R) ∧
      RealScalarKernel a D (discreteSymbol steps s t) ∧
      (∀ n, Stochastic (rowTransition a D (discreteSymbol steps s t) (N := n))) ∧
      (∀ n (y : W (n + 1)) (z : Array (n + 1)),
        HasSum (fun q => arrayGibbsFibre a y q * arrayDiscrete a steps s t q z)
          ((rowTransition a D (discreteSymbol steps s t) y (topRow z)).re *
            arrayGibbsFibre a (topRow z) z)) ∧
      ∀ C, ScalarIntervalContour a C (geometricParameters steps s t) → ∀ x y,
        toeplitz a C (discreteSymbol steps s t) x y = toeplitz a D (discreteSymbol steps s t) x y := by
  obtain ⟨R, D, I, r, hR, hD, hgeom, hDI, _, _, _⟩ :=
    exists_discrete_spectral_contours a steps hsteps t
  have hinterval : ScalarIntervalContour a D (geometricParameters steps s t) := by
    refine ⟨R, a.spread_nonneg.trans_lt hR, hD, ?_⟩
    rintro b ⟨k, hsk, hkt, hk⟩
    exact hgeom k (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simpa only [zero_add] using hkt⟩) b hk
  have hstoch (n : ℕ) : Stochastic (rowTransition a D (discreteSymbol steps s t) (N := n)) :=
    discrete_rowTransition_stochastic a steps hsteps t D I hDI hst le_rfl n
  refine ⟨R, D, hR, hD, hinterval,
    discreteSymbol_differentiable_of_prefix hsteps hgeom le_rfl,
    realScalarKernel_of_row_stochastic (hstoch 1), hstoch, ?_, ?_⟩
  · intro n y z
    exact discrete_gibbs_fibre_interval_hasSum hsteps (discrete_twoLevelLink_all hsteps) hDI hst le_rfl y z
  · intro C hC x y
    exact toeplitz_discreteSymbol_scalarIntervalContour_eq hsteps s t hC hinterval x y

private theorem rowTransition_eq_of_toeplitz_eq {a : Rates} {C D : Contour} {f : ℂ → ℂ}
    (h : ∀ x y, toeplitz a C f x y = toeplitz a D f x y)
    {n : ℕ} (x y : W n) : rowTransition a C f x y = rowTransition a D f x y := by
  unfold rowTransition rowMinor
  simp_rw [h]

/-- Actual discrete Gibbs-fibre evolution on every source-allowed scalar contour. -/
theorem discrete_edge_interval_fibre_hasSum {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ k, (steps k).admissible a) {s t : ℕ} (hst : s ≤ t) {C : Contour}
    (hC : ScalarIntervalContour a C (geometricParameters steps s t))
    {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * arrayDiscrete a steps s t q z)
      ((rowTransition a C (discreteSymbol steps s t) y (topRow z)).re *
        arrayGibbsFibre a (topRow z) z) := by
  obtain ⟨R, D, hR, hD, hinterval, hdiff, hreal, hstoch, hfibre, htransfer⟩ :=
    exists_discrete_edge_interval_data a steps hsteps s t hst
  rw [rowTransition_eq_of_toeplitz_eq (htransfer C hC)]
  exact hfibre n y z

/-- Stochasticity on every scalar interval contour permitted by §9. -/
theorem discrete_edge_interval_stochastic {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ k, (steps k).admissible a) {s t : ℕ} (hst : s ≤ t) {C : Contour}
    (hC : ScalarIntervalContour a C (geometricParameters steps s t)) (n : ℕ) :
    Stochastic (rowTransition a C (discreteSymbol steps s t) (N := n)) := by
  obtain ⟨R, D, hR, hD, hinterval, hdiff, hreal, hstoch, hfibre, htransfer⟩ :=
    exists_discrete_edge_interval_data a steps hsteps s t hst
  have he : rowTransition a C (discreteSymbol steps s t) (N := n) =
      rowTransition a D (discreteSymbol steps s t) :=
    funext (fun x => funext (fun y => rowTransition_eq_of_toeplitz_eq (htransfer C hC) x y))
  rw [he]
  exact hstoch n

/-- Reality of the exact scalar mixed kernel on the full §9 contour class. -/
theorem discrete_edge_interval_real {a : Rates} {steps : ℕ → DiscreteStep}
    (hsteps : ∀ k, (steps k).admissible a) {s t : ℕ} (hst : s ≤ t) {C : Contour}
    (hC : ScalarIntervalContour a C (geometricParameters steps s t)) :
    RealScalarKernel a C (discreteSymbol steps s t) :=
  realScalarKernel_of_row_stochastic (discrete_edge_interval_stochastic hsteps hst hC 1)

private theorem edge_ofReal_arrayGibbsFibre (a : Rates) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    (arrayGibbsFibre a y z : ℂ) = hatTower a y z / (rowH a (n + 1) y : ℂ) := by
  unfold arrayGibbsFibre
  rw [← detArrayFibre_eq_hatTower, Complex.ofReal_re]

private theorem continuous_edge_good_fibre {a : Rates} {R : ℝ} {D : Contour}
    (hR : 0 < R) (hD : RateContour a R D) (s t : ℝ≥0) (hst : s ≤ t)
    {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * arrayContinuous (n + 1) a s t q z)
      ((rowTransition a D (continuousSymbol s t) y (topRow z)).re *
        arrayGibbsFibre a (topRow z) z) := by
  let dt : ℝ≥0 := ⟨(t : ℝ) - s, sub_nonneg.mpr (by exact_mod_cast hst)⟩
  have hs := continuous_gibbs_fibre_hasSum hR hD dt y z
  rw [← rowTransition_eq_rowHKernel] at hs
  have he : gibbsWeight a z / (rowH a (n + 1) (topRow z) : ℂ) =
      (arrayGibbsFibre a (topRow z) z : ℂ) := by
    rw [edge_ofReal_arrayGibbsFibre]
    simp [hatTower]
  simp_rw [he, ← edge_ofReal_arrayGibbsFibre] at hs
  have hout := Complex.hasSum_re hs
  have hdt : (dt : ℝ) = (t : ℝ) - s := rfl
  simpa only [continuousSymbol, arrayContinuous, hdt, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] using hout

/-- The continuous interval also has a good contour with margin above the
spread, actual row stochasticity, and actual Gibbs-fibre evolution. -/
theorem exists_continuous_edge_interval_data (a : Rates) (s t : ℝ≥0) (hst : s ≤ t) :
    ∃ (R : ℝ) (D : Contour), a.spread < R ∧ RateContour a R D ∧
      ScalarIntervalContour a D ∅ ∧
      DifferentiableOn ℂ (continuousSymbol s t) (halfPlane R) ∧
      RealScalarKernel a D (continuousSymbol s t) ∧
      (∀ n, Stochastic (rowTransition a D (continuousSymbol s t) (N := n))) ∧
      (∀ n (y : W (n + 1)) (z : Array (n + 1)),
        HasSum (fun q => arrayGibbsFibre a y q * arrayContinuous (n + 1) a s t q z)
          ((rowTransition a D (continuousSymbol s t) y (topRow z)).re *
            arrayGibbsFibre a (topRow z) z)) ∧
      ∀ C, ScalarIntervalContour a C ∅ → ∀ x y,
        toeplitz a C (continuousSymbol s t) x y = toeplitz a D (continuousSymbol s t) x y := by
  let R := a.spread + 1
  have hR : a.spread < R := by dsimp [R]; linarith
  have hRpos : 0 < R := a.spread_nonneg.trans_lt hR
  obtain ⟨D, r, hD, h0D, _, _, _⟩ := exists_newtonContour_at_zero a R hRpos
  have hstoch (n : ℕ) : Stochastic (rowTransition a D (continuousSymbol s t) (N := n)) :=
    continuous_rowTransition_stochastic a D hD.2 s t hst n
  refine ⟨R, D, hR, hD, ⟨R, hRpos, hD, by simp⟩,
    (differentiable_birthSymbol ((t : ℝ) - s)).differentiableOn,
    realScalarKernel_of_row_stochastic (hstoch 1), hstoch, ?_, ?_⟩
  · intro n y z
    exact continuous_edge_good_fibre hRpos hD s t hst y z
  · intro C hC x y
    obtain ⟨RC, hRC, hC, _⟩ := hC
    exact toeplitz_contour_eq_of_entire_rates a C D hC.2 hD.2
      (differentiable_birthSymbol ((t : ℝ) - s)) x y

/-- The actual continuous Gibbs fibre identity on every §9 scalar contour. -/
theorem continuous_edge_interval_fibre_hasSum {a : Rates} {s t : ℝ≥0} (hst : s ≤ t)
    {C : Contour} (hC : ScalarIntervalContour a C ∅)
    {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * arrayContinuous (n + 1) a s t q z)
      ((rowTransition a C (continuousSymbol s t) y (topRow z)).re *
        arrayGibbsFibre a (topRow z) z) := by
  obtain ⟨R, D, hR, hD, hinterval, hdiff, hreal, hstoch, hfibre, htransfer⟩ :=
    exists_continuous_edge_interval_data a s t hst
  rw [rowTransition_eq_of_toeplitz_eq (htransfer C hC)]
  exact hfibre n y z

/-- Actual continuous row stochasticity on the scalar interval contour class. -/
theorem continuous_edge_interval_stochastic {a : Rates} {s t : ℝ≥0} (hst : s ≤ t)
    {C : Contour} (hC : ScalarIntervalContour a C ∅) (n : ℕ) :
    Stochastic (rowTransition a C (continuousSymbol s t) (N := n)) := by
  obtain ⟨R, hR, hC, _⟩ := hC
  exact continuous_rowTransition_stochastic a C hC.2 s t hst n

/-- Actual continuous scalar reality on every allowed interval contour. -/
theorem continuous_edge_interval_real {a : Rates} {s t : ℝ≥0} (hst : s ≤ t)
    {C : Contour} (hC : ScalarIntervalContour a C ∅) :
    RealScalarKernel a C (continuousSymbol s t) :=
  realScalarKernel_of_row_stochastic (continuous_edge_interval_stochastic hst hC 1)

end InhomogeneousModels
