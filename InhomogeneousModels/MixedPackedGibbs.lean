module

public import InhomogeneousModels.DiscreteRowLaw
public import InhomogeneousModels.MixedPackedLawFinite
public import InhomogeneousModels.PackedMixedSpectral

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

open MixedPackedLaw

private def stepsBirthSymbol (l : List DiscreteStep) (t : ℝ) (z : ℂ) : ℂ :=
  (l.map (fun step => step.symbol z)).prod * birthSymbol t z

private theorem stepsBirthSymbol_nil (t : ℝ) : stepsBirthSymbol [] t = birthSymbol t := by
  funext z
  simp [stepsBirthSymbol]

private theorem stepsBirthSymbol_cons (s : DiscreteStep) (l : List DiscreteStep) (t : ℝ) :
    stepsBirthSymbol (s :: l) t = fun z => s.symbol z * stepsBirthSymbol l t z := by
  funext z
  simp only [stepsBirthSymbol, List.map_cons, List.prod_cons, mul_assoc]

private theorem stepsBirthSymbol_packed (α β : List ℝ) (t : ℝ) :
    stepsBirthSymbol (α.map DiscreteStep.bernoulli ++ β.map DiscreteStep.geometric) t =
      packedSymbol α β t := by
  funext z
  simp only [stepsBirthSymbol, packedSymbol, List.map_append, List.prod_append, List.map_map,
    Function.comp_def, DiscreteStep.symbol]

private theorem stepsBirthSymbol_differentiableOn {a : Rates} {R : ℝ} (l : List DiscreteStep) (t : ℝ)
    (hl : ∀ step ∈ l, step.admissible a) (hgeom : ∀ β, .geometric β ∈ l → β * R ≤ 1) :
    DifferentiableOn ℂ (stepsBirthSymbol l t) (halfPlane R) := by
  induction l with
  | nil => rw [stepsBirthSymbol_nil]; exact (differentiable_birthSymbol t).differentiableOn
  | cons step rest ih =>
    rw [stepsBirthSymbol_cons]
    exact (KilledDiscrete.symbol_differentiable step (hl _ List.mem_cons_self)
      (fun β h => hgeom β (h ▸ List.mem_cons_self))).mul
      (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) (fun β hb => hgeom β (List.mem_cons_of_mem _ hb)))

private theorem stochastic_step {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (step : DiscreteStep)
    (hs : step.admissible a) (hgeom : ∀ β, step = .geometric β → β * R ≤ 1) (n : ℕ) :
    Stochastic (rowTransition a C step.symbol (N := n)) := by
  intro x
  refine ⟨fun y => ?_, ?_⟩
  · rw [← discreteRowKernel_eq_rowTransition hR hC step hs hgeom, Complex.ofReal_re]
    exact ⟨rfl, discreteRowKernel_nonneg a step hs x y⟩
  · have h₀ : step.symbol 0 = 1 := by
      cases step <;> simp [DiscreteStep.symbol, bernoulliSymbol, geometricSymbol]
    have hh := rowHKernel_hasSum_one hR hC (KilledDiscrete.symbol_differentiable step hs hgeom) h₀ x
    have hh' := Complex.reCLM.hasSum hh
    change HasSum (fun y => (rowHKernel a C step.symbol x y).re) 1 at hh'
    simpa only [← rowTransition_eq_rowHKernel] using hh'

private theorem rowTransition_compose_complex {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    (hg : DifferentiableOn ℂ g (halfPlane R)) {n : ℕ} (x y : W n) :
    compose (rowTransition a C f) (rowTransition a C g) x y =
      rowTransition a C (fun z => f z * g z) x y := by
  have ht (z : W n) : rowTransition a C f x z * rowTransition a C g z y =
      (derivativeDet a y / derivativeDet a x) * (rowMinor a C f x z * rowMinor a C g z y) := by
    unfold rowTransition
    field_simp [derivativeDet_ne_zero a x, derivativeDet_ne_zero a z]
  unfold compose
  simp_rw [ht, tsum_mul_left]
  exact congrArg (fun z : ℂ => derivativeDet a y / derivativeDet a x * z)
    (proposition44 hR hC hf hg x y)

private theorem rowTransition_compose_real {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    (hg : DifferentiableOn ℂ g (halfPlane R)) {n : ℕ}
    (hfreal : ∀ x y : W n, rowTransition a C f x y = (rowTransition a C f x y).re)
    (hgreal : ∀ x y : W n, rowTransition a C g x y = (rowTransition a C g x y).re)
    (x y : W n) :
    Complex.ofReal (compose (fun u v => (rowTransition a C f u v).re)
      (fun u v => (rowTransition a C g u v).re) x y) =
      rowTransition a C (fun z => f z * g z) x y := by
  unfold compose
  rw [Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul, ← hfreal, ← hgreal]
  exact rowTransition_compose_complex hR hC hf hg x y

private theorem stepsBirthSymbol_stochastic {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    (l : List DiscreteStep) (t : ℝ≥0)
    (hl : ∀ step ∈ l, step.admissible a)
    (hgeom : ∀ β, .geometric β ∈ l → β * R ≤ 1) (n : ℕ) :
    Stochastic (rowTransition a C (stepsBirthSymbol l t) (N := n)) := by
  have hpos : 0 < R := a.spread_nonneg.trans_lt hR
  induction l with
  | nil =>
    rw [stepsBirthSymbol_nil]
    simpa only [continuousSymbol, NNReal.coe_zero, sub_zero] using
      continuous_rowTransition_stochastic a C hC.2 0 t (zero_le : 0 ≤ t) n
  | cons step rest ih =>
    have hstep := hl step List.mem_cons_self
    have hrest : ∀ v ∈ rest, v.admissible a := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    have hgeomStep (β : ℝ) (hβ : step = .geometric β) : β * R ≤ 1 :=
      hgeom β (hβ ▸ List.mem_cons_self)
    have hgeomRest (β : ℝ) (hβ : .geometric β ∈ rest) : β * R ≤ 1 :=
      hgeom β (List.mem_cons_of_mem _ hβ)
    have hst := stochastic_step hpos hC step hstep hgeomStep n
    have hstRest := ih hrest hgeomRest
    let U (x y : W n) := (rowTransition a C step.symbol x y).re
    let V (x y : W n) := (rowTransition a C (stepsBirthSymbol rest t) x y).re
    have hU (x : W n) : DetStructures.CountingProbability (U x) :=
      ⟨fun y => ((hst x).1 y).2, (hst x).2.summable, (hst x).2.tsum_eq⟩
    have hV (x : W n) : DetStructures.CountingProbability (V x) :=
      ⟨fun y => ((hstRest x).1 y).2, (hstRest x).2.summable, (hstRest x).2.tsum_eq⟩
    have hcast (x y : W n) :
        Complex.ofReal (compose U V x y) = rowTransition a C (stepsBirthSymbol (step :: rest) t) x y := by
      rw [stepsBirthSymbol_cons]
      exact rowTransition_compose_real hR hC
        (KilledDiscrete.symbol_differentiable step hstep hgeomStep)
        (stepsBirthSymbol_differentiableOn rest t hrest hgeomRest)
        (fun x y => ((hst x).1 y).1) (fun x y => ((hstRest x).1 y).1) x y
    intro x
    have hp := DetStructures.countingProbability_mixture (hU x) hV
    refine ⟨fun y => ?_, ?_⟩
    · rw [← hcast x y, Complex.ofReal_re]
      exact ⟨rfl, hp.1 y⟩
    · have hs : HasSum (compose U V x) 1 := hp.2.1.hasSum_iff.mpr hp.2.2
      convert hs using 1
      funext y
      exact (congrArg Complex.re (hcast x y)).symm

/-- Every finite mixed symbol is a genuine stochastic row h kernel. This
is the finite probabilistic input to Proposition 10.2's infinite-symbol
limit; the chronological proof uses Lemma 3.4 and the checked row laws. -/
theorem packedSymbol_rowTransition_stochastic {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ b ∈ α, BernoulliBound a b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (hβR : ∀ b ∈ β, b * R ≤ 1) (n : ℕ) :
    Stochastic (rowTransition a C (packedSymbol α β t) (N := n)) := by
  rw [← stepsBirthSymbol_packed]
  apply stepsBirthSymbol_stochastic hR hC _ t (packedSteps_admissible a α β hα hβ)
  intro b hb
  rw [List.mem_append, List.mem_map, List.mem_map] at hb
  rcases hb with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
  · cases he
  · cases he
    exact hβR _ hx

private theorem ofReal_arrayGibbsFibre (a : Rates) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    (arrayGibbsFibre a y z : ℂ) = hatTower a y z / (rowH a (n + 1) y : ℂ) := by
  unfold arrayGibbsFibre
  rw [← detArrayFibre_eq_hatTower, Complex.ofReal_re]

private theorem arrayBirth_fibre_hasSum {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) {n : ℕ}
    (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * arrayBirth a t q z)
      ((rowTransition a C (birthSymbol t) y (topRow z)).re * arrayGibbsFibre a (topRow z) z) := by
  have hs := continuous_gibbs_fibre_hasSum hR hC t y z
  rw [← rowTransition_eq_rowHKernel] at hs
  have he : gibbsWeight a z / (rowH a (n + 1) (topRow z) : ℂ) =
      (arrayGibbsFibre a (topRow z) z : ℂ) := by
    rw [ofReal_arrayGibbsFibre]
    simp [hatTower]
  simp_rw [he, ← ofReal_arrayGibbsFibre] at hs
  have hout := Complex.reCLM.hasSum hs
  simpa only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero] using hout


/-- Iterate the literal discrete updates and then the continuous birth
semigroup on an arbitrary fixed-top Gibbs fibre. -/
private theorem stepsBirth_gibbs_fibre {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    (l : List DiscreteStep) (t : ℝ≥0)
    (hl : ∀ step ∈ l, step.admissible a)
    (hgeom : ∀ β, .geometric β ∈ l → β * R ≤ 1) (n : ℕ) :
    (∀ x y : W (n + 1), rowTransition a C (stepsBirthSymbol l t) x y =
      (rowTransition a C (stepsBirthSymbol l t) x y).re) ∧
    ∀ (y : W (n + 1)) (z : Array (n + 1)),
      HasSum (fun q => arrayGibbsFibre a y q * compose (arraySteps a l) (arrayBirth a t) q z)
        ((rowTransition a C (stepsBirthSymbol l t) y (topRow z)).re *
          arrayGibbsFibre a (topRow z) z) := by
  have hpos : 0 < R := a.spread_nonneg.trans_lt hR
  induction l with
  | nil =>
    rw [stepsBirthSymbol_nil]
    have hst := continuous_rowTransition_stochastic a C hC.2 0 t (zero_le : 0 ≤ t) (n + 1)
    refine ⟨fun x y => ?_, fun y z => ?_⟩
    · simpa only [continuousSymbol, NNReal.coe_zero, sub_zero] using (hst x).1 y |>.1
    · have he (q z : Array (n + 1)) :
          compose (arraySteps a []) (arrayBirth a t) q z = arrayBirth a t q z := by
        rw [arraySteps, compose, tsum_eq_single q]
        · simp [delta]
        · intro r hr; simp [delta, Ne.symm hr]
      simpa only [he] using arrayBirth_fibre_hasSum hpos hC t y z
  | cons step rest ih =>
    have hstep := hl step List.mem_cons_self
    have hrest : ∀ v ∈ rest, v.admissible a := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    have hgeomStep (β : ℝ) (hβ : step = .geometric β) : β * R ≤ 1 :=
      hgeom β (hβ ▸ List.mem_cons_self)
    have hgeomRest (β : ℝ) (hβ : .geometric β ∈ rest) : β * R ≤ 1 :=
      hgeom β (List.mem_cons_of_mem _ hβ)
    obtain ⟨hrealRest, hsumRest⟩ := ih hrest hgeomRest
    have hst := stochastic_step hpos hC step hstep hgeomStep (n + 1)
    let U (x y : W (n + 1)) := (rowTransition a C step.symbol x y).re
    let V (x y : W (n + 1)) := (rowTransition a C (stepsBirthSymbol rest t) x y).re
    let P := step.arrayMass a (N := n + 1)
    let Q := compose (arraySteps a rest) (arrayBirth a t) (S := Array (n + 1))
    have hU (x : W (n + 1)) : DetStructures.CountingProbability (U x) :=
      ⟨fun y => ((hst x).1 y).2, (hst x).2.summable, (hst x).2.tsum_eq⟩
    have hP (q : Array (n + 1)) : DetStructures.CountingProbability (P q) :=
      ⟨step.arrayMass_nonneg a hstep q, (DiscreteStep.arrayMass_hasSum a step hstep q).summable,
        (DiscreteStep.arrayMass_hasSum a step hstep q).tsum_eq⟩
    have hQ (q : Array (n + 1)) : DetStructures.CountingProbability (Q q) :=
      DetStructures.countingProbability_mixture
        (arraySteps_countingProbability a rest hrest q) (arrayBirth_countingProbability a t)
    have hcast (x y : W (n + 1)) :
        Complex.ofReal (compose U V x y) = rowTransition a C (stepsBirthSymbol (step :: rest) t) x y := by
      rw [stepsBirthSymbol_cons]
      exact rowTransition_compose_real hR hC
        (KilledDiscrete.symbol_differentiable step hstep hgeomStep)
        (stepsBirthSymbol_differentiableOn rest t hrest hgeomRest)
        (fun x y => ((hst x).1 y).1) hrealRest x y
    refine ⟨fun x y => ?_, fun y z => ?_⟩
    · rw [← hcast x y, Complex.ofReal_re]
    · have hone (x : W (n + 1)) (b : Array (n + 1)) :
          HasSum (fun q => arrayGibbsFibre a x q * P q b)
            (U x (topRow b) * arrayGibbsFibre a (topRow b) b) := by
        simp only [P, U, ← discreteRowKernel_eq_rowTransition hpos hC step hstep hgeomStep,
          Complex.ofReal_re]
        exact discrete_gibbs_fibre_step_hasSum a step hstep (step.twoLevelLink a hstep) x b
      have hh := arrayGibbsFibre_compose_hasSum a (V := V) hP hQ hU hone hsumRest y z
      have hQassoc (q b : Array (n + 1)) :
          compose P Q q b = compose (arraySteps a (step :: rest)) (arrayBirth a t) q b :=
        (DetStructures.counting_matrix_assoc hP
          (arraySteps_countingProbability a rest hrest) (arrayBirth_countingProbability a t) q b).symm
      have hreal : compose U V y (topRow z) =
          (rowTransition a C (stepsBirthSymbol (step :: rest) t) y (topRow z)).re := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re (hcast y (topRow z))
      simpa only [hQassoc, hreal] using hh

private theorem packedTerminalMass_eq_gibbs_on_rateContour {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C)
    (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ b ∈ α, BernoulliBound a b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (hβR : ∀ b ∈ β, b * R ≤ 1) {n : ℕ} (z : Array (n + 1)) :
    (packedTerminalMass a α β t z : ℂ) =
      rowMinor a C (packedSymbol α β t) (packedRow (n + 1)) (topRow z) /
        (rowH a (n + 1) (packedRow (n + 1)) : ℂ) * gibbsWeight a z := by
  let l := α.map DiscreteStep.bernoulli ++ β.map DiscreteStep.geometric
  have hl := packedSteps_admissible a α β hα hβ
  have hgeom (b : ℝ) (hb : .geometric b ∈ l) : b * R ≤ 1 := by
    change .geometric b ∈ α.map DiscreteStep.bernoulli ++ β.map DiscreteStep.geometric at hb
    rw [List.mem_append, List.mem_map, List.mem_map] at hb
    rcases hb with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
    · cases he
    · cases he
      exact hβR _ hx
  obtain ⟨hreal, hf⟩ := stepsBirth_gibbs_fibre hR hC l t hl hgeom n
  have hf' := (hf (packedRow (n + 1)) z).tsum_eq
  rw [arrayGibbsFibre_packed] at hf'
  rw [tsum_eq_single (packed (n + 1))] at hf'
  · simp only [delta, ite_true, one_mul] at hf'
    change packedTerminalMass a α β t z = _ at hf'
    rw [hf', Complex.ofReal_mul, ← hreal, ofReal_arrayGibbsFibre,
      hatTower, ite_eq_left rfl, rowTransition_eq_rowHKernel, rowHKernel]
    rw [show stepsBirthSymbol l t = packedSymbol α β t from stepsBirthSymbol_packed α β t]
    field_simp [rowH_cast_ne_zero a (packedRow (n + 1)), rowH_cast_ne_zero a (topRow z)]
  · intro q hq
    simp [delta, Ne.symm hq]

/-- The full mixed terminal mass has the normalized Gibbs determinant tower
of (83), from the actual chronological packed transitions of Theorem 2.9. -/
theorem packedTerminalMass_eq_gibbs {a : Rates} {C I : Contour}
    (α β : List ℝ) (t : ℝ≥0)
    (hα : ∀ b ∈ α, BernoulliBound a b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    {n : ℕ} (z : Array (n + 1)) :
    (packedTerminalMass a α β t z : ℂ) =
      rowMinor a C (packedSymbol α β t) (packedRow (n + 1)) (topRow z) /
        (rowH a (n + 1) (packedRow (n + 1)) : ℂ) * gibbsWeight a z := by
  obtain ⟨R, D, J, r, hR, hD, hβR, hDJ, _, _, _⟩ :=
    exists_packedMixed_spectral_contours a α β (fun b hb => (hα b hb).1) hβ
  rw [packedTerminalMass_eq_gibbs_on_rateContour hR hD α β t hα hβ hβR]
  congr 2
  unfold rowMinor
  congr 1
  ext i j
  apply toeplitz_packedSymbol_contour_eq a D C hDJ.1 hCI.1 hDJ.2.1 hCI.2.1 α β t
  intro w hw
  exact ⟨geometricPoles_outside hDJ w hw, geometricPoles_outside hCI w hw⟩

end InhomogeneousModels
