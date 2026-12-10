module

public import InhomogeneousModels.DiscreteTwoLevel
public import InhomogeneousModels.ContinuousGibbs

@[expose] public section

open Set
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

/-- The probability density of the weighted Gibbs tower with a prescribed
top row, as in (82). -/
def arrayGibbsFibre (a : Rates) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) : ℝ :=
  (hatTower a y z / (rowH a (n + 1) y : ℂ)).re

theorem arrayGibbsFibre_nonneg (a : Rates) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    0 ≤ arrayGibbsFibre a y z :=
  hatTower_normalized_re_nonneg a y z

theorem arrayGibbsFibre_hasSum (a : Rates) {n : ℕ} (y : W (n + 1)) :
    HasSum (arrayGibbsFibre a y) 1 := by
  change HasSum (fun z => (hatTower a y z / (rowH a (n + 1) y : ℂ)).re) 1
  exact Complex.reCLM.hasSum (hatTower_normalized_hasSum a y)

theorem arrayGibbsFibre_countingProbability (a : Rates) {n : ℕ} (y : W (n + 1)) :
    DetStructures.CountingProbability (arrayGibbsFibre a y) :=
  ⟨arrayGibbsFibre_nonneg a y, (arrayGibbsFibre_hasSum a y).summable,
    (arrayGibbsFibre_hasSum a y).tsum_eq⟩

theorem arrayGibbsFibre_support (a : Rates) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1))
    (hz : topRow z ≠ y) : arrayGibbsFibre a y z = 0 := by
  simp [arrayGibbsFibre, hatTower, Ne.symm hz]

theorem arrayGibbsFibre_of_topRow (a : Rates) {n : ℕ} (z : Array (n + 1)) :
    arrayGibbsFibre a (topRow z) z = (gibbsWeight a z).re / rowH a (n + 1) (topRow z) := by
  simp [arrayGibbsFibre, hatTower, Complex.div_ofReal_re]

theorem arrayGibbsFibre_packed (a : Rates) (n : ℕ) :
    arrayGibbsFibre a (packedRow (n + 1)) = delta (packed (n + 1)) := by
  funext z
  have h := congrArg Complex.re (detArrayFibre_eq_hatTower a (packedRow (n + 1)) z)
  change _ = arrayGibbsFibre a (packedRow (n + 1)) z at h
  rw [← h, Complex.ofReal_re]
  unfold DetStructures.Multilevel.arrayFibre
  rw [DetStructures.rowDensity_pure]
  change DetStructures.gibbs a.toDetEnvironment n (DetStructures.delta (fun i => i.val)) _ = _
  rw [DetStructures.gibbs_packed]
  have he : DetStructures.packed (n + 1) = toDetState z.val ↔ packed (n + 1) = z := by
    rw [← toDetState_packed]
    exact (toDetState_injective.comp Subtype.val_injective).eq_iff
  simp [DetStructures.delta, delta, he]

/-- Interlacing at the final adjacent pair of rows. -/
theorem topRow_arrayPrefix_interlaces {n : ℕ} (z : Array (n + 1 + 1)) :
    Interlaces (topRow (arrayPrefix z)).val (topRow z).val :=
  z.property.2 n (by omega)

/-- Appending an interlacing upper row to a legal array. -/
def arraySnoc {n : ℕ} (z : Array (n + 1)) (y : W (n + 1 + 1))
    (hy : Interlaces (topRow z).val y.val) : Array (n + 1 + 1) :=
  ⟨rawArraySnoc z.val y.val, by
    refine ⟨?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa only [rawArraySnoc_last] using y.property
      | cast j => simpa only [rawArraySnoc_castSucc] using z.property.1 j
    · intro m hm
      by_cases he : m = n
      · subst m
        change Interlaces (rawArraySnoc z.val y.val (Fin.last n).castSucc)
          (rawArraySnoc z.val y.val (Fin.last (n + 1)))
        rw [rawArraySnoc_last, rawArraySnoc_castSucc]
        exact hy
      · have hmn : m + 1 < n + 1 := by omega
        change Interlaces (rawArraySnoc z.val y.val (⟨m, by omega⟩ : Fin (n + 1)).castSucc)
          (rawArraySnoc z.val y.val (⟨m + 1, hmn⟩ : Fin (n + 1)).castSucc)
        simpa only [rawArraySnoc_castSucc] using z.property.2 m hmn⟩

@[simp] theorem arrayPrefix_arraySnoc {n : ℕ} (z : Array (n + 1)) (y : W (n + 1 + 1))
    (hy : Interlaces (topRow z).val y.val) : arrayPrefix (arraySnoc z y hy) = z :=
  Subtype.ext (rawArrayPrefix_snoc _ _)

@[simp] theorem topRow_arraySnoc {n : ℕ} (z : Array (n + 1)) (y : W (n + 1 + 1))
    (hy : Interlaces (topRow z).val y.val) : topRow (arraySnoc z y hy) = y :=
  Subtype.ext (rawArraySnoc_last _ _)

theorem arraySnoc_prefix_topRow {n : ℕ} (z : Array (n + 1 + 1)) :
    arraySnoc (arrayPrefix z) (topRow z) (topRow_arrayPrefix_interlaces z) = z := by
  apply Subtype.ext
  funext j
  induction j using Fin.lastCases with
  | last => exact rawArraySnoc_last _ _
  | cast j => exact rawArraySnoc_castSucc _ _ j

def arrayTopFibreEquiv {n : ℕ} (y : W (n + 1 + 1)) :
    {z : Array (n + 1) // Interlaces (topRow z).val y.val} ≃
      {z : Array (n + 1 + 1) // topRow z = y} where
  toFun z := ⟨arraySnoc z.val y z.property, topRow_arraySnoc _ _ _⟩
  invFun z := ⟨arrayPrefix z.val, by
    have he := congrArg (fun w : W (n + 1 + 1) => w.val) z.property
    exact (congrArg (Interlaces (topRow (arrayPrefix z.val)).val) he).mp
      (topRow_arrayPrefix_interlaces z.val)⟩
  left_inv z := Subtype.ext (arrayPrefix_arraySnoc z.val y z.property)
  right_inv z := by
    obtain ⟨z, hz⟩ := z
    cases hz
    exact Subtype.ext (arraySnoc_prefix_topRow z)

theorem arrayGibbsFibre_succ (a : Rates) {n : ℕ} (z : Array (n + 1 + 1)) :
    arrayGibbsFibre a (topRow z) z = rowLink a (topRow z) (topRow (arrayPrefix z)) *
      arrayGibbsFibre a (topRow (arrayPrefix z)) (arrayPrefix z) := by
  simp only [arrayGibbsFibre_of_topRow]
  have hg : (gibbsWeight a z).re =
      (gibbsWeight a (arrayPrefix z)).re * weightedLink a (topRow z) (topRow (arrayPrefix z)) := by
    rw [gibbsWeight_eq_real, gibbsWeight_eq_real]
    simp only [Complex.ofReal_re]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last]
    rw [weightedLink, ite_eq_left (topRow_arrayPrefix_interlaces z)]
    rfl
  rw [hg, rowLink]
  field_simp [rowH_ne_zero a (topRow (arrayPrefix z)), rowH_ne_zero a (topRow z)]

def oneRowArray (x : W 1) : Array 1 :=
  ⟨rawArraySnoc (packedRaw 0) x.val, by
    refine ⟨?_, fun n hn => by omega⟩
    intro j
    have hj : j = Fin.last 0 := Subsingleton.elim _ _
    subst j
    rw [rawArraySnoc_last]
    exact x.property⟩

@[simp] theorem topRow_oneRowArray (x : W 1) : topRow (oneRowArray x) = x :=
  Subtype.ext (rawArraySnoc_last (packedRaw 0) x.val)

theorem topRow_injective_one : Function.Injective (@topRow 0) := by
  intro x y h
  apply Subtype.ext
  funext j
  have hj : j = Fin.last 0 := Fin.eq_zero j
  subst j
  exact congrArg Subtype.val h

private theorem arrayGibbsFibre_one (a : Rates) (x : W 1) :
    arrayGibbsFibre a x = delta (oneRowArray x) := by
  funext z
  by_cases hz : topRow z = x
  · have he : oneRowArray x = z := topRow_injective_one ((topRow_oneRowArray x).trans hz.symm)
    rw [← hz, arrayGibbsFibre_of_topRow, rowH_one]
    simp [gibbsWeight, delta, he, hz]
  · have he : oneRowArray x ≠ z := by
      intro h
      exact hz ((congrArg topRow h).symm.trans (topRow_oneRowArray x))
    rw [arrayGibbsFibre_support a x z hz]
    simp [delta, he]

private theorem arrayMass_one (a : Rates) (step : DiscreteStep)
    (hs : step.admissible a) (q z : Array 1) :
    step.arrayMass a q z = discreteRowKernel a step (topRow q) (topRow z) := by
  unfold discreteRowKernel
  rw [rowH_one a (topRow z), rowH_one a (topRow q), div_one, one_mul]
  cases step with
  | bernoulli α =>
    simp only [DiscreteStep.arrayMass, Fintype.prod_sigma, Fin.prod_univ_one]
    change (∏ j : Fin 1, bernoulliSlotMass a α q.val z.val ⟨0, j⟩) = _
    rw [Fin.prod_univ_one]
    change bernoulliSlotMass a α q.val z.val ⟨⟨0, by decide⟩, 0⟩ = _
    rw [bernoulliSlotMass_bottom a α q.val z.val (show 0 < 1 by decide)]
    unfold KilledDiscrete.killedMass KilledDiscrete.SurvivesStep
    simp only [(topRow q).property, (topRow z).property, and_self, ite_true,
      KilledDiscrete.independentMass, KilledDiscrete.mass]
    change _ = ∏ j : Fin 1, bernoulliMass a α (q.val (Fin.last 0) j) (z.val (Fin.last 0) j)
    rw [Fin.prod_univ_one]
    rfl
  | geometric β =>
    have h : 0 ≤ β := hs.1
    simp only [DiscreteStep.arrayMass, Fintype.prod_sigma, Fin.prod_univ_one]
    change (∏ j : Fin 1, geometricSlotMass a β q.val z.val ⟨0, j⟩) = _
    rw [Fin.prod_univ_one]
    change geometricSlotMass a β q.val z.val ⟨⟨0, by decide⟩, 0⟩ = _
    rw [geometricSlotMass_bottom a β q.val z.val (show 0 < 1 by decide),
      ← KilledDiscrete.det_geometricMass a h (topRow q) (topRow z), Matrix.det_fin_one]
    rfl

private theorem arrayMass_step_factor (a : Rates) (step : DiscreteStep) {n : ℕ}
    (q z : Array (n + 1 + 1)) :
    step.arrayMass a q z = step.arrayMass a (arrayPrefix q) (arrayPrefix z) *
      discreteUpperMass a step (topRow (arrayPrefix q)) (topRow (arrayPrefix z))
        (topRow q) (topRow z) := by
  have hz : z.val = rawArraySnoc (arrayPrefix z).val (topRow z).val :=
    (congrArg Subtype.val (arraySnoc_prefix_topRow z)).symm
  have h (x y : Array (n + 1 + 1)) : step.arrayMass a x y = step.rawArrayMass a x.val y.val := by
    cases step <;> rfl
  rw [h, hz, DiscreteStep.rawArrayMass_snoc]
  cases step with
  | bernoulli α => rw [rowFactor_bernoulli_succ]; rfl
  | geometric β => rw [rowFactor_geometric_succ]; rfl



private theorem arrayMass_le_one (a : Rates) (step : DiscreteStep)
    (hs : step.admissible a) {n : ℕ} (q z : Array n) : step.arrayMass a q z ≤ 1 := by
  have h := DiscreteStep.arrayMass_hasSum a step hs q
  exact h.tsum_eq ▸ h.summable.le_tsum z (fun r _ => step.arrayMass_nonneg a hs q r)

/-- Proposition 6.1 for a single discrete update, conditional precisely on
the source two-level link. The transition on arrays is the literal update. -/
theorem discrete_gibbs_fibre_step_hasSum (a : Rates) (step : DiscreteStep)
    (hs : step.admissible a) (hlink : DiscreteTwoLevelLink a step)
    {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => arrayGibbsFibre a y q * step.arrayMass a q z)
      (discreteRowKernel a step y (topRow z) * arrayGibbsFibre a (topRow z) z) := by
  induction n with
  | zero =>
    simp only [arrayGibbsFibre_one]
    have h₁ (q : Array 1) : delta (oneRowArray y) q * step.arrayMass a q z =
        if q = oneRowArray y then step.arrayMass a (oneRowArray y) z else 0 := by
      by_cases hq : q = oneRowArray y
      · subst q; simp [delta]
      · simp [delta, hq, Ne.symm hq]
    simp_rw [h₁, delta, ite_eq_left (topRow_injective_one (topRow_oneRowArray (topRow z)))]
    rw [mul_one, ← topRow_oneRowArray y, ← arrayMass_one a step hs]
    exact hasSum_ite_eq _ _
  | succ n ih =>
    let z₀ := arrayPrefix z
    let y' := topRow z
    let x' := topRow z₀
    let f (q : Array (n + 1 + 1)) := arrayGibbsFibre a y q * step.arrayMass a q z
    let g (q : Array (n + 1)) :=
      rowLink a y (topRow q) * (arrayGibbsFibre a (topRow q) q * step.arrayMass a q z₀) *
        discreteUpperMass a step (topRow q) x' y y'
    let e := arrayTopFibreEquiv y
    have hf : Summable f := by
      apply (arrayGibbsFibre_hasSum a y).summable.of_nonneg_of_le
      · intro q
        exact mul_nonneg (arrayGibbsFibre_nonneg a y q) (step.arrayMass_nonneg a hs q z)
      · intro q
        exact mul_le_of_le_one_right (arrayGibbsFibre_nonneg a y q) (arrayMass_le_one a step hs q z)
    have hfg (q : {q : Array (n + 1) // Interlaces (topRow q).val y.val}) : f (e q).val = g q.val := by
      change f (arraySnoc q.val y q.property) = _
      have htop := topRow_arraySnoc q.val y q.property
      simp only [f, g, z₀, x', y', arrayMass_step_factor a step (arraySnoc q.val y q.property) z,
        arrayPrefix_arraySnoc, htop]
      have hG : arrayGibbsFibre a y (arraySnoc q.val y q.property) =
          rowLink a y (topRow q.val) * arrayGibbsFibre a (topRow q.val) q.val := by
        calc
          _ = arrayGibbsFibre a (topRow (arraySnoc q.val y q.property)) (arraySnoc q.val y q.property) :=
            congrArg (fun v => arrayGibbsFibre a v (arraySnoc q.val y q.property)) htop.symm
          _ = _ := by rw [arrayGibbsFibre_succ, arrayPrefix_arraySnoc, htop]
      rw [hG]
      ring
    have hfzero (q : Array (n + 1 + 1)) (hq : topRow q ≠ y) : f q = 0 := by
      simp [f, arrayGibbsFibre_support a y q hq]
    have hgzero (q : Array (n + 1)) (hq : ¬ Interlaces (topRow q).val y.val) : g q = 0 := by
      simp [g, rowLink, weightedLink, hq]
    have hsums : (∑' q : Array (n + 1 + 1), f q) = ∑' q : Array (n + 1), g q := by
      rw [← tsum_subtype_eq_of_support_subset (s := {q | topRow q = y})
        (fun q hq => by by_contra hn; exact hq (hfzero q hn))]
      change (∑' q : {q : Array (n + 1 + 1) // topRow q = y}, f q.val) = _
      rw [← e.tsum_eq (fun q => f q.val)]
      simp only [hfg]
      exact tsum_subtype_eq_of_support_subset (s := {q | Interlaces (topRow q).val y.val})
        (fun q hq => by by_contra hn; exact hq (hgzero q hn))
    have hgs : Summable g := by
      let inc (q : {q : Array (n + 1 + 1) // topRow q = y}) := q.val
      have hinjective : Function.Injective inc := fun _ _ h => Subtype.ext h
      have hfibre := hf.comp_injective hinjective
      have hgsub := (e.summable_iff.mpr hfibre).congr hfg
      let coe (q : {q : Array (n + 1) // Interlaces (topRow q).val y.val}) := q.val
      have hi : Function.Injective coe := Subtype.val_injective
      have hh := (hi.hasSum_iff (f := g) (fun q hq => hgzero q (fun h => hq ⟨⟨q,h⟩,rfl⟩))).mp
        hgsub.hasSum
      exact hh.summable
    have heach (x : W (n + 1)) :
        (∑' q : {q : Array (n + 1) // topRow q = x}, g q.val) =
          rowLink a y x * (discreteRowKernel a step x x' * arrayGibbsFibre a x' z₀) *
            discreteUpperMass a step x x' y y' := by
      have hfun : (fun q : {q : Array (n + 1) // topRow q = x} => g q.val) =
          fun q => rowLink a y x *
            (arrayGibbsFibre a x q.val * step.arrayMass a q.val z₀) *
            discreteUpperMass a step x x' y y' := by
        funext q
        simp only [g, q.property]
      rw [hfun, tsum_mul_right, tsum_mul_left]
      have hsubset : Function.support (fun q => arrayGibbsFibre a x q * step.arrayMass a q z₀) ⊆
          {q | topRow q = x} := by
        intro q hq
        by_contra hn
        apply hq
        change arrayGibbsFibre a x q * step.arrayMass a q z₀ = 0
        rw [arrayGibbsFibre_support a x q hn, zero_mul]
      have heq : (∑' q : {q : Array (n + 1) // topRow q = x},
          arrayGibbsFibre a x q.val * step.arrayMass a q.val z₀) =
          discreteRowKernel a step x x' * arrayGibbsFibre a x' z₀ :=
        (tsum_subtype_eq_of_support_subset hsubset).trans (ih x z₀).tsum_eq
      rw [heq]
    have hgroup :
        (∑' q : Array (n + 1), g q) =
          ∑' x : W (n + 1), rowLink a y x *
            (discreteRowKernel a step x x' * arrayGibbsFibre a x' z₀) *
            discreteUpperMass a step x x' y y' := by
      let split := Equiv.sigmaFiberEquiv (@topRow n)
      rw [← split.tsum_eq g]
      exact (split.summable_iff.mpr hgs).tsum_sigma.trans (tsum_congr heach)
    apply hf.hasSum_iff.mpr
    rw [hsums, hgroup]
    simp_rw [show ∀ x : W (n + 1), rowLink a y x *
        (discreteRowKernel a step x x' * arrayGibbsFibre a x' z₀) *
        discreteUpperMass a step x x' y y' =
        (rowLink a y x * discreteRowKernel a step x x' *
          discreteUpperMass a step x x' y y') * arrayGibbsFibre a x' z₀ from fun _ => by ring]
    rw [tsum_mul_right, (hlink (n + 1) y y' x').tsum_eq, arrayGibbsFibre_succ]
    ring

end InhomogeneousModels
