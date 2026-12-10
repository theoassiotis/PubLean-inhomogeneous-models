module

public import InhomogeneousModels.LevelGibbsLink
public import InhomogeneousModels.DiscreteTwoLevel

/-! The change of density in (84), (89) and (95) for an elementary
Bernoulli or geometric update. The upper conditional update is unchanged. -/
@[expose] public section

open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

open LevelAlternantBranching (segmentProduct)

/-- The elementary killed-row formula of (15), evaluated on real nodes. -/
def levelDiscreteRow (a : Rates) (step : DiscreteStep) {n : ℕ}
    (u c : Fin n → ℝ) (x y : W n) : ℝ :=
  (∏ i, (c i)⁻¹) * (levelWeight a u y / levelWeight a u x) *
    KilledDiscrete.killedMass a step x.val y.val

private theorem killedMass_levelGauge {a b : Rates} {u c : ℝ} (step : DiscreteStep)
    (hs : ∀ x y : ℕ, KilledDiscrete.mass b step x y =
      c⁻¹ * (segmentProduct (fun k => (a.atSite k)⁻¹) u 0 y /
        segmentProduct (fun k => (a.atSite k)⁻¹) u 0 x) * KilledDiscrete.mass a step x y)
    {m : ℕ} (x y : W m) :
    KilledDiscrete.killedMass b step x.val y.val =
      (c⁻¹) ^ m * (levelRowGauge a u y / levelRowGauge a u x) *
        KilledDiscrete.killedMass a step x.val y.val := by
  unfold KilledDiscrete.killedMass
  split_ifs
  · simp only [KilledDiscrete.independentMass, hs, levelRowGauge,
      Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [mul_zero]

/-- Remove the ordinary harmonic weights from the already checked
reference two-level link. This gives the common input of (95). -/
theorem discreteTwoLevelLink_unnormalized (b : Rates) (step : DiscreteStep)
    (h : DiscreteTwoLevelLink b step) {n : ℕ} (y y' : W (n + 1)) (x' : W n) :
    HasSum (fun x : W n => weightedLink b y x * KilledDiscrete.killedMass b step x.val x'.val *
      discreteUpperMass b step x x' y y')
        (KilledDiscrete.killedMass b step y.val y'.val * weightedLink b y' x') := by
  let c := rowH b (n + 1) y / rowH b n x'
  have hsum := (h n y y' x').mul_left c
  have hterm (x : W n) : c * (rowLink b y x * discreteRowKernel b step x x' *
      discreteUpperMass b step x x' y y') =
      weightedLink b y x * KilledDiscrete.killedMass b step x.val x'.val *
        discreteUpperMass b step x x' y y' := by
    dsimp [c, rowLink, discreteRowKernel]
    field_simp [rowH_ne_zero b x', rowH_ne_zero b x, rowH_ne_zero b y]
  have hvalue : c * (discreteRowKernel b step y y' * rowLink b y' x') =
      KilledDiscrete.killedMass b step y.val y'.val * weightedLink b y' x' := by
    dsimp [c, rowLink, discreteRowKernel]
    field_simp [rowH_ne_zero b x', rowH_ne_zero b y', rowH_ne_zero b y]
  simpa only [hterm, hvalue] using hsum

/-- Proposition 6.14, equation (95) for the elementary discrete coupling.
The shape of a jump, the strict geometric nonintersection test and the
conditional upper update all come from the checked reference coupling. -/
theorem levelDiscrete_twoLevel_hasSum {a b : Rates} (step : DiscreteStep)
    {n : ℕ} {u c : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 < c i)
    {scale : ℝ} (hscale : 0 < scale)
    (hb : ∀ k, b.atSite k = scale * (a.atSite k + u (Fin.last n)))
    (hscalar : ∀ x y : ℕ, KilledDiscrete.mass b step x y =
      (c (Fin.last n))⁻¹ *
        (segmentProduct (fun k => (a.atSite k)⁻¹) (u (Fin.last n)) 0 y /
          segmentProduct (fun k => (a.atSite k)⁻¹) (u (Fin.last n)) 0 x) * KilledDiscrete.mass a step x y)
    (href : DiscreteTwoLevelLink b step) (y y' : W (n + 1)) (x' : W n) :
    HasSum (fun x : W n => levelGibbsLink a u y x *
      levelDiscreteRow a step (u ∘ Fin.castSucc) (c ∘ Fin.castSucc) x x' *
      discreteUpperMass b step x x' y y')
        (levelDiscreteRow a step u c y y' * levelGibbsLink a u y' x') := by
  let v := u (Fin.last n)
  let cv := c (Fin.last n)
  let g {m : ℕ} (z : W m) := levelRowGauge a v z
  let p : ℝ := ∏ i : Fin n, (c i.castSucc)⁻¹
  let U (z : W (n + 1)) := levelWeight a u z
  let L (z : W n) := levelWeight a (u ∘ Fin.castSucc) z
  let coefficient := scale ^ n * cv ^ n * p * (g y / g x') * (L x' / U y)
  have hkv {m : ℕ} (x z : W m) : KilledDiscrete.killedMass b step x.val z.val =
      (cv⁻¹) ^ m * (g z / g x) * KilledDiscrete.killedMass a step x.val z.val :=
    killedMass_levelGauge step hscalar x z
  have hlink (z : W (n + 1)) (x : W n) : levelGibbsLink a u z x =
      scale ^ n * (g z / g x) * weightedLink b z x * (L x / U z) :=
    levelGibbsLink_eq_weightedLink hu hscale hb z x
  have hLower (x z : W n) : levelDiscreteRow a step (u ∘ Fin.castSucc) (c ∘ Fin.castSucc) x z =
      p * (L z / L x) * KilledDiscrete.killedMass a step x.val z.val := rfl
  have hUpper (x z : W (n + 1)) : levelDiscreteRow a step u c x z =
      p * cv⁻¹ * (U z / U x) * KilledDiscrete.killedMass a step x.val z.val := by
    unfold levelDiscreteRow
    rw [Fin.prod_univ_castSucc]
  have hg {m : ℕ} (z : W m) : g z ≠ 0 := (levelRowGauge_pos a (hu (Fin.last n)) z).ne'
  have hU (z : W (n + 1)) : U z ≠ 0 := (levelWeight_pos a hu z).ne'
  have hL (z : W n) : L z ≠ 0 := (levelWeight_pos a (fun i => hu i.castSucc) z).ne'
  have hcv : cv ≠ 0 := (hc (Fin.last n)).ne'
  have hsum := (discreteTwoLevelLink_unnormalized b step href y y' x').mul_left coefficient
  have hterm (x : W n) : coefficient * (weightedLink b y x *
      KilledDiscrete.killedMass b step x.val x'.val * discreteUpperMass b step x x' y y') =
      levelGibbsLink a u y x * levelDiscreteRow a step (u ∘ Fin.castSucc) (c ∘ Fin.castSucc) x x' *
        discreteUpperMass b step x x' y y' := by
    rw [hkv, hlink, hLower]
    dsimp only [coefficient]
    rw [inv_pow]
    field_simp [hg x, hg x', hU y, hL x, pow_ne_zero n hcv]
  have hval : coefficient * (KilledDiscrete.killedMass b step y.val y'.val * weightedLink b y' x') =
      levelDiscreteRow a step u c y y' * levelGibbsLink a u y' x' := by
    rw [hkv, hUpper, hlink, pow_succ, inv_pow]
    dsimp only [coefficient]
    field_simp [hg y, hg y', hg x', hU y, hU y', hcv, pow_ne_zero n hcv]
  simpa only [hterm, hval] using hsum

end InhomogeneousModels
