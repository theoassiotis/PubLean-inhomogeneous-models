module

public import InhomogeneousModels.LevelGibbsFibre
public import InhomogeneousModels.LevelDiscreteArrayNormalization

/-! The fixed-top fibre induction for the literal level-dependent discrete
array update. The sole model-specific input is the adjacent-row identity
(95), together with the actual one-row scalar identification. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set
open scoped BigOperators
namespace InhomogeneousModels

/-- One-step fixed-top Gibbs evolution, from exact adjacent-row intertwinings.
The array transition is the literal product with environment b at each level. -/
theorem level_discrete_gibbs_fibre_step_hasSum (a : Rates) (b : ℕ → Rates)
    (step : DiscreteStep) (hs : LevelDiscreteArray.Admissible b step)
    (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k)
    (U : (n : ℕ) → W n → W n → ℝ)
    (hbase : ∀ x y : Array 1, LevelDiscreteArray.mass b step x y = U 1 (topRow x) (topRow y))
    (hlink : ∀ (n : ℕ) (y y' : W (n + 1 + 1)) (x' : W (n + 1)),
      HasSum (fun x : W (n + 1) => levelGibbsLink a (fun i => u i.val) y x *
        U (n + 1) x x' * discreteUpperMass (b (n + 1)) step x x' y y')
        (U (n + 1 + 1) y y' * levelGibbsLink a (fun i => u i.val) y' x'))
    {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => levelGibbsFibre a (fun i => u i.val) y q * LevelDiscreteArray.mass b step q z)
      (U (n + 1) y (topRow z) * levelGibbsFibre a (fun i => u i.val) (topRow z) z) := by
  induction n with
  | zero =>
    simp only [levelGibbsFibre_one]
    have h₁ (q : Array 1) : delta (oneRowArray y) q * LevelDiscreteArray.mass b step q z =
        if q = oneRowArray y then LevelDiscreteArray.mass b step (oneRowArray y) z else 0 := by
      by_cases hq : q = oneRowArray y
      · subst q; simp [delta]
      · simp [delta, hq, Ne.symm hq]
    simp_rw [h₁, delta, ite_eq_left (topRow_injective_one (topRow_oneRowArray (topRow z)))]
    rw [mul_one, ← topRow_oneRowArray y, ← hbase]
    exact hasSum_ite_eq _ _
  | succ n ih =>
    let z₀ := arrayPrefix z
    let y' := topRow z
    let x' := topRow z₀
    let f (q : Array (n + 1 + 1)) := levelGibbsFibre a (fun i => u i.val) y q * LevelDiscreteArray.mass b step q z
    let g (q : Array (n + 1)) :=
      levelGibbsLink a (fun i => u i.val) y (topRow q) * (levelGibbsFibre a (fun i => u i.val) (topRow q) q * LevelDiscreteArray.mass b step q z₀) *
        discreteUpperMass (b (n + 1)) step (topRow q) x' y y'
    let e := arrayTopFibreEquiv y
    have hf : Summable f := by
      apply (levelGibbsFibre_hasSum_one a (fun i => hu i.val) y).summable.of_nonneg_of_le
      · intro q
        exact mul_nonneg (levelGibbsFibre_nonneg a (fun i => hu i.val) y q) (LevelDiscreteArray.rawMass_nonneg b step hs q.val z.val)
      · intro q
        exact mul_le_of_le_one_right (levelGibbsFibre_nonneg a (fun i => hu i.val) y q) (DetStructures.countingProbability_le_one (LevelDiscreteArray.countingProbability b step hs q) z)
    have hfg (q : {q : Array (n + 1) // Interlaces (topRow q).val y.val}) : f (e q).val = g q.val := by
      change f (arraySnoc q.val y q.property) = _
      have htop := topRow_arraySnoc q.val y q.property
      simp only [f, g, z₀, x', y', LevelDiscreteArray.mass_snoc b step (arraySnoc q.val y q.property) z,
        arrayPrefix_arraySnoc, htop]
      have hG : levelGibbsFibre a (fun i => u i.val) y (arraySnoc q.val y q.property) =
          levelGibbsLink a (fun i => u i.val) y (topRow q.val) * levelGibbsFibre a (fun i => u i.val) (topRow q.val) q.val := by
        calc
          _ = levelGibbsFibre a (fun i => u i.val) (topRow (arraySnoc q.val y q.property)) (arraySnoc q.val y q.property) :=
            congrArg (fun v => levelGibbsFibre a (fun i => u i.val) v (arraySnoc q.val y q.property)) htop.symm
          _ = _ := by
            rw [levelGibbsFibre_succ, arrayPrefix_arraySnoc, htop]
            simp only [Function.comp_def, Fin.val_castSucc]
      rw [hG]
      ring
    have hfzero (q : Array (n + 1 + 1)) (hq : topRow q ≠ y) : f q = 0 := by
      simp [f, levelGibbsFibre_support a (fun i => u i.val) y q hq]
    have hgzero (q : Array (n + 1)) (hq : ¬ Interlaces (topRow q).val y.val) : g q = 0 := by
      simp [g, levelGibbsLink_support a (fun i => u i.val) y (topRow q) hq]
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
          levelGibbsLink a (fun i => u i.val) y x * (U _ x x' * levelGibbsFibre a (fun i => u i.val) x' z₀) *
            discreteUpperMass (b (n + 1)) step x x' y y' := by
      have hfun : (fun q : {q : Array (n + 1) // topRow q = x} => g q.val) =
          fun q => levelGibbsLink a (fun i => u i.val) y x *
            (levelGibbsFibre a (fun i => u i.val) x q.val * LevelDiscreteArray.mass b step q.val z₀) *
            discreteUpperMass (b (n + 1)) step x x' y y' := by
        funext q
        simp only [g, q.property]
      rw [hfun, tsum_mul_right, tsum_mul_left]
      have hsubset : Function.support (fun q => levelGibbsFibre a (fun i => u i.val) x q * LevelDiscreteArray.mass b step q z₀) ⊆
          {q | topRow q = x} := by
        intro q hq
        by_contra hn
        apply hq
        change levelGibbsFibre a (fun i => u i.val) x q * LevelDiscreteArray.mass b step q z₀ = 0
        rw [levelGibbsFibre_support a (fun i => u i.val) x q hn, zero_mul]
      have heq : (∑' q : {q : Array (n + 1) // topRow q = x},
          levelGibbsFibre a (fun i => u i.val) x q.val * LevelDiscreteArray.mass b step q.val z₀) =
          U _ x x' * levelGibbsFibre a (fun i => u i.val) x' z₀ :=
        (tsum_subtype_eq_of_support_subset hsubset).trans (ih x z₀).tsum_eq
      rw [heq]
    have hgroup :
        (∑' q : Array (n + 1), g q) =
          ∑' x : W (n + 1), levelGibbsLink a (fun i => u i.val) y x *
            (U _ x x' * levelGibbsFibre a (fun i => u i.val) x' z₀) *
            discreteUpperMass (b (n + 1)) step x x' y y' := by
      let split := Equiv.sigmaFiberEquiv (@topRow n)
      rw [← split.tsum_eq g]
      exact (split.summable_iff.mpr hgs).tsum_sigma.trans (tsum_congr heach)
    apply hf.hasSum_iff.mpr
    rw [hsums, hgroup]
    simp_rw [show ∀ x : W (n + 1), levelGibbsLink a (fun i => u i.val) y x *
        (U _ x x' * levelGibbsFibre a (fun i => u i.val) x' z₀) *
        discreteUpperMass (b (n + 1)) step x x' y y' =
        (levelGibbsLink a (fun i => u i.val) y x * U _ x x' *
          discreteUpperMass (b (n + 1)) step x x' y y') * levelGibbsFibre a (fun i => u i.val) x' z₀ from fun _ => by ring]
    rw [tsum_mul_right, (hlink n y y' x').tsum_eq, levelGibbsFibre_succ]
    simp only [Function.comp_def, Fin.val_castSucc]
    ring

end InhomogeneousModels
