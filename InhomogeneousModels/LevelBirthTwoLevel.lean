module

public import InhomogeneousModels.LevelBirthRow
public import InhomogeneousModels.LevelBirthGeneratorGibbs
public import DetStructures.Multilevel.TwoLevelGenerator

/-! Proposition 6.14 in continuous time. Only the lower generator is
tilted in the pair process. The upper clocks keep the physical rates of
the newly adjoined level. -/
@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

open LevelBirthGenerator (upperTransport upperClock localTiltedPairGenerator)

private theorem delta_eq_detDelta {α : Type*} (x y : α) (d : DecidableEq α) :
    @delta α ℝ d _ _ x y = DetStructures.delta x y := by
  by_cases h : x = y <;> simp [DetStructures.delta, delta, h]

private theorem birthKilledGenerator_eq_raw (b : Rates) {n : ℕ} (x x' : W n) :
    birthKilledGenerator b x x' = ∑ i : Fin n, b.atSite (x.val i) *
      ((delta (DetStructures.KM.rowJump x.val i) x'.val : ℝ) - delta x.val x'.val) := by
  unfold birthKilledGenerator
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : StrictMono (DetStructures.KM.rowJump x.val i)
  · rw [ite_eq_left hi]
  · have hne : DetStructures.KM.rowJump x.val i ≠ x'.val :=
      fun h => hi (h ▸ x'.property)
    simp only [hi, ite_false, delta, hne]

/-- The raw reference generator has the same transport and blocked top
clocks as the tilted pair, with the reference killed lower clock sum. -/
theorem birthPairGenerator_eq_coupled (b : Rates) {n : ℕ}
    (x x' : W n) (y y' : W (n + 1)) (hfinal : Interlaces x'.val y'.val) :
    birthPairGenerator b x x' y y' =
      localTiltedPairGenerator (birthKilledGenerator b) b x x' y y' := by
  let q : DetStructures.TwoDynamics.Raw n := (x.val,y.val)
  let r : DetStructures.TwoDynamics.Raw n := (x'.val,y'.val)
  have hr : DetStructures.TwoDynamics.Legal r := ⟨x'.property,y'.property,hfinal⟩
  have he (p : DetStructures.TwoDynamics.Raw n) :
      (if DetStructures.TwoDynamics.Legal p then (delta p r : ℝ) else 0) = delta p r := by
    by_cases hp : DetStructures.TwoDynamics.Legal p
    · rw [ite_eq_left hp]
    · have hne : p ≠ r := fun h => hp (h ▸ hr)
      simp only [hp, ite_false, delta, hne]
  unfold birthPairGenerator
  change (∑ j, b.atSite (y.val j) *
      ((if DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.upperBirth q j) then
        (delta (DetStructures.TwoDynamics.upperBirth q j) r : ℝ) else 0) - delta q r)) +
    ∑ i, b.atSite (x.val i) *
      ((if DetStructures.TwoDynamics.Legal (DetStructures.TwoDynamics.lowerBirth q i) then
        (delta (DetStructures.TwoDynamics.lowerBirth q i) r : ℝ) else 0) - delta q r) = _
  simp_rw [he]
  have h := DetStructures.Multilevel.twoClockGenerator_coupled b.toDetEnvironment n q r
  rw [Fintype.sum_sum_type] at h
  simp only [DetStructures.TwoDynamics.rate, DetStructures.TwoDynamics.move, Sum.elim_inl,
    Sum.elim_inr] at h
  change _ = localTiltedPairGenerator (birthKilledGenerator b) b x x' y y'
  unfold localTiltedPairGenerator upperTransport upperClock
  rw [birthKilledGenerator_eq_raw]
  have hδ : (delta x.val x'.val : ℝ) * ∑ j : Fin (n + 1), b.atSite (y.val j) *
      ((delta (DetStructures.TwoDynamics.upperBirth q j).2 y'.val : ℝ) - delta y.val y'.val) =
      if x = x' then ∑ j : Fin (n + 1), b.atSite (y.val j) *
        ((delta (DetStructures.TwoDynamics.upperBirth q j).2 y'.val : ℝ) - delta y.val y'.val)
        else 0 := by
    by_cases hx : x = x'
    · subst x'
      simp [delta]
    · have hv : x.val ≠ x'.val := fun hh => hx (Subtype.ext hh)
      simp [delta, hx, hv]
  rw [← hδ]
  simpa only [delta_eq_detDelta, q, r, Rates.toDetEnvironment] using h

private theorem link_delta_hasSum (a : Rates) {n : ℕ} (u : Fin (n + 1) → ℝ)
    (y y' : W (n + 1)) (x' : W n) :
    HasSum (fun x : W n => levelGibbsLink a u y x *
      delta (x.val, y.val) (x'.val, y'.val))
      ((delta y.val y'.val : ℝ) * levelGibbsLink a u y' x') := by
  by_cases h : y = y'
  · subst y'
    have he (x : W n) :
        levelGibbsLink a u y x * (delta (x.val, y.val) (x'.val, y.val) : ℝ) =
          if x = x' then levelGibbsLink a u y x' else 0 := by
      by_cases hx : x = x'
      · subst x'
        simp [delta]
      · have hv : x.val ≠ x'.val := fun hh => hx (Subtype.ext hh)
        simp [delta, hx, hv]
    rw [show (delta y.val y.val : ℝ) = 1 by simp [delta], one_mul]
    exact (hasSum_ite_eq x' (levelGibbsLink a u y x')).congr_fun he
  · have hv : y.val ≠ y'.val := fun hh => h (Subtype.ext hh)
    rw [show (delta y.val y'.val : ℝ) = 0 by simp [delta,hv], zero_mul]
    exact hasSum_zero.congr_fun fun x => by simp [delta,hv]

/-- Equation (95), in the infinitesimal form used for the birth process. The
reference pair identity and the single-row Doob shift determine the change
of density, including its diagonal correction. -/
theorem levelBirth_twoLevelGenerator_hasSum (a : Rates) {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (y y' : W (n + 1)) (x' : W n)
    (hfinal : Interlaces x'.val y'.val) :
    HasSum (fun x : W n => levelGibbsLink a u y x *
      localTiltedPairGenerator (levelBirthGenerator a (u ∘ Fin.castSucc))
        (tiltedRates .pureBirth a (u (Fin.last n)) (hu (Fin.last n))) x x' y y')
      (levelBirthGenerator a u y y' * levelGibbsLink a u y' x') := by
  let v := u (Fin.last n)
  let hv : 0 ≤ v := hu (Fin.last n)
  let b := tiltedRates .pureBirth a v hv
  let g {m : ℕ} (z : W m) := levelRowGauge a v z
  let L (z : W n) := levelWeight a (u ∘ Fin.castSucc) z
  let U (z : W (n + 1)) := levelWeight a u z
  let s := ∑ i : Fin n, u i.castSucc
  let d := (n : ℝ) * v - s
  let c := g y / g x' * (L x' / U y)
  have hs : ∑ i, u i = s + v := by rw [Fin.sum_univ_castSucc]
  have hg {m : ℕ} (z : W m) : g z ≠ 0 := (levelRowGauge_pos a hv z).ne'
  have hL (z : W n) : L z ≠ 0 := (levelWeight_pos a (fun i => hu i.castSucc) z).ne'
  have hU (z : W (n + 1)) : U z ≠ 0 := (levelWeight_pos a hu z).ne'
  have hlink (z : W (n + 1)) (x : W n) :
      levelGibbsLink a u z x = (g z / g x) * weightedLink b z x * (L x / U z) := by
    have hb (k : ℕ) : b.atSite k = 1 * (a.atSite k + v) := by
      simp [b, tiltedRates_atSite, LevelTiltKind.rate]
    simpa only [one_pow, one_mul] using levelGibbsLink_eq_weightedLink hu one_pos hb z x
  have hlower (x z : W n) : levelBirthGenerator a (u ∘ Fin.castSucc) x z =
      (L z / L x) * birthKilledGenerator a x z - s * delta x.val z.val := rfl
  have hupper (y z : W (n + 1)) : levelBirthGenerator a u y z =
      (U z / U y) * birthKilledGenerator a y z - (s + v) * delta y.val z.val := by
    unfold levelBirthGenerator
    rw [hs]
  have href {m : ℕ} (x z : W m) : birthKilledGenerator b x z =
      (g z / g x) * birthKilledGenerator a x z - ((m : ℝ) * v) * delta x.val z.val :=
    birthKilledGenerator_tilt a hv x z
  have htilt (x : W n) :
      localTiltedPairGenerator (levelBirthGenerator a (u ∘ Fin.castSucc)) b x x' y y' =
        (L x' / L x * (g x / g x')) * birthPairGenerator b x x' y y' +
          d * delta (x.val, y.val) (x'.val, y'.val) := by
    rw [birthPairGenerator_eq_coupled b x x' y y' hfinal]
    unfold localTiltedPairGenerator
    rw [hlower, href]
    by_cases hx : x = x'
    · subst x
      simp [upperTransport, DetStructures.Multilevel.liftUpper_self, div_self (hL x'),
        div_self (hg x'), delta]
      dsimp only [d]
      split_ifs <;> ring
    · have hvx : x.val ≠ x'.val := fun hh => hx (Subtype.ext hh)
      simp [hx, delta, hvx]
      field_simp [hg x, hg x', hL x]
  have ht (x : W n) :
      levelGibbsLink a u y x *
        localTiltedPairGenerator (levelBirthGenerator a (u ∘ Fin.castSucc)) b x x' y y' =
      c * (weightedLink b y x * birthPairGenerator b x x' y y') +
        d * (levelGibbsLink a u y x * delta (x.val, y.val) (x'.val, y'.val)) := by
    rw [htilt x, hlink y x]
    dsimp only [c]
    field_simp [hg x, hg x', hU y, hL x]
  have hsum := ((birth_reference_link_hasSum b y y' x' hfinal).mul_left c).add
    ((link_delta_hasSum a u y y' x').mul_left d)
  simp_rw [← ht] at hsum
  convert hsum using 1
  rw [href, hupper, hlink y' x']
  by_cases hy : y = y'
  · subst y'
    simp only [delta, ite_true, mul_one, div_self (hU y), div_self (hg y), one_mul]
    dsimp only [d, c]
    push_cast
    ring
  · have hvy : y.val ≠ y'.val := fun hh => hy (Subtype.ext hh)
    simp only [delta, hvy, ite_false, mul_zero, zero_mul, add_zero, sub_zero]
    dsimp only [c]
    field_simp [hg y, hg x', hU y, hU y']

end InhomogeneousModels
