module

public import KM.FiniteAlternatingEnsemble

   
                                             

                                                                            
                                                                          
                                                                           
                                                                         
                     
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators ENNReal
namespace KM.FiniteGibbsCorrelations
open FiniteAlternatingEnsemble DetStructures.EynardMehta

instance finiteOriginalTower_fintype (B : ℕ) : (n : ℕ) → Fintype (FiniteOriginalTower B n)
  | 0 => inferInstanceAs (Fintype (FiniteRow 1 B))
  | n + 1 => by
    letI := finiteOriginalTower_fintype B n
    exact inferInstanceAs (Fintype ((FiniteOriginalTower B n × FiniteRow (n + 1) B) × FiniteRow (n + 2) B))

theorem pad_injective {B Q m r : ℕ} (hm : m ≤ r) (hq : r - m ≤ Q) :
    Function.Injective (pad (B := B) hm hq) := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hh := congrArg (fun z : FiniteRow r (B + Q) => (z.val (Fin.castLE hm i)).val) h
  simpa only [pad_real, Fin.val_castAdd] using hh

theorem castChain_injective {a b M : ℕ} (h : a = b) :
    Function.Injective (@castChain a b M h) := by subst b; exact Function.injective_id

@[simp] theorem castChain_symm_apply {a b M : ℕ} (h : a = b) (p : VirtualChain M a) :
    castChain h.symm (castChain h p) = p := by subst b; rfl

@[simp] theorem castChain_apply_symm {a b M : ℕ} (h : a = b) (p : VirtualChain M b) :
    castChain h (castChain h.symm p) = p := by subst b; rfl

/-- Each finite physical tower has a unique augmented encoding. -/
theorem encodeOriginal_injective (B Q n : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    Function.Injective (encodeOriginal B Q n hQ) := by
  induction n with
  | zero =>
    intro x y h
    apply pad_injective (Q := Q) (r := 1) (by omega) (by omega)
    exact congrArg Prod.snd h
  | succ n ih =>
    rintro ⟨⟨p, y⟩, z⟩ ⟨⟨p', y'⟩, z'⟩ he
    rw [encodeOriginal, encodeOriginal] at he
    have hh := castChain_injective _ he
    apply Prod.ext
    · apply Prod.ext
      · apply ih (by omega)
        exact congrArg (fun a => a.1.1) hh
      · apply pad_injective (Q := Q) (r := 2 * n + 1 + 1) (by omega) (by omega)
        exact congrArg (fun a => a.1.2) hh
    · apply pad_injective (Q := Q) (r := 2 * n + 1 + 1 + 1) (by omega) (by omega)
      exact congrArg Prod.snd hh

theorem encodeDual_injective (B Q n : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    Function.Injective (encodeDual B Q n hQ) := by
  rintro ⟨p, y⟩ ⟨p', y'⟩ he
  rw [encodeDual, encodeDual] at he
  have hh := castChain_injective _ he
  apply Prod.ext
  · apply encodeOriginal_injective B Q n (by omega)
    exact congrArg Prod.fst hh
  · apply pad_injective (Q := Q) (r := 2 * n + 1 + 1) (by omega) (by omega)
    exact congrArg Prod.snd hh

private theorem same_target_general {B Q r m q : ℕ} (hr : r = m + q)
    (hq : q + 1 ≤ Q) (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow (r + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (sameInjection B Q q)
      (pad (show m ≤ r by omega) (show r - m ≤ Q by omega) x) y ≠ 0) :
    ∃ z : FiniteRow m B, y = pad (show m ≤ r + 1 by omega) (show r + 1 - m ≤ Q by omega) z := by
  subst r
  exact same_virtualTransition_target_padded hq A x y hn

private theorem up_target_general {B Q r m q : ℕ} (hr : r = m + q)
    (hq : q ≤ Q) (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow (r + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (upInjection B Q q)
      (pad (show m ≤ r by omega) (show r - m ≤ Q by omega) x) y ≠ 0) :
    ∃ z : FiniteRow (m + 1) B, y = pad (show m + 1 ≤ r + 1 by omega)
      (show (r + 1) - (m + 1) ≤ Q by omega) z := by
  subst r
  exact up_virtualTransition_target_padded hq A x y hn
/-- Every augmented chain with nonzero transfer weight is the encoding of
an actual physical finite-window tower. Together with injectivity this gives
the required support bijection, without assuming a desired law. -/
theorem encodeOriginal_surjective_on_weight (R : Rates) (B Q n : ℕ)
    (hQ : 2 * n + 1 ≤ Q) (a : VirtualChain (B + Q) (2 * n + 1))
    (ha : chainWeight (phi R B Q) (injection B Q) (2 * n + 1) a ≠ 0) :
    ∃ p : FiniteOriginalTower B n, encodeOriginal B Q n hQ p = a := by
  induction n with
  | zero =>
    have hp := chainWeight_padded R B Q 1 hQ a ha
    obtain ⟨x, hx⟩ := paddedChain_top_real_count (L := 0) hQ a hp
    refine ⟨x, ?_⟩
    apply Prod.ext
    · exact @Subsingleton.elim Unit inferInstance _ _
    · exact hx.symm
  | succ n ih =>
    let hc : ((2 * n + 1) + 1) + 1 = 2 * (n + 1) + 1 := by omega
    generalize he : castChain hc.symm a = a'
    rcases a' with ⟨⟨u, v⟩, w⟩
    have hn : chainWeight (phi R B Q) (injection B Q) (((2 * n + 1) + 1) + 1) ((u, v), w) ≠ 0 := by
      rw [← he, chainWeight_castChain]
      exact ha
    change (chainWeight (phi R B Q) (injection B Q) (2 * n + 1) u *
      virtualTransition (phi R B Q (2 * n + 1)) (injection B Q (2 * n + 1))
        (chainTop (B + Q) (2 * n + 1) u) v) *
      virtualTransition (phi R B Q ((2 * n + 1) + 1)) (injection B Q ((2 * n + 1) + 1)) v w ≠ 0 at hn
    have hu := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
    have huv := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
    have hvw := (mul_ne_zero_iff.mp hn).2
    obtain ⟨p, hp⟩ := ih (by omega) u hu
    subst u
    rw [encodeOriginal_top, phi_same, injection_same] at huv
    obtain ⟨y, hy⟩ := same_target_general
      (show 2 * n + 1 = (n + 1) + n by omega) (by omega) (sameReal R B)
      (finiteOriginalTop B n p) v huv
    subst v
    have hf : phi R B Q (2 * n + 1 + 1) = paddedTransfer (upReal R B) := by
      simpa only [show 2 * n + 1 + 1 = 2 * n + 2 by omega] using phi_up R B Q n
    have hv : injection B Q (2 * n + 1 + 1) = upInjection B Q (n + 1) := by
      simpa only [show 2 * n + 1 + 1 = 2 * n + 2 by omega] using injection_up B Q n
    rw [hf, hv] at hvw
    obtain ⟨z, hz⟩ := up_target_general
      (show 2 * n + 1 + 1 = (n + 1) + (n + 1) by omega) (by omega) (upReal R B) y w hvw
    subst w
    refine ⟨((p, y), z), ?_⟩
    apply castChain_injective hc.symm
    rw [encodeOriginal, castChain_symm_apply]
    exact he.symm

theorem encodeDual_surjective_on_weight (R : Rates) (B Q n : ℕ)
    (hQ : 2 * n + 2 ≤ Q) (a : VirtualChain (B + Q) (2 * n + 2))
    (ha : chainWeight (phi R B Q) (injection B Q) (2 * n + 2) a ≠ 0) :
    ∃ p : FiniteDualTower B n, encodeDual B Q n hQ p = a := by
  let hc : (2 * n + 1) + 1 = 2 * n + 2 := by omega
  generalize he : castChain hc.symm a = a'
  rcases a' with ⟨u, v⟩
  have hn : chainWeight (phi R B Q) (injection B Q) ((2 * n + 1) + 1) (u, v) ≠ 0 := by
    rw [← he, chainWeight_castChain]
    exact ha
  change chainWeight (phi R B Q) (injection B Q) (2 * n + 1) u *
    virtualTransition (phi R B Q (2 * n + 1)) (injection B Q (2 * n + 1))
      (chainTop (B + Q) (2 * n + 1) u) v ≠ 0 at hn
  obtain ⟨p, hp⟩ := encodeOriginal_surjective_on_weight R B Q n (by omega) u (mul_ne_zero_iff.mp hn).1
  have huv := (mul_ne_zero_iff.mp hn).2
  subst u
  rw [encodeOriginal_top, phi_same, injection_same] at huv
  obtain ⟨y, hy⟩ := same_target_general (show 2 * n + 1 = (n + 1) + n by omega)
    (by omega) (sameReal R B) (finiteOriginalTop B n p) v huv
  subst v
  refine ⟨(p, y), ?_⟩
  apply castChain_injective hc.symm
  rw [encodeDual, castChain_symm_apply]
  exact he.symm


theorem realChamber_injective (R : Rates) (hL : R.lattice = .halfLine) (m B : ℕ) :
    Function.Injective (@realChamber R hL m B) := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hh := congrArg (fun z : Chamber R.lattice m => (z.val i).val) h
  change ((x.val i).val : ℤ) = ((y.val i).val : ℤ) at hh
  exact_mod_cast hh

theorem sourceOriginalTower_injective (R : Rates) (hL : R.lattice = .halfLine) (B n : ℕ) :
    Function.Injective (sourceOriginalTower R hL B n) := by
  induction n with
  | zero => exact realChamber_injective R hL 1 B
  | succ n ih =>
    rintro ⟨⟨p, y⟩, z⟩ ⟨⟨p', y'⟩, z'⟩ he
    apply Prod.ext
    · apply Prod.ext
      · exact ih (congrArg (fun a => a.1.1) he)
      · exact realChamber_injective R hL _ B (congrArg (fun a => a.1.2) he)
    · exact realChamber_injective R hL _ B (congrArg Prod.snd he)

theorem sourceDualTower_injective (R : Rates) (hL : R.lattice = .halfLine) (B n : ℕ) :
    Function.Injective (sourceDualTower R hL B n) := by
  rintro ⟨p, y⟩ ⟨p', y'⟩ he
  exact Prod.ext (sourceOriginalTower_injective R hL B n (congrArg Prod.fst he))
    (realChamber_injective R hL _ B (congrArg Prod.snd he))

def originalStateMap (E : BoundedPaths.Environment) (B n : ℕ) (p : FiniteOriginalTower B n) :
    State (2 * n + 1) :=
  GibbsState.originalState E.rates E.halfLine n (sourceOriginalTower E.rates E.halfLine B n p)

def dualStateMap (E : BoundedPaths.Environment) (B n : ℕ) (p : FiniteDualTower B n) :
    State (2 * n + 2) :=
  GibbsState.dualState E.rates E.halfLine n (sourceDualTower E.rates E.halfLine B n p)

theorem originalStateMap_injective (E : BoundedPaths.Environment) (B n : ℕ) :
    Function.Injective (originalStateMap E B n) :=
  (GibbsState.originalState_injective E.rates E.halfLine n).comp
    (sourceOriginalTower_injective E.rates E.halfLine B n)

theorem dualStateMap_injective (E : BoundedPaths.Environment) (B n : ℕ) :
    Function.Injective (dualStateMap E B n) :=
  (GibbsState.dualState_injective E.rates E.halfLine n).comp
    (sourceDualTower_injective E.rates E.halfLine B n)

/-- Finite window consisting of actual strict physical rows with sites below B. -/
def originalWindow (E : BoundedPaths.Environment) (B n : ℕ) : Finset (State (2 * n + 1)) :=
  Finset.univ.image (originalStateMap E B n)

def dualWindow (E : BoundedPaths.Environment) (B n : ℕ) : Finset (State (2 * n + 2)) :=
  Finset.univ.image (dualStateMap E B n)

def originalMass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (B : ℕ)
    (p : FiniteOriginalTower B n) : ℝ := (CanonicalGibbsLaw.original E n t ht (originalStateMap E B n p)).toReal

def dualMass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (B : ℕ)
    (p : FiniteDualTower B n) : ℝ := (CanonicalGibbsLaw.dual E n t ht (dualStateMap E B n p)).toReal

def originalWindowMass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (B : ℕ) : ℝ :=
  ∑ p : FiniteOriginalTower B n, originalMass E n t ht B p

def dualWindowMass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (B : ℕ) : ℝ :=
  ∑ p : FiniteDualTower B n, dualMass E n t ht B p

private theorem pmf_image_toReal {α β : Type*} [Fintype α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq β] (μ : PMF β) (f : α → β) (hf : Function.Injective f) :
    (μ.toMeasure (Finset.univ.image f)).toReal = ∑ a : α, (μ (f a)).toReal := by
  rw [PMF.toMeasure_apply_finset, Finset.sum_image hf.injOn,
    ENNReal.toReal_sum (fun a _ => μ.apply_ne_top (f a))]

theorem originalWindowMass_eq_probability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) :
    originalWindowMass E n t ht B =
      ((CanonicalGibbsLaw.original E n t ht).toMeasure (originalWindow E B n)).toReal :=
  (pmf_image_toReal _ _ (originalStateMap_injective E B n)).symm

theorem dualWindowMass_eq_probability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) :
    dualWindowMass E n t ht B =
      ((CanonicalGibbsLaw.dual E n t ht).toMeasure (dualWindow E B n)).toReal :=
  (pmf_image_toReal _ _ (dualStateMap_injective E B n)).symm

private theorem moment_ratio_nonneg (E : BoundedPaths.Environment) (dual : Bool)
    {w : Measure ℝ} (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    (hc : IsCompact w.support) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (y : Chamber E.rates.lattice (n + 1)) :
    0 ≤ (PackedSpectralLaw.momentMatrix E dual w t
      (HalfLineChambers.toNatOrdered E.rates E.halfLine y).val).det /
        PackedPolynomial.scalar E.rates (n + 1) := by
  have hs := (PackedSpectralLaw.spectralRow_countingProbability E dual hw hc n t ht).1 y
  have hh : 0 < PackedSpectralLaw.harmonic E dual n y := by
    cases dual
    · exact (RecursiveHarmonic.positive E.positive E.halfLine n).1 y
    · exact (RecursiveHarmonic.positive E.positive E.halfLine n).2 y
  have hd := div_nonneg hs hh.le
  rw [PackedSpectralLaw.spectralRow] at hd
  convert hd using 1
  field_simp [hh.ne', PackedSpectralLaw.scalar_ne_zero E (n + 1)]

private theorem original_encoded_nonneg (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) :
    0 ≤ determinantWeight E.rates (originalTerminal E t B Q n) (encodeOriginal B Q n hQ p) /
      PackedPolynomial.scalar E.rates (n + 1) := by
  rw [determinantWeight, encodeOriginal_weight E.rates E.halfLine, encodeOriginal_terminal]
  have hm := moment_ratio_nonneg E false (BoundedSpectralMeasure.specification E)
    (BoundedSpectralMeasure.isCompact_support E) n t ht
    (realChamber E.rates E.halfLine (finiteOriginalTop B n p))
  simp only [realChamber, HalfLineChambers.toNatOrdered_sourceOrdered] at hm
  simpa only [mul_div_assoc] using mul_nonneg (GibbsDeterminantalDensity.originalRawWeight_nonneg E.positive n
    (sourceOriginalTower E.rates E.halfLine B n p)) hm

private theorem dual_encoded_nonneg (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    0 ≤ determinantWeight E.rates (dualTerminal E t B Q n) (encodeDual B Q n hQ p) /
      PackedPolynomial.scalar E.rates (n + 1) := by
  rw [determinantWeight, encodeDual_weight E.rates E.halfLine, encodeDual_terminal]
  have hm := moment_ratio_nonneg E true (BoundedSpectralMeasure.dual_specification E)
    (BoundedSpectralMeasure.isCompact_support_dualMeasure E) n t ht (realChamber E.rates E.halfLine p.2)
  simp only [realChamber, HalfLineChambers.toNatOrdered_sourceOrdered] at hm
  simpa only [mul_div_assoc] using mul_nonneg (GibbsDeterminantalDensity.dualRawWeight_nonneg E.positive n
    (sourceDualTower E.rates E.halfLine B n p)) hm

theorem original_encoded_mass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) :
    determinantWeight E.rates (originalTerminal E t B Q n) (encodeOriginal B Q n hQ p) /
      PackedPolynomial.scalar E.rates (n + 1) = originalMass E n t ht B p := by
  rw [originalMass, originalStateMap, encodedOriginal_canonical_mass E n t ht B Q hQ,
    ENNReal.toReal_ofReal (original_encoded_nonneg E n t ht B Q hQ p)]

theorem dual_encoded_mass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    determinantWeight E.rates (dualTerminal E t B Q n) (encodeDual B Q n hQ p) /
      PackedPolynomial.scalar E.rates (n + 1) = dualMass E n t ht B p := by
  rw [dualMass, dualStateMap, encodedDual_canonical_mass E n t ht B Q hQ,
    ENNReal.toReal_ofReal (dual_encoded_nonneg E n t ht B Q hQ p)]


private theorem original_partition_sum (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ)
    (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    (originalGram E t B Q n).det = ∑ p : FiniteOriginalTower B n,
      determinantWeight E.rates (originalTerminal E t B Q n) (encodeOriginal B Q n hQ p) := by
  rw [originalGram, ← virtual_chain_partition]
  symm
  apply Fintype.sum_of_injective (encodeOriginal B Q n hQ) (encodeOriginal_injective B Q n hQ)
  · intro a ha
    have hz : chainWeight (phi E.rates B Q) (injection B Q) (2 * n + 1) a = 0 := by
      by_contra hn
      exact ha (encodeOriginal_surjective_on_weight E.rates B Q n hQ a hn)
    rw [hz, zero_mul]
  · intro p
    rfl

private theorem dual_partition_sum (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ)
    (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    (dualGram E t B Q n).det = ∑ p : FiniteDualTower B n,
      determinantWeight E.rates (dualTerminal E t B Q n) (encodeDual B Q n hQ p) := by
  rw [dualGram, ← virtual_chain_partition]
  symm
  apply Fintype.sum_of_injective (encodeDual B Q n hQ) (encodeDual_injective B Q n hQ)
  · intro a ha
    have hz : chainWeight (phi E.rates B Q) (injection B Q) (2 * n + 2) a = 0 := by
      by_contra hn
      exact ha (encodeDual_surjective_on_weight E.rates B Q n hQ a hn)
    rw [hz, zero_mul]
  · intro p
    rfl

                                                                             
                                                   
theorem originalGram_det (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    (originalGram E t B Q n).det =
      PackedPolynomial.scalar E.rates (n + 1) * originalWindowMass E n t ht B := by
  rw [original_partition_sum E n t B Q hQ, originalWindowMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h := (div_eq_iff (PackedSpectralLaw.scalar_ne_zero E (n + 1))).mp
    (original_encoded_mass E n t ht B Q hQ p)
  exact h.trans (mul_comm _ _)

theorem dualGram_det (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    (dualGram E t B Q n).det =
      PackedPolynomial.scalar E.rates (n + 1) * dualWindowMass E n t ht B := by
  rw [dual_partition_sum E n t B Q hQ, dualWindowMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h := (div_eq_iff (PackedSpectralLaw.scalar_ne_zero E (n + 1))).mp
    (dual_encoded_mass E n t ht B Q hQ p)
  exact h.trans (mul_comm _ _)

theorem originalGram_ne_zero (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) (hB : 0 < originalWindowMass E n t ht B) :
    (originalGram E t B Q n).det ≠ 0 := by
  rw [originalGram_det E n t ht B Q hQ]
  exact mul_ne_zero (PackedSpectralLaw.scalar_ne_zero E (n + 1)) hB.ne'

theorem dualGram_ne_zero (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) (hB : 0 < dualWindowMass E n t ht B) :
    (dualGram E t B Q n).det ≠ 0 := by
  rw [dualGram_det E n t ht B Q hQ]
  exact mul_ne_zero (PackedSpectralLaw.scalar_ne_zero E (n + 1)) hB.ne'

/-- Actual canonical finite-window conditional density, on physical towers. -/
def originalConditionalDensity (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (B : ℕ) (p : FiniteOriginalTower B n) : ℝ :=
  originalMass E n t ht B p / originalWindowMass E n t ht B

def dualConditionalDensity (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (B : ℕ) (p : FiniteDualTower B n) : ℝ :=
  dualMass E n t ht B p / dualWindowMass E n t ht B

theorem originalEnsemble_encode (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) :
    originalEnsemble E t B Q n (encodeOriginal B Q n hQ p) = originalConditionalDensity E n t ht B p := by
  change determinantWeight E.rates (originalTerminal E t B Q n) (encodeOriginal B Q n hQ p) /
    (originalGram E t B Q n).det = _
  have h := (div_eq_iff (PackedSpectralLaw.scalar_ne_zero E (n + 1))).mp
    (original_encoded_mass E n t ht B Q hQ p)
  rw [h, originalGram_det E n t ht B Q hQ, originalConditionalDensity]
  simpa only [mul_comm] using mul_div_mul_right
    (originalMass E n t ht B p) (originalWindowMass E n t ht B) (PackedSpectralLaw.scalar_ne_zero E (n + 1))

theorem dualEnsemble_encode (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    dualEnsemble E t B Q n (encodeDual B Q n hQ p) = dualConditionalDensity E n t ht B p := by
  change determinantWeight E.rates (dualTerminal E t B Q n) (encodeDual B Q n hQ p) /
    (dualGram E t B Q n).det = _
  have h := (div_eq_iff (PackedSpectralLaw.scalar_ne_zero E (n + 1))).mp
    (dual_encoded_mass E n t ht B Q hQ p)
  rw [h, dualGram_det E n t ht B Q hQ, dualConditionalDensity]
  simpa only [mul_comm] using mul_div_mul_right
    (dualMass E n t ht B p) (dualWindowMass E n t ht B) (PackedSpectralLaw.scalar_ne_zero E (n + 1))

theorem originalConditional_countingProbability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (hB : 0 < originalWindowMass E n t ht B) :
    DetStructures.CountingProbability (originalConditionalDensity E n t ht B) := by
  refine ⟨fun p => div_nonneg ENNReal.toReal_nonneg hB.le, (hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype]
  simp only [originalConditionalDensity, ← Finset.sum_div]
  exact div_self hB.ne'

theorem dualConditional_countingProbability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (hB : 0 < dualWindowMass E n t ht B) :
    DetStructures.CountingProbability (dualConditionalDensity E n t ht B) := by
  refine ⟨fun p => div_nonneg ENNReal.toReal_nonneg hB.le, (hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype]
  simp only [dualConditionalDensity, ← Finset.sum_div]
  exact div_self hB.ne'


/-- Actual finite-square occupancy: only physical coordinates count; unused
zero padding is excluded by the `rowSize` bound. -/
def stateOccupied {d : ℕ} (a : State d) (z : ℕ × ℕ) : Prop :=
  z.1 < d ∧ ∃ i : Fin (rowSize z.1), entry a z.1 i.val = z.2

private theorem stateOccupied_stack {d : ℕ} (a : State d) (y : Fin (rowSize d) → ℕ)
    (z : ℕ × ℕ) : stateOccupied (GibbsState.stack a y) z ↔
      stateOccupied a z ∨ z.1 = d ∧ ∃ i, y i = z.2 := by
  rcases z with ⟨l, b⟩
  by_cases hl : l < d
  · have hne : l ≠ d := by omega
    simp only [stateOccupied, hl, hne, false_and, or_false]
    simp only [GibbsState.entry_stack_prefix a y hl]
    simp only [show l < d + 1 by omega, true_and]
  · by_cases he : l = d
    · subst l
      simp [stateOccupied, GibbsState.entry_stack_top, GibbsState.paddedRow_apply]
    · have hn : ¬ l < d + 1 := by omega
      simp [stateOccupied, hl, he, hn]

private theorem chamberRow_exists (R : Rates) (hL : R.lattice = .halfLine)
    {d m B : ℕ} (hm : rowSize d = m) (x : FiniteRow m B) (b : ℕ) :
    (∃ i, GibbsState.chamberRow hm (realChamber R hL x) i = b) ↔
      ∃ i : Fin m, (x.val i).val = b := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast hm i, ?_⟩
    simpa only [GibbsState.chamberRow, realChamber, HalfLineChambers.sourceOrdered_val,
      Int.toNat_natCast] using hi
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast hm.symm i, ?_⟩
    have he : Fin.cast hm (Fin.cast hm.symm i) = i := Fin.ext rfl
    simpa only [GibbsState.chamberRow, realChamber, HalfLineChambers.sourceOrdered_val,
      Int.toNat_natCast, he] using hi

def rowSites {m B : ℕ} (l : ℕ) (x : FiniteRow m B) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun i => (l, (x.val i).val)

def originalSites (B : ℕ) : (n : ℕ) → FiniteOriginalTower B n → Finset (ℕ × ℕ)
  | 0, x => rowSites 0 x
  | n + 1, p => (originalSites B n p.1.1 ∪ rowSites (2 * n + 1) p.1.2) ∪
      rowSites (2 * n + 2) p.2

def dualSites (B n : ℕ) (p : FiniteDualTower B n) : Finset (ℕ × ℕ) :=
  originalSites B n p.1 ∪ rowSites (2 * n + 1) p.2

private theorem mem_rowSites {m B : ℕ} (l : ℕ) (x : FiniteRow m B) (z : ℕ × ℕ) :
    z ∈ rowSites l x ↔ z.1 = l ∧ ∃ i, (x.val i).val = z.2 := by
  simp [rowSites, Prod.ext_iff, eq_comm]

theorem originalSites_stateOccupied (E : BoundedPaths.Environment) (B n : ℕ)
    (p : FiniteOriginalTower B n) (z : ℕ × ℕ) :
    z ∈ originalSites B n p ↔ stateOccupied (originalStateMap E B n p) z := by
  induction n with
  | zero =>
    simp only [originalSites, originalStateMap, sourceOriginalTower, GibbsState.originalState,
      stateOccupied_stack, mem_rowSites, chamberRow_exists]
    simp [stateOccupied]
  | succ n ih =>
    rcases p with ⟨⟨p, y⟩, w⟩
    simp only [originalSites, Finset.mem_union, ih, originalStateMap, sourceOriginalTower,
      GibbsState.originalState, stateOccupied_stack, mem_rowSites, chamberRow_exists]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_def]

theorem dualSites_stateOccupied (E : BoundedPaths.Environment) (B n : ℕ)
    (p : FiniteDualTower B n) (z : ℕ × ℕ) :
    z ∈ dualSites B n p ↔ stateOccupied (dualStateMap E B n p) z := by
  simp only [dualSites, Finset.mem_union, originalSites_stateOccupied E B n,
    dualStateMap, sourceDualTower, GibbsState.dualState, stateOccupied_stack,
    mem_rowSites, chamberRow_exists, originalStateMap]

/-- Real occupied points of an augmented chain, with dummy IDs filtered out. -/
def chainRealSites (B Q : ℕ) : (L : ℕ) → VirtualChain (B + Q) L → Finset (ℕ × ℕ)
  | 0, _ => ∅
  | L + 1, p => chainRealSites B Q L p.1 ∪
      ((Finset.univ.image fun j : Fin (L + 1) => (L, (p.2.val j).val)).filter fun z => z.2 < B)

@[simp] theorem chainRealSites_castChain {a b B Q : ℕ} (h : a = b) (p : VirtualChain (B + Q) a) :
    chainRealSites B Q b (castChain h p) = chainRealSites B Q a p := by subst b; rfl

private theorem pad_real_sites {B Q m r : ℕ} (hm : m ≤ r) (hq : r - m ≤ Q)
    (x : FiniteRow m B) (l : ℕ) :
    ((Finset.univ.image fun j : Fin r => (l, ((pad hm hq x).val j).val)).filter fun z => z.2 < B) =
      rowSites l x := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_rowSites]
  constructor
  · rintro ⟨⟨j, hj⟩, hb⟩
    have hr : j.val < m := by
      by_contra hn
      have ht : ((pad hm hq x).val j).val = B + (j.val - m) := by simp [pad, paddedValues, hn]
      rw [← hj, ht] at hb
      omega
    refine ⟨(congrArg Prod.fst hj).symm, ⟨⟨j.val, hr⟩, ?_⟩⟩
    have hval := congrArg Prod.snd hj
    simpa only [pad, paddedValues, dite_eq_left hr] using hval
  · rintro ⟨hl, j, hj⟩
    refine ⟨⟨Fin.castLE hm j, ?_⟩, ?_⟩
    · apply Prod.ext
      · exact hl.symm
      · simpa only [pad_real, Fin.val_castAdd] using hj
    · rw [← hj]
      exact (x.val j).isLt

theorem encodeOriginal_sites (B Q n : ℕ) (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) :
    chainRealSites B Q (2 * n + 1) (encodeOriginal B Q n hQ p) = originalSites B n p := by
  induction n with
  | zero => simp only [encodeOriginal, chainRealSites, Finset.empty_union, originalSites, pad_real_sites]
  | succ n ih =>
    rcases p with ⟨⟨p, y⟩, w⟩
    rw [encodeOriginal, chainRealSites_castChain]
    rw [chainRealSites, chainRealSites, ih]
    simp only [pad_real_sites, originalSites]

theorem encodeDual_sites (B Q n : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    chainRealSites B Q (2 * n + 2) (encodeDual B Q n hQ p) = dualSites B n p := by
  rcases p with ⟨p, y⟩
  rw [encodeDual, chainRealSites_castChain]
  rw [chainRealSites, encodeOriginal_sites]
  simp only [pad_real_sites, dualSites]


private theorem chainRealSites_image (B Q L : ℕ) (p : VirtualChain (B + Q) L) :
    chainRealSites B Q L p =
      ((chainOccupied L p).image (fun z => (z.1.val, z.2.val))).filter (fun z => z.2 < B) := by
  induction L with
  | zero => simp [chainRealSites, chainOccupied]
  | succ L ih =>
    rw [chainRealSites, chainOccupied, Finset.image_union, Finset.filter_union]
    simp only [Finset.image_image, Function.comp_def, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Observing a real point in the augmented chain is exactly observing its
physical natural site; dummy IDs are absent from this equivalence. -/
theorem chainRealSites_iff {B Q L : ℕ} (p : VirtualChain (B + Q) L) (z : Fin L × Fin B) :
    (z.1.val, z.2.val) ∈ chainRealSites B Q L p ↔
      realTestPoint (Q := Q) z ∈ chainOccupied L p := by
  rw [chainRealSites_image]
  simp only [Finset.mem_filter, Finset.mem_image, z.2.isLt, and_true]
  constructor
  · rintro ⟨a, ha, he⟩
    have hz : a = realTestPoint (Q := Q) z := by
      apply Prod.ext
      · exact Fin.ext (congrArg Prod.fst he)
      · exact Fin.ext (congrArg Prod.snd he)
    exact hz ▸ ha
  · intro hz
    exact ⟨realTestPoint (Q := Q) z, hz, rfl⟩

theorem encodeOriginal_occupied (E : BoundedPaths.Environment) (B Q n : ℕ)
    (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) (z : Fin (2 * n + 1) × Fin B) :
    realTestPoint (Q := Q) z ∈ chainOccupied (2 * n + 1) (encodeOriginal B Q n hQ p) ↔
      stateOccupied (originalStateMap E B n p) (z.1.val, z.2.val) := by
  rw [← chainRealSites_iff, encodeOriginal_sites, originalSites_stateOccupied E B n]

theorem encodeDual_occupied (E : BoundedPaths.Environment) (B Q n : ℕ)
    (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) (z : Fin (2 * n + 2) × Fin B) :
    realTestPoint (Q := Q) z ∈ chainOccupied (2 * n + 2) (encodeDual B Q n hQ p) ↔
      stateOccupied (dualStateMap E B n p) (z.1.val, z.2.val) := by
  rw [← chainRealSites_iff, encodeDual_sites, dualSites_stateOccupied E B n]

/-- Inverse-Gram correlations of the actual canonical original Gibbs law
conditioned on its finite site window, on the physical tower carrier. -/
theorem originalConditional_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q)
    (hB : 0 < originalWindowMass E n t ht B) {k : ℕ}
    (z : Fin k → Fin (2 * n + 1) × Fin B) (hz : Function.Injective z) :
    (∑ p : FiniteOriginalTower B n,
      if ∀ i, stateOccupied (originalStateMap E B n p) ((z i).1.val, (z i).2.val)
      then originalConditionalDensity E n t ht B p else 0) =
      (Matrix.of fun i j : Fin k => originalKernel E t B Q n
        (realTestPoint (Q := Q) (z i)) (realTestPoint (Q := Q) (z j))).det := by
  have h := FiniteAlternatingEnsemble.original_correlations E t B Q n
    (originalGram_ne_zero E n t ht B Q hQ hB) z hz
  rw [tsum_fintype] at h
  rw [← h]
  apply Fintype.sum_of_injective (encodeOriginal B Q n hQ) (encodeOriginal_injective B Q n hQ)
  · intro a ha
    have hw : chainWeight (phi E.rates B Q) (injection B Q) (2 * n + 1) a = 0 := by
      by_contra hn
      exact ha (encodeOriginal_surjective_on_weight E.rates B Q n hQ a hn)
    simp [originalEnsemble, virtualEnsemble, hw]
  · intro p
    simp only [originalEnsemble_encode E n t ht B Q hQ, encodeOriginal_occupied E B Q n hQ]

theorem dualConditional_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q)
    (hB : 0 < dualWindowMass E n t ht B) {k : ℕ}
    (z : Fin k → Fin (2 * n + 2) × Fin B) (hz : Function.Injective z) :
    (∑ p : FiniteDualTower B n,
      if ∀ i, stateOccupied (dualStateMap E B n p) ((z i).1.val, (z i).2.val)
      then dualConditionalDensity E n t ht B p else 0) =
      (Matrix.of fun i j : Fin k => dualKernel E t B Q n
        (realTestPoint (Q := Q) (z i)) (realTestPoint (Q := Q) (z j))).det := by
  have h := FiniteAlternatingEnsemble.dual_correlations E t B Q n
    (dualGram_ne_zero E n t ht B Q hQ hB) z hz
  rw [tsum_fintype] at h
  rw [← h]
  apply Fintype.sum_of_injective (encodeDual B Q n hQ) (encodeDual_injective B Q n hQ)
  · intro a ha
    have hw : chainWeight (phi E.rates B Q) (injection B Q) (2 * n + 2) a = 0 := by
      by_contra hn
      exact ha (encodeDual_surjective_on_weight E.rates B Q n hQ a hn)
    simp [dualEnsemble, virtualEnsemble, hw]
  · intro p
    simp only [dualEnsemble_encode E n t ht B Q hQ, encodeDual_occupied E B Q n hQ]


private theorem pmf_image_event_toReal {α β : Type*} [Fintype α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq β] (μ : PMF β) (f : α → β)
    (hf : Function.Injective f) (A : Set β) :
    (μ.toMeasure (A ∩ (Finset.univ.image f : Set β))).toReal =
      ∑ a : α, if f a ∈ A then (μ (f a)).toReal else 0 := by
  have he : A ∩ (Finset.univ.image f : Set β) =
      ((Finset.univ.image f).filter fun b => b ∈ A : Set β) := by ext b; simp [and_comm]
  rw [he, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun b _ => μ.apply_ne_top b), Finset.sum_filter,
    Finset.sum_image hf.injOn]

/-- Literal finite-square inclusion event, with distinct real test points. -/
def inclusionEvent {d B k : ℕ} (z : Fin k → Fin d × Fin B) : Set (State d) :=
  {a | ∀ i, stateOccupied a ((z i).1.val, (z i).2.val)}

/-- Exact conditional-probability formulation for the actual original Gibbs
law in the finite site window; the conditioning denominator is its proved
actual event probability. -/
theorem original_window_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q)
    (hB : 0 < originalWindowMass E n t ht B) {k : ℕ}
    (z : Fin k → Fin (2 * n + 1) × Fin B) (hz : Function.Injective z) :
    ((CanonicalGibbsLaw.original E n t ht).toMeasure
        (inclusionEvent z ∩ (originalWindow E B n : Set (State (2 * n + 1))))).toReal /
      ((CanonicalGibbsLaw.original E n t ht).toMeasure (originalWindow E B n)).toReal =
      (Matrix.of fun i j : Fin k => originalKernel E t B Q n
        (realTestPoint (Q := Q) (z i)) (realTestPoint (Q := Q) (z j))).det := by
  rw [← originalWindowMass_eq_probability, originalWindow,
    pmf_image_event_toReal _ _ (originalStateMap_injective E B n), Finset.sum_div]
  convert originalConditional_correlations E n t ht B Q hQ hB z hz using 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ∀ i, stateOccupied (originalStateMap E B n p) ((z i).1.val, (z i).2.val) <;>
    simp [originalConditionalDensity, originalMass, inclusionEvent, h]

theorem dual_window_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q)
    (hB : 0 < dualWindowMass E n t ht B) {k : ℕ}
    (z : Fin k → Fin (2 * n + 2) × Fin B) (hz : Function.Injective z) :
    ((CanonicalGibbsLaw.dual E n t ht).toMeasure
        (inclusionEvent z ∩ (dualWindow E B n : Set (State (2 * n + 2))))).toReal /
      ((CanonicalGibbsLaw.dual E n t ht).toMeasure (dualWindow E B n)).toReal =
      (Matrix.of fun i j : Fin k => dualKernel E t B Q n
        (realTestPoint (Q := Q) (z i)) (realTestPoint (Q := Q) (z j))).det := by
  rw [← dualWindowMass_eq_probability, dualWindow,
    pmf_image_event_toReal _ _ (dualStateMap_injective E B n), Finset.sum_div]
  convert dualConditional_correlations E n t ht B Q hQ hB z hz using 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ∀ i, stateOccupied (dualStateMap E B n p) ((z i).1.val, (z i).2.val) <;>
    simp [dualConditionalDensity, dualMass, inclusionEvent, h]


/-- Actual finite-window conditional PMFs, constructed from the proved
canonical conditional densities. -/
def originalConditionalPMF (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B : ℕ) (hB : 0 < originalWindowMass E n t ht B) : PMF (FiniteOriginalTower B n) :=
  ⟨fun p => ENNReal.ofReal (originalConditionalDensity E n t ht B p), by
    have hp := originalConditional_countingProbability E n t ht B hB
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hp.1 hp.2.1, hp.2.2, ENNReal.ofReal_one]⟩

def dualConditionalPMF (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (B : ℕ) (hB : 0 < dualWindowMass E n t ht B) : PMF (FiniteDualTower B n) :=
  ⟨fun p => ENNReal.ofReal (dualConditionalDensity E n t ht B p), by
    have hp := dualConditional_countingProbability E n t ht B hB
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hp.1 hp.2.1, hp.2.2, ENNReal.ofReal_one]⟩

/-- The normalized finite determinant ensemble is the pushforward of the
actual canonical finite-window conditional PMF. This supplies its positivity
and probability interpretation, not merely its formal correlations. -/
theorem originalConditionalPMF_map_encode (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q)
    (hB : 0 < originalWindowMass E n t ht B) (a : VirtualChain (B + Q) (2 * n + 1)) :
    ((originalConditionalPMF E n t ht B hB).map (encodeOriginal B Q n hQ)) a =
      ENNReal.ofReal (originalEnsemble E t B Q n a) := by
  by_cases ha : ∃ p, encodeOriginal B Q n hQ p = a
  · obtain ⟨p, rfl⟩ := ha
    rw [PMF.map_apply, originalEnsemble_encode E n t ht B Q hQ]
    simp only [(encodeOriginal_injective B Q n hQ).eq_iff]
    simp [originalConditionalPMF, eq_comm]
    rfl
  · have hw : chainWeight (phi E.rates B Q) (injection B Q) (2 * n + 1) a = 0 := by
      by_contra hn
      exact ha (encodeOriginal_surjective_on_weight E.rates B Q n hQ a hn)
    rw [PMF.map_apply]
    have hn (p : FiniteOriginalTower B n) : a ≠ encodeOriginal B Q n hQ p := by
      intro h
      exact ha ⟨p, h.symm⟩
    simp [hn, originalEnsemble, virtualEnsemble, hw]

theorem dualConditionalPMF_map_encode (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q)
    (hB : 0 < dualWindowMass E n t ht B) (a : VirtualChain (B + Q) (2 * n + 2)) :
    ((dualConditionalPMF E n t ht B hB).map (encodeDual B Q n hQ)) a =
      ENNReal.ofReal (dualEnsemble E t B Q n a) := by
  by_cases ha : ∃ p, encodeDual B Q n hQ p = a
  · obtain ⟨p, rfl⟩ := ha
    rw [PMF.map_apply, dualEnsemble_encode E n t ht B Q hQ]
    simp only [(encodeDual_injective B Q n hQ).eq_iff]
    simp [dualConditionalPMF, eq_comm]
    rfl
  · have hw : chainWeight (phi E.rates B Q) (injection B Q) (2 * n + 2) a = 0 := by
      by_contra hn
      exact ha (encodeDual_surjective_on_weight E.rates B Q n hQ a hn)
    rw [PMF.map_apply]
    have hn (p : FiniteDualTower B n) : a ≠ encodeDual B Q n hQ p := by
      intro h
      exact ha ⟨p, h.symm⟩
    simp [hn, dualEnsemble, virtualEnsemble, hw]


end KM.FiniteGibbsCorrelations
