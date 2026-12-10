module

public import KM.GeneralGibbsTopDrift
public import KM.GeneralGibbsSurvivalProjection
public import KM.GeneralGibbsExitEstimate
public import KM.GeneralGibbsBoundedMinimal
public import KM.GeneralGibbsMinimalSemigroup

/-! The literal minimal §3 array is conservative. First keep the lower
prefix inside a fixed box. The top-row escape bound is then uniform in
the outer box. Increasing the outer box and the prefix box in that
order proves mass one by induction on the number of rows. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter
open DetStructures (delta CountingProbability StochasticSemigroup)
open DetStructures.Path (SurvivalEvent)
open scoped ENNReal Topology BigOperators

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- Finite killed row masses approach the mass of the minimal row. -/
theorem finiteKilledMass_row_tendsto (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A d) :
    Tendsto (fun B : ℕ => ∑' b, finiteKilledMass R B t a b) atTop
      (𝓝 (∑' b, minimalMass R t a b)) := by
  have hmono : Monotone (fun B : ℕ => ∑' b, finiteKilledMass R B t a b) :=
    fun _ _ h => ENNReal.tsum_le_tsum (fun b => finiteKilledMass_mono R hR h t ht a b)
  have h := tendsto_atTop_iSup hmono
  rw [← CountableKernelExhaustion.tsum_iSup_of_monotone
    (fun B b => finiteKilledMass R B t a b)
    (fun _ _ h b => finiteKilledMass_mono R hR h t ht a b)] at h
  exact h

private theorem finiteKilledMass_row_tendsto_real (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A d) :
    Tendsto (fun B : ℕ => (∑' b, finiteKilledMass R B t a b).toReal) atTop
      (𝓝 ((∑' b, minimalMass R t a b).toReal)) :=
  (ENNReal.tendsto_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (minimalMass_row_le_one R hR t ht a))).comp
    (finiteKilledMass_row_tendsto R hR t ht a)

private theorem prefixBox_of_boxSafe {D : ℕ} {a : LegalState L A (d+1)} (h : boxSafe D a) :
    prefixBox D a :=
  fun j i => h (Fin.castLE (Nat.le_succ d) j) (Fin.castLE (Nat.le_succ d) i)

/-- The depth induction uses a proper one-site potential for each physical
row rate. The source original and dual rates supply these potentials below. -/
theorem minimalMass_row_eq_one (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (P : ∀ l, SitePotential L (R l)) (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A d) :
    (∑' b, minimalMass R t a b) = 1 := by
  induction d with
  | zero =>
    let E : BoundedArrayRates L A 0 :=
      BoundedArrayRates.ofSiteBound R hR 1 zero_lt_one (fun l => Fin.elim0 l)
    have hK := kernel_stochasticSemigroup E
    have hsum (b : LegalState L A 0) :
        minimalMass R t a b = ENNReal.ofReal (kernel E t a b) :=
      minimalMass_eq_boundedKernel E t ht a b
    simp_rw [hsum]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => hK.1 t ht a b) (hK.2.1 t ht a).1,
      (hK.2.1 t ht a).2, ENNReal.ofReal_one]
  | succ d ih =>
    let hdep := Nat.le_succ d
    let a₀ := restrictLegal hdep a
    let R₀ (l : Fin d) := R (Fin.castLE hdep l)
    have hR₀ (l : Fin d) : PhysicalRates L (R₀ l) := hR (Fin.castLE hdep l)
    have hpre := ih R₀ hR₀ (fun l => P (Fin.castLE hdep l)) a₀
    have hlim := finiteKilledMass_row_tendsto_real R₀ hR₀ t ht a₀
    rw [hpre, ENNReal.toReal_one] at hlim
    have hu := minimalMass_row_le_one R hR t ht a
    have hf : (∑' b, minimalMass R t a b) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
    have hreal : (∑' b, minimalMass R t a b).toReal = 1 := by
      apply le_antisymm
      · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hu
      · apply le_of_forall_pos_le_add
        intro ε hε
        let δ := ε/2
        have hδ : 0 < δ := half_pos hε
        obtain ⟨D₀,hD₀⟩ := exists_box_bound (fun _ : Unit => a)
        have he : ∀ᶠ D : ℕ in atTop, 1-δ < (∑' b, finiteKilledMass R₀ D t a₀ b).toReal :=
          (tendsto_order.1 hlim).1 _ (sub_lt_self _ hδ)
        have hev : ∀ᶠ D : ℕ in atTop,
            D₀ ≤ D ∧ 1-δ < (∑' b, finiteKilledMass R₀ D t a₀ b).toReal :=
          (eventually_ge_atTop D₀).and he
        obtain ⟨D,hDD,hDa⟩ := hev.exists
        have hsafe : boxSafe D a := boxSafe_mono hDD (hD₀ ())
        have hprefix : prefixBox D a := prefixBox_of_boxSafe hsafe
        let q := P (Fin.last d)
        let V := topPotential (L := L) (A := A) (d := d) D q.value
        let C := topDriftBound D d q
        have hV (z : LegalState L A (d+1)) : 0 ≤ V z :=
          topPotential_nonneg D q.value q.nonneg z
        have hC : 0 ≤ C := topDriftBound_nonneg D d q
        have hbudget : 0 ≤ V a + C*t := add_nonneg (hV a) (mul_nonneg hC ht)
        let M := (V a+C*t)/δ+1
        have hM : 0 < M := by dsimp [M]; positivity
        have herr : (V a+C*t)/M ≤ δ := by
          apply (div_le_iff₀ hM).2
          show V a+C*t ≤ δ * ((V a+C*t)/δ+1)
          rw [mul_add, mul_div_cancel₀ _ hδ.ne']
          linarith
        obtain ⟨B₀,hB₀⟩ := topPotential_large_at_exit (L := L) (A := A) (d := d) D q M
        let B := max D B₀
        let E : BoundedArrayRates L A (d+1) := boxEnvironment R hR B
        let E₀ : BoundedArrayRates L A d := boxEnvironment R₀ hR₀ B
        have hDB : D ≤ B := le_max_left _ _
        have hsafeB : boxSafe B a := boxSafe_mono hDB hsafe
        have hbar : ∀ z, prefixBox D z → ¬ boxSafe B z → M ≤ V z :=
          hB₀ B (le_max_right _ _)
        have hbd := ExitEstimate.survival_comparison E (prefixBox D) (boxSafe B) V hV
          M C hM hC hbar (fun z hP hB => box_topPotential_masked_drift D B R hR q z hP hB)
          a hprefix hsafeB t ht
        have hPsurv : sampleLaw E a (SurvivalEvent (prefixBox D) t) =
            ∑' b, finiteKilledMass R₀ D t a₀ b := by
          unfold prefixBox
          rw [sampleLaw_survival_restrict hdep E E₀ (fun _ => rfl) a (boxSafe D) t ht]
          exact sampleLaw_survival_box R₀ hR₀ hDB t ht a₀ hprefix
        have hBsurv : sampleLaw E a (SurvivalEvent (boxSafe B) t) = ∑' b, finiteKilledMass R B t a b :=
          sampleLaw_survival_box R hR le_rfl t ht a hsafeB
        rw [measureReal_def, measureReal_def, hPsurv, hBsurv] at hbd
        have hfB : (∑' b, finiteKilledMass R B t a b).toReal ≤
            (∑' b, minimalMass R t a b).toReal :=
          ENNReal.toReal_mono hf
            (ENNReal.tsum_le_tsum fun b => le_iSup (fun C => finiteKilledMass R C t a b) B)
        have hδδ : δ + δ = ε := by dsimp [δ]; ring
        linarith only [hDa, hbd, herr, hfB, hδδ]
    rw [← ENNReal.ofReal_toReal hf, hreal, ENNReal.ofReal_one]

/-- The real counting-density kernel of the conservative minimal array. -/
def minimalKernel (R : Fin d → Rates) (t : ℝ) (a b : LegalState L A d) : ℝ :=
  (minimalMass R t a b).toReal

theorem ofReal_minimalKernel (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (t : ℝ) (ht : 0 ≤ t) (a b : LegalState L A d) :
    ENNReal.ofReal (minimalKernel R t a b) = minimalMass R t a b := by
  have h := (ENNReal.le_tsum b).trans (minimalMass_row_le_one R hR t ht a)
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h)

theorem minimalKernel_stochasticSemigroup (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : ∀ l, SitePotential L (R l)) :
    StochasticSemigroup (α := LegalState L A d) (minimalKernel R) := by
  refine ⟨fun _ _ _ _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · intro t ht a
    have h := minimalMass_row_eq_one R hR P t ht a
    have hfin : (∑' b, minimalMass R t a b) ≠ ∞ := by rw [h]; exact ENNReal.one_ne_top
    refine ⟨ENNReal.summable_toReal hfin, ?_⟩
    simp only [minimalKernel]
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin), h, ENNReal.toReal_one]
  · intro a b
    classical
    by_cases h : a = b <;> simp [minimalKernel,minimalMass_zero,delta,h]
  · intro s t hs ht a b
    have h := minimalMass_comp R hR s t hs ht a b
    have hf : (∑' z, minimalMass R s a z * minimalMass R t z b) ≠ ∞ := by
      rw [← h]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.le_tsum b).trans (minimalMass_row_le_one R hR (s+t) (add_nonneg hs ht) a))
    have hs : Summable (fun z => (minimalMass R s a z * minimalMass R t z b).toReal) :=
      ENNReal.summable_toReal hf
    refine ⟨by simpa only [minimalKernel, ENNReal.toReal_mul] using hs, ?_⟩
    simp only [minimalKernel, ← ENNReal.toReal_mul]
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf), ← h]

/-- Direct site potentials for the strictly increasing source array. -/
def Increasing.sitePotentials {n : ℕ} (D : Increasing L n) (l : Fin (n+1)) :
    SitePotential L (D.freeRates l) := by
  unfold Increasing.freeRates
  split
  · exact D.bottom.originalPotential
  · exact (D.up _).base.originalPotential

/-- Both original and physical dual site potentials for the alternating array. -/
def Alternating.sitePotentials {n : ℕ} (D : Alternating L n) (l : Fin (2*n+1)) :
    SitePotential L (D.freeRates l) := by
  unfold Alternating.freeRates
  split
  · exact D.bottom.originalPotential
  · split
    · exact (D.same _).base.dualPotential
    · exact (D.up _).base.originalPotential

theorem Increasing.minimalMass_row_eq_one {n : ℕ} (D : Increasing L n) (t : ℝ)
    (ht : 0 ≤ t) (a : LegalState L .increasing (n+1)) :
    (∑' b, minimalMass D.freeRates t a b) = 1 :=
  GeneralGibbs.minimalMass_row_eq_one D.freeRates D.freeRates_physical D.sitePotentials t ht a

theorem Alternating.minimalMass_row_eq_one {n : ℕ} (D : Alternating L n) (t : ℝ)
    (ht : 0 ≤ t) (a : LegalState L .alternating (2*n+1)) :
    (∑' b, minimalMass D.freeRates t a b) = 1 :=
  GeneralGibbs.minimalMass_row_eq_one D.freeRates D.freeRates_physical D.sitePotentials t ht a

theorem Increasing.minimalKernel_stochasticSemigroup {n : ℕ} (D : Increasing L n) :
    StochasticSemigroup (α := LegalState L .increasing (n+1)) (minimalKernel D.freeRates) :=
  GeneralGibbs.minimalKernel_stochasticSemigroup D.freeRates D.freeRates_physical D.sitePotentials

theorem Alternating.minimalKernel_stochasticSemigroup {n : ℕ} (D : Alternating L n) :
    StochasticSemigroup (α := LegalState L .alternating (2*n+1)) (minimalKernel D.freeRates) :=
  GeneralGibbs.minimalKernel_stochasticSemigroup D.freeRates D.freeRates_physical D.sitePotentials

end KM.GeneralGibbs
