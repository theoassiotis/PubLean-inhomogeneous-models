module

public import KM.GeneralGibbsKilledBoxes
public import KM.MinimalSemigroup

/-! Composition of the actual finite killed array kernels, and its
monotone transfer to the minimal level-dependent sub-Markov semigroup. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator
namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

private theorem finiteBoxExp_nonneg (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (a b : BoxState L A d B) : 0 ≤ NormedSpace.exp (t • finiteBoxGenerator L A R B) a b := by
  let E : BoundedArrayRates L A d := boxEnvironment R hR B
  have he (l : Fin d) (x : ℤ) (hx : x ∈ Icc (-(B : ℤ)) (B : ℤ)) :
      (E.rates l).birth x = (R l).birth x ∧ (E.rates l).death x = (R l).death x := by
    simp only [E, boxEnvironment, BoundedArrayRates.ofSiteBound, truncateRates, ite_eq_left hx, and_self]
  rw [finiteBoxExp_eq_jointEvent_real_of_local_rates R E B he t ht a b]
  exact ENNReal.toReal_nonneg

theorem finiteKilledMass_comp (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (B : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (a b : LegalState L A d) :
    finiteKilledMass R B (s+t) a b = ∑' z, finiteKilledMass R B s a z * finiteKilledMass R B t z b := by
  by_cases ha : boxSafe B a
  · by_cases hb : boxSafe B b
    · have hsupport : Function.support (fun z => finiteKilledMass R B s a z *
          finiteKilledMass R B t z b) ⊆ {z | boxSafe B z} := by
        intro z hz
        by_contra h
        apply hz
        simp [finiteKilledMass, ha, show ¬ boxSafe B z from h]
      rw [← tsum_subtype_eq_of_support_subset hsupport]
      let x : BoxState L A d B := ⟨a,ha⟩
      let y : BoxState L A d B := ⟨b,hb⟩
      let Q := finiteBoxGenerator L A R B
      have he (r : ℝ) (u v : BoxState L A d B) :
          finiteKilledMass R B r u.val v.val = ENNReal.ofReal (NormedSpace.exp (r • Q) u v) := by
        simp only [finiteKilledMass, dite_eq_left u.prop, dite_eq_left v.prop, Q]
      change finiteKilledMass R B (s+t) x.val y.val =
        ∑' z : BoxState L A d B, finiteKilledMass R B s x.val z.val * finiteKilledMass R B t z.val y.val
      simp_rw [he]
      rw [tsum_fintype, add_smul,
        Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left s).smul_right t), Matrix.mul_apply,
        ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg
          (finiteBoxExp_nonneg R hR B s hs x z) (finiteBoxExp_nonneg R hR B t ht z y))]
      simp_rw [ENNReal.ofReal_mul (finiteBoxExp_nonneg R hR B s hs x _)]
      rfl
    · simp [finiteKilledMass, ha, hb]
  · simp [finiteKilledMass, ha]

theorem minimalMass_zero (R : Fin d → Rates) (a b : LegalState L A d) :
    minimalMass R 0 a b = if a = b then 1 else 0 := by
  by_cases he : a = b
  · subst b
    rw [ite_eq_left (rfl : a = a)]
    apply le_antisymm
    · apply iSup_le
      intro B
      by_cases hB : boxSafe B a <;> simp [finiteKilledMass, hB]
    · let f (p : Fin d × Fin d) := (a.val p.1 p.2).natAbs
      let B := Finset.univ.sup f
      have hB : boxSafe B a := by
        intro l i
        let x := a.val l i
        have hs : x.natAbs ≤ B := Finset.le_sup (f := f) (Finset.mem_univ (l,i))
        have hup : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
        have hneg : -x ≤ (x.natAbs : ℤ) := by
          simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -x))
        have hc : (x.natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast hs
        exact ⟨by change -(B : ℤ) ≤ x; omega, hup.trans hc⟩
      calc
        1 = finiteKilledMass R B 0 a a := by simp [finiteKilledMass, hB]
        _ ≤ _ := le_iSup (fun C => finiteKilledMass R C 0 a a) B
  · rw [ite_eq_right he]
    apply le_antisymm _ bot_le
    apply iSup_le
    intro B
    by_cases hA : boxSafe B a
    · by_cases hB : boxSafe B b
      · have hn : (⟨a,hA⟩ : BoxState L A d B) ≠ ⟨b,hB⟩ := fun h =>
          he (congrArg Subtype.val h)
        simp [finiteKilledMass, hA, hB, hn]
      · simp [finiteKilledMass, hA, hB]
    · simp [finiteKilledMass, hA]


/-- The minimal independent-rate array masses compose on the whole
legal state carrier, retaining any killing from escape to infinity. -/
theorem minimalMass_comp (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (a b : LegalState L A d) :
    minimalMass R (s+t) a b = ∑' z, minimalMass R s a z * minimalMass R t z b := by
  unfold minimalMass
  simp_rw [MinimalSemigroup.iSup_mul_diagonal _ _
    (fun _ _ hBC => finiteKilledMass_mono R hR hBC s hs a _)
    (fun _ _ hBC => finiteKilledMass_mono R hR hBC t ht _ b)]
  rw [CountableKernelExhaustion.tsum_iSup_of_monotone]
  · congr 1
    funext B
    exact finiteKilledMass_comp R hR B s t hs ht a b
  · intro B C hBC z
    exact mul_le_mul' (finiteKilledMass_mono R hR hBC s hs a z)
      (finiteKilledMass_mono R hR hBC t ht z b)

end KM.GeneralGibbs
