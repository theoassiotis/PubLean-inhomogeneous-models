module

public import KM.GeneralGibbsBoundedPaths
public import KM.UniformizationClock
public import DetStructures.Uniformization.Lumping

/-! Prefix locality for the actual level-dependent clock array, with
a countable kernel projection in the bounded-rate regime. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open DetStructures (delta countingPushforward countingPushforward_eq_delta)
namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d e : ℕ}

private theorem layout_size_le (A : Layout) (l : ℕ) : A.size l ≤ l+1 := by
  cases A with
  | increasing => simp [Layout.size]
  | alternating => simp [Layout.size, rowSize]; omega

def restrictGrid (h : d ≤ e) (a : Grid e) : Grid d :=
  fun l i => a (Fin.castLE h l) (Fin.castLE h i)

theorem atCoord_restrict (h : d ≤ e) {a : Grid e} (ha : Valid L A a)
    {l : ℕ} (hl : l < d) :
    atCoord (restrictGrid h a) l = atCoord a l := by
  have he : l < e := hl.trans_le h
  funext i
  by_cases hi : i < d
  · simp [atCoord, restrictGrid, hl, he, hi, hi.trans_le h]
  · by_cases hie : i < e
    · have hsize := layout_size_le A l
      have hiSize : A.size l ≤ i := by omega
      have hz := ha.1 ⟨l,he⟩ ⟨i,hie⟩ hiSize
      simp [atCoord, hl, he, hi, hie, hz]
    · simp [atCoord, hl, he, hi, hie]

theorem restrictGrid_valid (h : d ≤ e) {a : Grid e} (ha : Valid L A a) :
    Valid L A (restrictGrid h a) := by
  refine ⟨fun l i hi => ha.1 (Fin.castLE h l) (Fin.castLE h i) hi, ?_, ?_, ?_⟩
  · intro l i hi
    rw [atCoord_restrict h ha l.isLt]
    exact ha.2.1 (Fin.castLE h l) i hi
  · intro l i j hij hj
    rw [atCoord_restrict h ha l.isLt]
    exact ha.2.2.1 (Fin.castLE h l) i j hij hj
  · intro l hp hd
    rw [atCoord_restrict h ha hd, atCoord_restrict h ha (show l - 1 < d by omega)]
    exact ha.2.2.2 l hp (hd.trans_le h)

def restrictLegal (h : d ≤ e) (a : LegalState L A e) : LegalState L A d :=
  ⟨restrictGrid h a.val, restrictGrid_valid h a.prop⟩

def embedClock (h : d ≤ e) (c : Clock d) : Clock e :=
  (Fin.castLE h c.1, Fin.castLE h c.2.1, c.2.2)

private theorem attempted_restrict (h : d ≤ e) {a : Grid e} (ha : Valid L A a)
    {l : ℕ} (hl : l < d) (j : ℕ) (dir : Direction) :
    attempted (restrictGrid h a) l j dir = attempted a l j dir := by
  unfold attempted
  rw [atCoord_restrict h ha hl]

private theorem enabled_restrict (h : d ≤ e) {a : Grid e} (ha : Valid L A a)
    (c : Clock d) :
    Enabled L A (restrictGrid h a) c.1 c.2.1 c.2.2 ↔
      Enabled L A a (embedClock h c).1 (embedClock h c).2.1 (embedClock h c).2.2 := by
  unfold Enabled
  simp only [embedClock, Fin.val_castLE]
  rw [attempted_restrict h ha c.1.isLt _ _, atCoord_restrict h ha (by have := c.1.isLt; omega)]

private theorem propagated_restrict (h : d ≤ e) {a : Grid e} (ha : Valid L A a)
    (s j : ℕ) (dir : Direction) (l : ℕ) (hl : l < d) :
    propagated A (restrictGrid h a) s j dir l = propagated A a s j dir l := by
  induction l with
  | zero =>
    simp only [propagated, atCoord_restrict h ha hl, attempted_restrict h ha hl j dir]
  | succ l ih =>
    simp only [propagated, atCoord_restrict h ha hl, attempted_restrict h ha hl j dir, ih (by omega)]

/-- A clock in the retained prefix agrees with that clock in the full array. -/
theorem restrictGrid_clockMove (h : d ≤ e) {a : Grid e} (ha : Valid L A a)
    (c : Clock d) :
    restrictGrid h (clockMove L A a (embedClock h c)) =
      clockMove L A (restrictGrid h a) c := by
  classical
  have he := enabled_restrict h ha c
  by_cases hEn : Enabled L A (restrictGrid h a) c.1 c.2.1 c.2.2
  · rw [clockMove, clockMove, ite_eq_left hEn, ite_eq_left (he.1 hEn)]
    funext l i
    simp only [restrictGrid, embedClock, Fin.val_castLE,
      propagated_restrict h ha _ _ _ l.val l.isLt]
  · rw [clockMove, clockMove, ite_eq_right hEn, ite_eq_right (fun ht => hEn (he.2 ht))]

private theorem propagated_before_clock {a : Grid e} (c : Clock e)
    {l : ℕ} (hl : l < c.1.val) :
    propagated A a c.1.val c.2.1.val c.2.2 l = atCoord a l := by
  cases l with
  | zero => simp [propagated, show c.1.val ≠ 0 by omega]
  | succ l => simp [propagated, hl]

/-- A clock above the prefix leaves every retained row unchanged. -/
theorem restrictGrid_clockMove_of_above (h : d ≤ e) {a : Grid e} (ha : Valid L A a)
    (c : Clock e) (hc : d ≤ c.1.val) :
    restrictGrid h (clockMove L A a c) = restrictGrid h a := by
  classical
  by_cases he : Enabled L A a c.1 c.2.1 c.2.2
  · rw [clockMove, ite_eq_left he]
    funext l i
    have hl : l.val < c.1.val := l.isLt.trans_le hc
    have hle : l.val < e := l.isLt.trans_le h
    have hie : i.val < e := i.isLt.trans_le h
    change (if i.val < A.size l.val then propagated A a c.1.val c.2.1.val c.2.2 l.val i.val else 0) =
      a (Fin.castLE h l) (Fin.castLE h i)
    rw [propagated_before_clock c hl]
    by_cases hi : i.val < A.size l.val
    · simp [hi, atCoord, hle, hie]
      rfl
    · exact (ite_eq_right hi).trans
        (ha.1 (Fin.castLE h l) (Fin.castLE h i) (Nat.le_of_not_lt hi)).symm
  · rw [clockMove, ite_eq_right he]

private theorem clockRate_restrict (h : d ≤ e) (R : Fin e → Rates)
    (a : Grid e) (c : Clock d) :
    clockRate A (fun l => R (Fin.castLE h l)) (restrictGrid h a) c =
      clockRate A R a (embedClock h c) := by
  rfl

theorem clock_projection_sum (h : d ≤ e) (R : Fin e → Rates)
    (a : LegalState L A e) (b : LegalState L A d) :
    (∑ c : Clock e, clockRate A R a.val c *
      (delta (restrictLegal h (legalMove a c)) b - delta (restrictLegal h a) b)) =
    ∑ c : Clock d, clockRate A (fun l => R (Fin.castLE h l)) (restrictLegal h a).val c *
      (delta (legalMove (restrictLegal h a) c) b - delta (restrictLegal h a) b) := by
  have hι : Function.Injective (embedClock h) := by
    intro c c' he
    exact Prod.ext (Fin.ext (congrArg (fun w : Clock e => w.1.val) he))
      (Prod.ext (Fin.ext (congrArg (fun w : Clock e => w.2.1.val) he))
        (congrArg (fun w : Clock e => w.2.2) he))
  symm
  apply Fintype.sum_of_injective (embedClock h) hι
  · intro c hc
    by_cases hs : d ≤ c.1.val
    · have hm : restrictLegal h (legalMove a c) = restrictLegal h a :=
        Subtype.ext (restrictGrid_clockMove_of_above h a.prop c hs)
      rw [hm, sub_self, mul_zero]
    · have hi : d ≤ c.2.1.val := by
        by_contra hi
        exact hc ⟨(⟨c.1.val, by omega⟩, ⟨c.2.1.val, by omega⟩, c.2.2),
          Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) rfl)⟩
      have hsize := layout_size_le A c.1.val
      simp [clockRate, show ¬ c.2.1.val < A.size c.1.val by omega]
  · intro c
    have hm : restrictLegal h (legalMove a (embedClock h c)) = legalMove (restrictLegal h a) c :=
      Subtype.ext (restrictGrid_clockMove h a.prop c)
    rw [hm, ← clockRate_restrict h R a.val c]
    rfl

private theorem holding_projection_signed (E : BoundedArrayRates L A e)
    (p : LegalState L A e → LegalState L A d) (a : LegalState L A e) (b : LegalState L A d) :
    countingPushforward p (hold E a) b = delta (p a) b +
      (∑ c : Clock e, clockRate A E.rates a.val c *
        (delta (p (legalMove a c)) b - delta (p a) b)) / E.clock := by
  have hd (s : LegalState L A e) (v : ℝ) :
      HasSum (fun x => (v * delta s x) * delta (p x) b) (v * delta (p s) b) := by
    apply (hasSum_ite_eq s (v * delta (p s) b)).congr_fun
    intro x
    by_cases h : x = s
    · subst x
      simp [delta]
    · simp [delta, h, Ne.symm h]
  have hs := (hd a (1 - (∑ c : Clock e, clockRate A E.rates a.val c) / E.clock)).add
    (hasSum_sum (s := (Finset.univ : Finset (Clock e))) fun c _ =>
      hd (legalMove a c) (clockRate A E.rates a.val c / E.clock))
  rw [countingPushforward_eq_delta]
  have hsum : (∑' x, hold E a x * delta (p x) b) =
      (1 - (∑ c : Clock e, clockRate A E.rates a.val c) / E.clock) * delta (p a) b +
        ∑ c : Clock e, (clockRate A E.rates a.val c / E.clock) * delta (p (legalMove a c)) b := by
    apply HasSum.tsum_eq
    apply hs.congr_fun
    intro x
    simp only [hold, add_mul, Finset.sum_mul]
  rw [hsum]
  simp_rw [div_mul_eq_mul_div, mul_sub]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private theorem boundedKernel_restrict_commonClock (h : d ≤ e)
    (E : BoundedArrayRates L A e) (F : BoundedArrayRates L A d)
    (hR : ∀ l, F.rates l = E.rates (Fin.castLE h l)) (hc : E.clock = F.clock)
    (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A e) (b : LegalState L A d) :
    countingPushforward (restrictLegal h) (kernel E t a) b =
      kernel F t (restrictLegal h a) b := by
  have hhold (a : LegalState L A e) (b : LegalState L A d) :
      countingPushforward (restrictLegal h) (hold E a) b = hold F (restrictLegal h a) b := by
    rw [holding_projection_signed, clock_projection_sum h E.rates a b, hc]
    have hf := generator_eq_hold F (restrictLegal h a) b
    unfold clockGenerator at hf
    have hδ (u v : LegalState L A d) : delta u.val v.val = delta u v := by
      classical
      by_cases e : u = v
      · subst v
        simp [delta]
      · simp [delta, e, show u.val ≠ v.val from fun he => e (Subtype.ext he)]
    simp only [← show ∀ c, (legalMove (restrictLegal h a) c).val =
      clockMove L A (restrictLegal h a).val c from fun _ => rfl, hδ] at hf
    have he : (fun l => E.rates (Fin.castLE h l)) = F.rates := (funext hR).symm
    rw [he]
    rw [show (∑ c : Clock d, clockRate A F.rates (restrictLegal h a).val c *
        (delta (legalMove (restrictLegal h a) c) b - delta (restrictLegal h a) b)) =
      F.clock * (hold F (restrictLegal h a) b - delta (restrictLegal h a) b) from hf]
    field_simp [F.clock_pos.ne']
    ring
  unfold kernel
  rw [← hc]
  exact DetStructures.poissonEvolution_lumping (hold_probability E) (hold_probability F)
    (restrictLegal h) hhold E.clock t (mul_nonneg E.clock_pos.le ht) a b

private theorem kernel_eq_of_clock_le (E F : BoundedArrayRates L A d)
    (hR : E.rates = F.rates) (hc : E.clock ≤ F.clock) (t : ℝ) (ht : 0 ≤ t)
    (a b : LegalState L A d) : kernel E t a b = kernel F t a b := by
  have hhold : hold F = UniformizationClock.lazify (E.clock / F.clock) (hold E) := by
    funext a b
    have gE := generator_eq_hold E a b
    have gF := generator_eq_hold F a b
    rw [hR, gF] at gE
    change hold F a b = E.clock / F.clock * hold E a b +
      (1 - E.clock / F.clock) * delta a b
    calc
      _ = delta a b + E.clock * (hold E a b - delta a b) / F.clock := by
        rw [← gE, mul_div_cancel_left₀ _ F.clock_pos.ne']
        ring
      _ = _ := by ring
  unfold kernel
  rw [hhold, UniformizationClock.clock_thinning (hold_probability E) _ _
    E.clock_pos hc t ht]

/-- The actual bounded transition kernel is independent of the numerical
clock bound as long as the physical row rates agree. -/
theorem kernel_eq_of_rates_eq (E F : BoundedArrayRates L A d)
    (hR : E.rates = F.rates) (t : ℝ) (ht : 0 ≤ t) (a b : LegalState L A d) :
    kernel E t a b = kernel F t a b := by
  rcases le_total E.clock F.clock with hc | hc
  · exact kernel_eq_of_clock_le E F hR hc t ht a b
  · exact (kernel_eq_of_clock_le F E hR.symm hc t ht a b).symm

private def increaseClock (E : BoundedArrayRates L A d) (C : ℝ) (hC : E.clock ≤ C) :
    BoundedArrayRates L A d where
  rates := E.rates
  clock := C
  clock_pos := E.clock_pos.trans_le hC
  nonnegative := E.nonnegative
  total_le a := (E.total_le a).trans hC

/-- Every bounded array kernel projects to the actual smaller array kernel
with the same rates on the retained rows. -/
theorem boundedKernel_restrict (h : d ≤ e)
    (E : BoundedArrayRates L A e) (F : BoundedArrayRates L A d)
    (hR : ∀ l, F.rates l = E.rates (Fin.castLE h l))
    (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A e) (b : LegalState L A d) :
    countingPushforward (restrictLegal h) (kernel E t a) b =
      kernel F t (restrictLegal h a) b := by
  let C := max E.clock F.clock
  let E' := increaseClock E C (le_max_left _ _)
  let F' := increaseClock F C (le_max_right _ _)
  have hE : kernel E t a = kernel E' t a :=
    funext fun z => kernel_eq_of_rates_eq E E' rfl t ht a z
  rw [hE, boundedKernel_restrict_commonClock h E' F' hR rfl t ht a b]
  exact kernel_eq_of_rates_eq F' F rfl t ht _ _


end KM.GeneralGibbs
