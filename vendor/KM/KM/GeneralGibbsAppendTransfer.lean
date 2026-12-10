module

public import KM.GeneralGibbsAppendLift
public import KM.GeneralGibbsForwardUniqueness

/-! The generator lift transfers to the unbounded array kernel once an
adjacent stochastic semigroup with the displayed right generator is given.
The comparison uses finite incoming sums and does not differentiate a
countable Chapman–Kolmogorov sum. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Function Set
open scoped BigOperators Topology

namespace KM.GeneralGibbs.AppendTransfer

private theorem stochastic_entry_le_one {E : Type*} {P : ℝ → E → E → ℝ}
    (hP : DetStructures.StochasticSemigroup P) (s : ℝ) (hs : 0 ≤ s) (a b : E) :
    P s a b ≤ 1 := by
  rw [← (hP.2.1 s hs a).2]
  exact (hP.2.1 s hs a).1.le_tsum b (fun c _ => hP.1 s hs a c)

/-- The change in an entry over a short time is bounded by the probability
of leaving its starting state in that interval. -/
private theorem stochastic_entry_step_bound {E : Type*} {P : ℝ → E → E → ℝ}
    (hP : DetStructures.StochasticSemigroup P) (h s : ℝ) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (a b : E) : |P (h+s) a b - P s a b| ≤ 1 - P h a a := by
  classical
  let C := {c : E // c ∈ (↑({a} : Finset E) : Set E)ᶜ}
  have hw : P h a a + ∑' c : C, P h a c.val = 1 := by
    simpa only [Finset.sum_singleton, (hP.2.1 h hh a).2] using
      (hP.2.1 h hh a).1.sum_add_tsum_compl (s := {a})
  have hprod : P h a a * P s a b + ∑' c : C, P h a c.val * P s c.val b =
      P (h+s) a b := by
    simpa only [Finset.sum_singleton, ← (hP.2.2.2 h s hh hs a b).2] using
      (hP.2.2.2 h s hh hs a b).1.sum_add_tsum_compl (s := {a})
  have htail₀ : 0 ≤ ∑' c : C, P h a c.val * P s c.val b :=
    tsum_nonneg (fun c => mul_nonneg (hP.1 h hh a c.val) (hP.1 s hs c.val b))
  have htail₁ : (∑' c : C, P h a c.val * P s c.val b) ≤ ∑' c : C, P h a c.val :=
    Summable.tsum_le_tsum
      (fun c => mul_le_of_le_one_right (hP.1 h hh a c.val)
        (stochastic_entry_le_one hP s hs c.val b))
      ((hP.2.2.2 h s hh hs a b).1.subtype _)
      ((hP.2.1 h hh a).1.subtype _)
  have hle : 0 ≤ 1 - P h a a := sub_nonneg.mpr (stochastic_entry_le_one hP h hh a a)
  have hlower := mul_le_of_le_one_right hle (stochastic_entry_le_one hP s hs a b)
  have hupper := mul_nonneg hle (hP.1 s hs a b)
  rw [abs_le]
  constructor <;> linarith only [hw, hprod, htail₀, htail₁, hlower, hupper]

private theorem stochastic_entry_continuousOn {E : Type*} {P : ℝ → E → E → ℝ}
    (hP : DetStructures.StochasticSemigroup P) (a b : E)
    (hzero : ContinuousWithinAt (fun h => P h a a) (Ioi 0) 0) :
    ContinuousOn (fun s => P s a b) (Ici 0) := by
  have hzero' := continuousWithinAt_Ioi_iff_Ici.mp hzero
  rw [Metric.continuousWithinAt_iff] at hzero'
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  obtain ⟨δ,hδ,hnear⟩ := hzero' ε hε
  refine ⟨δ,hδ,?_⟩
  intro r hr hrs
  have hdist : dist (|r-s|) 0 < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hrs
  have hstay := hnear (abs_nonneg (r-s)) hdist
  have h0 : P 0 a a = 1 := by simp [hP.2.2.1, DetStructures.delta]
  rw [h0, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (stochastic_entry_le_one hP _ (abs_nonneg (r-s)) a a)), neg_sub] at hstay
  apply lt_of_le_of_lt _ hstay
  rw [Real.dist_eq]
  rcases le_total s r with h | h
  · have hb := stochastic_entry_step_bound hP (r-s) s (sub_nonneg.mpr h) hs a b
    simpa only [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr h)] using hb
  · have hb := stochastic_entry_step_bound hP (s-r) r (sub_nonneg.mpr h) hr a b
    rw [abs_sub_comm (P r a b), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    simpa only [sub_add_cancel] using hb

/-- A finite forward sum supplies a lower right-slope estimate. The target
must be included so the time-zero finite sum reproduces the kernel entry. -/
private theorem stochastic_entry_forward_slope {E : Type*} {P : ℝ → E → E → ℝ}
    (hP : DetStructures.StochasticSemigroup P) (Q : E → E → ℝ)
    (a b : E) (S : Finset E) (hb : b ∈ S)
    (hd : ∀ c ∈ S, HasDerivWithinAt (fun h => P h c b) (Q c b) (Ioi 0) 0)
    (s : ℝ) (hs : 0 ≤ s) (w : ℝ) (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] s, (∑ c ∈ S, P s a c * Q c b) * w - ε <
      slope (fun h => P h a b * w) s r := by
  classical
  let D (h : ℝ) := (∑ c ∈ S, P s a c * slope (fun v => P v c b) 0 h) * w
  have hD : Tendsto D (𝓝[>] 0) (𝓝 ((∑ c ∈ S, P s a c * Q c b) * w)) := by
    apply Tendsto.mul_const
    apply tendsto_finsetSum
    intro c hc
    apply Tendsto.const_mul
    exact (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp (hd c hc)
  have hc₀ : (∑ c ∈ S, P s a c * P 0 c b) = P s a b := by
    simp only [hP.2.2.1, DetStructures.delta, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hb, ite_true]
  have hstep : ∀ᶠ h in 𝓝[>] 0, (∑ c ∈ S, P s a c * Q c b) * w - ε <
      slope (fun t => P t a b * w) s (s+h) := by
    filter_upwards [hD.eventually (eventually_gt_nhds (sub_lt_self _ hε)),
      self_mem_nhdsWithin] with h hh hh₀
    change 0 < h at hh₀
    apply hh.trans_le
    have hck : (∑ c ∈ S, P s a c * P h c b) ≤ P (s+h) a b := by
      rw [(hP.2.2.2 s h hs hh₀.le a b).2]
      exact (hP.2.2.2 s h hs hh₀.le a b).1.sum_le_tsum S (fun c _ =>
        mul_nonneg (hP.1 s hs a c) (hP.1 h hh₀.le c b))
    dsimp only [D]
    simp only [slope_def_field, sub_zero, add_sub_cancel_left, ← mul_div_assoc,
      mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib, hc₀]
    rw [div_mul_eq_mul_div, ← sub_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hck _) hw) hh₀.le
  have hmap : map (fun h : ℝ => s+h) (𝓝[>] 0) = 𝓝[>] s := by
    simpa only [add_zero] using Filter.map_add_left_nhdsGT (c := s) (a := (0 : ℝ))
  rw [← hmap, eventually_map]
  exact hstep

open AppendCarrier AppendLift

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- Projection of an actual array to its last two rows with their legality. -/
def lastPair (a : LegalState L A (d+2)) : ProjectedState (L := L) (A := A) (d := d) :=
  ⟨(canonicalTop (lowerPrefix a), canonicalTop a), (toExtended a).prop⟩

@[simp] theorem arrayLink_lastPair
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (a : LegalState L A (d+2)) :
    arrayLink Λ (lastPair a) a = Λ (canonicalTop (lowerPrefix a)) (lowerPrefix a) := by
  simp only [arrayLink_eq, lastPair, ite_true]

/-- A fixed full array can receive link mass only from its actual last pair. -/
theorem arrayLink_eq_zero_of_ne_lastPair
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (p : ProjectedState (L := L) (A := A) (d := d)) (a : LegalState L A (d+2))
    (h : p ≠ lastPair a) : arrayLink Λ p a = 0 := by
  rw [arrayLink_eq]
  split_ifs with hx
  · exact hsupport _ _ (fun hy => h (Subtype.ext (Prod.ext hy.symm hx.symm)))
  · rfl

/-- Right multiplication by the array link has an exact one-term sum. -/
theorem arrayLink_hasSum_single
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (f : ProjectedState (L := L) (A := A) (d := d) → ℝ) (a : LegalState L A (d+2)) :
    HasSum (fun p => f p * arrayLink Λ p a) (f (lastPair a) * arrayLink Λ (lastPair a) a) := by
  classical
  apply (hasSum_ite_eq (lastPair a) (f (lastPair a) * arrayLink Λ (lastPair a) a)).congr_fun
  intro p
  by_cases hp : p = lastPair a
  · simp [hp]
  · rw [ite_eq_right hp, arrayLink_eq_zero_of_ne_lastPair Λ hsupport p a hp, mul_zero]


/-- The lift preserves normalization because every supported lower prefix
has exactly one extension by the fixed upper row. -/
theorem arrayLink_countingProbability
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hΛ : ∀ y, DetStructures.CountingProbability (Λ y))
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (p : ProjectedState (L := L) (A := A) (d := d)) :
    DetStructures.CountingProbability (arrayLink Λ p) := by
  classical
  let B := {a : LegalState L A (d+1) // canonicalTop a = p.val.1}
  let attach (a : B) : Extended (L := L) (A := A) (d := d) :=
    ⟨(a.val, p.val.2), a.prop.symm ▸ p.prop⟩
  let e (a : B) := fromExtended (attach a)
  have he : Injective e := by
    intro a b hab
    apply Subtype.ext
    simpa only [e, lowerPrefix_fromExtended] using congrArg lowerPrefix hab
  have h₁ (a : LegalState L A (d+1)) (ha : a ∉ range (Subtype.val : B → _)) :
      Λ p.val.1 a = 0 :=
    hsupport _ _ (fun h => ha ⟨⟨a,h⟩,rfl⟩)
  have h₂ (a : LegalState L A (d+2)) (ha : a ∉ range e) :
      arrayLink Λ p a = 0 := by
    apply arrayLink_eq_zero_of_ne_lastPair Λ hsupport
    intro hp
    have hold : canonicalTop (lowerPrefix a) = p.val.1 :=
      congrArg (fun q : ProjectedState (L := L) (A := A) (d := d) => q.val.1) hp.symm
    have htop : p.val.2 = canonicalTop a :=
      congrArg (fun q : ProjectedState (L := L) (A := A) (d := d) => q.val.2) hp
    let b : B := ⟨lowerPrefix a,hold⟩
    have hattach : attach b = toExtended a := Subtype.ext (Prod.ext rfl htop)
    exact ha ⟨b, by rw [show e b = fromExtended (attach b) from rfl,
      hattach, fromExtended_toExtended]⟩
  have hsum := (hΛ p.val.1).2.1.hasSum
  rw [(hΛ p.val.1).2.2] at hsum
  have hsum' : HasSum (arrayLink Λ p) 1 := by
    refine (he.hasSum_iff h₂).1 ?_
    apply ((Subtype.val_injective.hasSum_iff h₁).2 hsum).congr_fun
    intro a
    simp only [comp_apply, e, arrayLink_eq, canonicalTop_fromExtended,
      lowerPrefix_fromExtended, attach, ite_true]
  refine ⟨fun a => ?_, hsum'.summable, hsum'.tsum_eq⟩
  rw [arrayLink_eq]
  split_ifs
  · exact (hΛ p.val.1).1 _
  · exact le_rfl


private theorem incoming_generator_intertwining (R : Fin (d+2) → Rates)
    (Q : Matrix (CanonicalRow L (A.size d)) (CanonicalRow L (A.size d)) ℝ)
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hgen : ∀ y a', HasSum (fun a : LegalState L A (d+1) => Λ y a *
        clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) a.val a'.val)
      (Q y (canonicalTop a') * Λ (canonicalTop a') a'))
    (p : ProjectedState (L := L) (A := A) (d := d)) (b : LegalState L A (d+2)) :
    (∑ z : Incoming R b, arrayLink Λ p z.val *
      clockGenerator L A R z.val.val b.val) =
      projectedGenerator R Q p (lastPair b) * arrayLink Λ (lastPair b) b := by
  obtain ⟨m,hleft,hright⟩ := generator_intertwining R Q Λ hsupport hgen p b
  have hsum := arrayLink_hasSum_single Λ hsupport (projectedGenerator R Q p) b
  have hz (a : LegalState L A (d+2))
      (ha : a ∉ range (Subtype.val : Incoming R b → _)) :
      arrayLink Λ p a * clockGenerator L A R a.val b.val = 0 := by
    have he : clockGenerator L A R a.val b.val = 0 := by
      by_contra hn
      exact ha ⟨⟨a, hn⟩, rfl⟩
    rw [he, mul_zero]
  have hrestrict := (Subtype.val_injective.hasSum_iff hz).2 hleft
  simpa only [tsum_fintype, comp_apply, hright.unique hsum] using hrestrict.tsum_eq

/-- The generator intertwining upgrades to the literal conservative array
semigroup. The projected pair kernel is supplied by its stochastic law and
its right generator at time zero. Both linking sums converge to the
displayed common value. -/
theorem semigroup_intertwining (R : Fin (d+2) → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (V : ∀ l, SitePotential L (R l))
    (Q : Matrix (CanonicalRow L (A.size d)) (CanonicalRow L (A.size d)) ℝ)
    (Λ : Matrix (CanonicalRow L (A.size d)) (LegalState L A (d+1)) ℝ)
    (hΛ : ∀ y, DetStructures.CountingProbability (Λ y))
    (hsupport : ∀ y a, canonicalTop a ≠ y → Λ y a = 0)
    (hgen : ∀ y a', HasSum (fun a : LegalState L A (d+1) => Λ y a *
        clockGenerator L A (fun l => R (Fin.castLE (Nat.le_succ (d+1)) l)) a.val a'.val)
      (Q y (canonicalTop a') * Λ (canonicalTop a') a'))
    (P : ℝ → ProjectedState (L := L) (A := A) (d := d) →
      ProjectedState (L := L) (A := A) (d := d) → ℝ)
    (hP : DetStructures.StochasticSemigroup P)
    (hd : ∀ p q, HasDerivWithinAt (fun h => P h p q) (projectedGenerator R Q p q) (Ioi 0) 0)
    (p : ProjectedState (L := L) (A := A) (d := d)) (t : ℝ) (ht : 0 ≤ t)
    (b : LegalState L A (d+2)) :
    HasSum (fun a => arrayLink Λ p a * minimalKernel R t a b)
      (P t p (lastPair b) * arrayLink Λ (lastPair b) b) ∧
    HasSum (fun q => P t p q * arrayLink Λ q b)
      (P t p (lastPair b) * arrayLink Λ (lastPair b) b) := by
  classical
  let u (s : ℝ) (a : LegalState L A (d+2)) := P s p (lastPair a) * arrayLink Λ (lastPair a) a
  have hul (s : ℝ) (a : LegalState L A (d+2)) :
      (∑' q, P s p q * arrayLink Λ q a) = u s a :=
    (arrayLink_hasSum_single Λ hsupport (P s p) a).tsum_eq
  have haLink := arrayLink_countingProbability Λ hΛ hsupport
  have hu (s : ℝ) (hs : 0 ≤ s) : DetStructures.CountingProbability (u s) := by
    simpa only [hul] using DetStructures.countingProbability_mixture
      (K := arrayLink Λ) (w := P s p) ⟨hP.1 s hs p, hP.2.1 s hs p⟩ haLink
  have hu₀ (a : LegalState L A (d+2)) : u 0 a = arrayLink Λ p a := by
    change P 0 p (lastPair a) * arrayLink Λ (lastPair a) a = arrayLink Λ p a
    rw [hP.2.2.1]
    by_cases hp : p = lastPair a
    · rw [hp]
      simp only [DetStructures.delta, ite_true, one_mul]
    · rw [arrayLink_eq_zero_of_ne_lastPair Λ hsupport p a hp]
      simp only [DetStructures.delta, ite_eq_right hp, zero_mul]
  have hc (a : LegalState L A (d+2)) : ContinuousOn (fun s => u s a) (Ici 0) :=
    (stochastic_entry_continuousOn hP p (lastPair a) (hd p p).continuousWithinAt).mul
      continuousOn_const
  have hforward (s : ℝ) (hs : 0 ≤ s) (a : LegalState L A (d+2)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in 𝓝[>] s,
        (∑ z : Incoming R a, u s z.val * clockGenerator L A R z.val.val a.val) - ε <
        slope (fun h => u h a) s r := by
    let C : Finset (ProjectedState (L := L) (A := A) (d := d)) :=
      insert (lastPair a) (Finset.univ.image (fun z : Incoming R a => lastPair z.val))
    have ha₁ : lastPair a ∈ C := Finset.mem_insert_self _ _
    have hz₁ (z : Incoming R a) : lastPair z.val ∈ C :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ z))
    have hmatch :
        (∑ q ∈ C, P s p q * projectedGenerator R Q q (lastPair a)) * arrayLink Λ (lastPair a) a =
        ∑ z : Incoming R a, u s z.val * clockGenerator L A R z.val.val a.val := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]
      simp_rw [← incoming_generator_intertwining R Q Λ hsupport hgen, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_eq_single_of_mem (lastPair z.val) (hz₁ z)]
      · simp only [u, mul_assoc]
      · intro q _ hq
        rw [arrayLink_eq_zero_of_ne_lastPair Λ hsupport q z.val hq, zero_mul, mul_zero]
    have hweight := (haLink (lastPair a)).1 a
    simpa only [hmatch] using stochastic_entry_forward_slope hP
      (projectedGenerator R Q) p (lastPair a) C ha₁ (fun q _ => hd q (lastPair a))
      s hs (arrayLink Λ (lastPair a) a) hweight ε hε
  have hsum := minimalKernel_mixture_eq_of_forward_slope R hR V u hu hc hforward t ht b
  simp only [hu₀] at hsum
  have hmin := minimalKernel_stochasticSemigroup (A := A) R hR V
  have hh : Summable (fun a => arrayLink Λ p a * minimalKernel R t a b) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg ((haLink p).1 a) (hmin.1 t ht a b))
      (fun a => mul_le_of_le_one_right ((haLink p).1 a) (stochastic_entry_le_one hmin t ht a b))
      (haLink p).2.1
  refine ⟨?_, arrayLink_hasSum_single Λ hsupport (P t p) b⟩
  change HasSum (fun a => arrayLink Λ p a * minimalKernel R t a b) (u t b)
  rw [hsum]
  exact hh.hasSum

#print axioms semigroup_intertwining

end KM.GeneralGibbs.AppendTransfer
