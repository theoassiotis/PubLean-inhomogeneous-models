module

public import KM.Graphical.BlockRawQuiet
public import KM.Graphical.NaturalDualFiniteLaw
public import KM.Graphical.SharedKilledGenerator

/-! The infinitesimal law for finitely many observations of a common
graphical flow. Only rates in a finite box enter the first-order term. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Filter Set
open scoped BigOperators NNReal ENNReal

namespace KM.Graphical.BlockFirstJump
open InfiniteFlow LocalJumpLaw FiniteGraphicalExpansion

private theorem case_zero_count (R : Rates) (S : Finset ℤ) (t : ℝ)
    {i : RingCase S} {ω : Sample} (h : ω ∈ caseEvent R S t i)
    (c : Channel) (hc : c ∈ channels S) (hne : ∀ a, i = some a → c ≠ a.val) :
    channelCount R t c ω = 0 := by
  cases i with
  | none => exact h c hc
  | some a =>
    have hh := h c hc
    rwa [ite_eq_right (hne a rfl)] at hh

private theorem box_channel (B : ℕ) {u : ℤ} (h : u ∈ Icc (-(B : ℤ)) (B : ℤ))
    (dir : Direction) : (u, dir) ∈ channels (box B) :=
  Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h, Finset.mem_univ _⟩

/-- An interior start has its exact zero- or one-ring value in the infinite
flow. When the sole ring is an outward boundary ring, every interior
start stays fixed. -/
theorem flow_caseValue (R : Rates) (B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (hx : x ∈ Ioo (-(B : ℤ)) (B : ℤ)) (i : RingCase (box B)) :
    ∀ᵐ ω ∂law R, ω ∈ caseEvent R (box B) t i → flow R 0 t x ω = caseValue (box B) x i := by
  have hB : -(B : ℤ) ≤ (B : ℤ) := by omega
  have hx' : x ∈ Icc (-(B : ℤ)) (B : ℤ) := ⟨hx.1.le,hx.2.le⟩
  let lo : Channel := (-(B : ℤ), .left)
  let hi : Channel := ((B : ℤ), .right)
  have hlo : lo ∈ channels (box B) := box_channel B ⟨le_rfl,hB⟩ _
  have hhi : hi ∈ channels (box B) := box_channel B ⟨hB,le_rfl⟩ _
  filter_upwards [ae_noSimultaneous R, caseEvent_value R (box B) t ht x i] with ω hω hv hcase
  by_cases hedge : ∃ a, i = some a ∧ (a.val = lo ∨ a.val = hi)
  · obtain ⟨a,hi',ha⟩ := hedge
    have hn : x ≠ a.val.1 := by
      rcases ha with h | h
      · have hz : a.val.1 = -(B : ℤ) := congrArg Prod.fst h
        exact fun e => (ne_of_gt hx.1) (e.trans hz)
      · have hz : a.val.1 = (B : ℤ) := congrArg Prod.fst h
        exact fun e => (ne_of_lt hx.2) (e.trans hz)
    have hz (dir : Direction) : channelCount R t (x,dir) ω = 0 :=
      case_zero_count R _ t hcase _ (box_channel B hx' dir) (by
        intro b hb he
        have hb' : a = b := Option.some.inj (hi'.symm.trans hb)
        exact hn (congrArg Prod.fst (he.trans (congrArg Subtype.val hb').symm)))
    rw [flow_eq_self_of_noOutgoing hω (quietAt_noOutgoing ⟨hz _, hz _⟩), hi']
    simp [caseValue, FiniteArrows.update, hn]
  · have hz (c : Channel) (hc : c ∈ channels (box B)) (hed : c = lo ∨ c = hi) :
        channelCount R t c ω = 0 :=
      case_zero_count R _ t hcase c hc (fun a ha he =>
        hedge ⟨a,ha,he ▸ hed⟩)
    rw [flow_eq_finite_interval hω hx'
      (fun v hv' hvt => zero_count_no_arrow R t lo ω (hz lo hlo (Or.inl rfl)) v hv' hvt)
      (fun v hv' hvt => zero_count_no_arrow R t hi ω (hz hi hhi (Or.inr rfl)) v hv' hvt)]
    exact hv hcase

/-- Event specified by predicates of finitely many positions from the
same graphical flow. -/
def profileEvent {I : Type*} (R : Rates) (x : I → ℤ)
    (P : (I → ℤ) → Prop) (t : ℝ) : Set Sample :=
  {ω | P (fun i => flow R 0 t (x i) ω)}

def profileGenerator {I : Type*} (R : Rates) (B : ℕ) (x : I → ℤ)
    (P : (I → ℤ) → Prop) : ℝ :=
  ∑ i : RingCase (box B), if P (fun j => caseValue (box B) (x j) i) then
    caseDerivative R (box B) i else 0

private def profileLeading {I : Type*} (R : Rates) (B : ℕ) (x : I → ℤ)
    (P : (I → ℤ) → Prop) (t : ℝ) : ℝ :=
  ∑ i : RingCase (box B), if P (fun j => caseValue (box B) (x j) i) then
    caseWeight R (box B) t i else 0

private theorem profile_probability_error {I : Type*} [Fintype I]
    (R : Rates) (hR : ∀ u dir, 0 ≤ channelRate R u dir)
    (B : ℕ) (x : I → ℤ) (hx : ∀ i, x i ∈ Ioo (-(B : ℤ)) (B : ℤ))
    (P : (I → ℤ) → Prop) (t : ℝ) (ht : 0 ≤ t) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ remainderBound R (box B) t ∧
      (law R).real (profileEvent R x P t) = profileLeading R B x P t + r := by
  let f (v : I → ℤ) : ℤ := if P v then 1 else 0
  let F (ω : Sample) : ℤ := f (fun j => flow R 0 t (x j) ω)
  have hF : Measurable F := (measurable_of_countable f).comp
    (Measurable.of_eval fun _ => flow_measurable _ _ _ _)
  let v (i : RingCase (box B)) := f (fun j => caseValue (box B) (x j) i)
  have hv (i : RingCase (box B)) : ∀ᵐ ω ∂law R, ω ∈ caseEvent R (box B) t i → F ω = v i := by
    have h := ae_all_iff.mpr (fun j : I => flow_caseValue R B t ht (x j) (hx j) i)
    filter_upwards [h] with ω hω hcase
    exact congrArg f (funext fun j => hω j hcase)
  obtain ⟨r,hr,hrb,he⟩ := finite_partition_error (law R) F hF
    (caseEvent R (box B) t) (caseEvent_measurable R (box B) t)
    (caseEvent_disjoint R (box B) t) v hv 1
  simp_rw [NaturalDualFiniteLaw.caseEvent_weight R hR (box B) t ht] at hrb he
  rw [sum_caseWeight] at hrb
  have hset : {ω | F ω = 1} = profileEvent R x P t := by
    ext ω
    by_cases h : P (fun j => flow R 0 t (x j) ω) <;> simp [F, f, profileEvent, h]
  rw [hset] at he
  have hivi (i : RingCase (box B)) : v i = 1 ↔ P (fun j => caseValue (box B) (x j) i) := by
    by_cases h : P (fun j => caseValue (box B) (x j) i) <;> simp [v, f, h]
  simp_rw [hivi] at he
  exact ⟨r,hr,hrb,he⟩

theorem profileProbability_hasDerivWithinAt_zero {I : Type*} [Fintype I]
    (R : Rates) (hR : ∀ u dir, 0 ≤ channelRate R u dir)
    (B : ℕ) (x : I → ℤ) (hx : ∀ i, x i ∈ Ioo (-(B : ℤ)) (B : ℤ))
    (P : (I → ℤ) → Prop) :
    HasDerivWithinAt (fun t => (law R).real (profileEvent R x P t))
      (profileGenerator R B x P) (Ici 0) 0 := by
  have hleading : HasDerivAt (profileLeading R B x P) (profileGenerator R B x P) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    by_cases h : P (fun j => caseValue (box B) (x j) i)
    · simpa only [h,ite_true] using caseWeight_hasDerivAt_zero R (box B) i
    · simpa only [h,ite_false] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  apply hasDerivWithinAt_of_error_bound _ _ (remainderBound R (box B)) _
    hleading (remainderBound_hasDerivAt_zero R (box B)) (by simp [remainderBound])
  · obtain ⟨r,hr,hrb,he⟩ := profile_probability_error R hR B x hx P 0 le_rfl
    have hrle : r ≤ 0 := by simpa [remainderBound] using hrb
    simpa only [le_antisymm hrle hr,add_zero] using he
  · intro t ht
    obtain ⟨r,hr,hrb,he⟩ := profile_probability_error R hR B x hx P t ht
    rw [he]
    simpa only [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hr] using hrb

/-- The signed single-channel form of the first-order coefficient. Channels
outside the starting sites cancel pointwise, even if they lie in the box. -/
theorem profileGenerator_eq_channel_sum {I : Type*}
    (R : Rates) (B : ℕ) (x : I → ℤ) (P : (I → ℤ) → Prop) :
    profileGenerator R B x P =
      ∑ c : {c : Channel // c ∈ channels (box B)},
        channelRate R c.val.1 c.val.2 *
          ((if P (fun j => FiniteArrows.update ⟨c.val.1,c.val.2⟩ (x j)) then 1 else 0) -
            (if P x then 1 else 0)) := by
  rw [profileGenerator, Fintype.sum_option]
  simp only [caseValue, caseDerivative]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum : (∑ c : {c : Channel // c ∈ channels (box B)},
      channelRate R c.val.1 c.val.2) = totalRate R (box B) :=
    Finset.sum_coe_sort (channels (box B)) (fun c => channelRate R c.1 c.2)
  rw [hsum]
  have he (c : {c : Channel // c ∈ channels (box B)}) :
      channelRate R c.val.1 c.val.2 *
        (if P (fun j => FiniteArrows.update ⟨c.val.1,c.val.2⟩ (x j)) then 1 else 0) =
      if P (fun j => FiniteArrows.update ⟨c.val.1,c.val.2⟩ (x j)) then
        channelRate R c.val.1 c.val.2 else 0 := by split_ifs <;> simp
  simp_rw [he]
  split_ifs <;> ring

theorem exists_interior {I : Type*} [Fintype I] (x : I → ℤ) :
    ∃ B : ℕ, ∀ i, x i ∈ Ioo (-(B : ℤ)) (B : ℤ) := by
  let D := Finset.univ.sup fun i : I => (x i).natAbs
  refine ⟨D+1,fun i => ?_⟩
  have hn : (x i).natAbs ≤ D := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  have hn' : ((x i).natAbs : ℤ) ≤ (D : ℤ) := by exact_mod_cast hn
  have hu : x i ≤ ((x i).natAbs : ℤ) := Int.le_natAbs
  have hl : -(x i) ≤ ((x i).natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(x i)))
  change -((D+1 : ℕ) : ℤ) < x i ∧ x i < ((D+1 : ℕ) : ℤ)
  omega

/-- Select one finite box strictly containing the finitely many flow starts. -/
def profileBox {I : Type*} [Fintype I] (x : I → ℤ) : ℕ :=
  Classical.choose (exists_interior x)

theorem mem_profileBox {I : Type*} [Fintype I] (x : I → ℤ) (i : I) :
    x i ∈ Ioo (-(profileBox x : ℤ)) (profileBox x : ℤ) :=
  Classical.choose_spec (exists_interior x) i

open BlockKernels BlockFlowProbability NaturalProperFlow

/-- The lower coordinate is tested at the two endpoints of its inverse cut. -/
def upProfileStarts {R : Rates} {n : ℕ} (a : UpState R n) :
    Fin (n+1) ⊕ (Fin n × Bool) → ℤ :=
  Sum.elim (rowInt a.x) (fun j => if j.2 then rowInt a.y j.1 + 1 else rowInt a.y j.1)

def upProfileTest {R : Rates} {n : ℕ} (b : UpState R n)
    (f : Fin (n+1) ⊕ (Fin n × Bool) → ℤ) : Prop :=
  (∀ i, f (.inl i) = rowInt b.x i) ∧
    ∀ j, f (.inr (j,false)) ≤ rowInt b.y j ∧ rowInt b.y j < f (.inr (j,true))

def sameProfileStarts {R : Rates} {n : ℕ} (a : SameState R n) :
    Fin n ⊕ (Fin n × Bool) → ℤ :=
  Sum.elim (rowInt a.x) (fun j => if j.2 then rowInt a.y j.1 - 1 else rowInt a.y j.1)

def sameProfileTest {R : Rates} {n : ℕ} (b : SameState R n)
    (f : Fin n ⊕ (Fin n × Bool) → ℤ) : Prop :=
  (∀ i, f (.inl i) = rowInt b.x i) ∧
    ∀ j, rowInt b.y j ≤ f (.inr (j,false)) ∧ f (.inr (j,true)) < rowInt b.y j

theorem upEvent_ae_profileEvent (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a b : UpState R n) (t : ℝ) (ht : 0 ≤ t) :
    upEvent R 0 t a b =ᵐ[law R] profileEvent R (upProfileStarts a) (upProfileTest b) t := by
  filter_upwards [ae_admissible_properGood R hA] with ω hg
  apply propext
  rw [upEvent_iff hg 0 t le_rfl ht a b]
  rfl

theorem sameEvent_ae_profileEvent (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a b : SameState R n) (t : ℝ) (ht : 0 ≤ t) :
    sameEvent R 0 t a b =ᵐ[law (dualRates R)]
      profileEvent (dualRates R) (sameProfileStarts a) (sameProfileTest b) t := by
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hg
  apply propext
  rw [sameEvent_iff hg 0 t le_rfl ht a b]
  rfl

/-- Raw generator of (16) on the live carrier. The backward-row weight
is the ratio of the terminal and initial reversible weights. -/
def upRawGenerator (R : Rates) {n : ℕ} (a b : UpState R n) : ℝ :=
  (upWeight R b / upWeight R a) *
    profileGenerator R (profileBox (upProfileStarts a)) (upProfileStarts a) (upProfileTest b)

/-- Raw generator of (19) on the live carrier. The driver is the killed
dual flow, with the original reversible weight on the lower row. -/
def sameRawGenerator (R : Rates) {n : ℕ} (a b : SameState R n) : ℝ :=
  (sameWeight R b / sameWeight R a) *
    profileGenerator (dualRates R) (profileBox (sameProfileStarts a))
      (sameProfileStarts a) (sameProfileTest b)

theorem upKernel_hasDerivWithinAt_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a b : UpState R n) :
    HasDerivWithinAt (fun t => upKernel R t a b) (upRawGenerator R a b) (Ici 0) 0 := by
  have hn : ∀ u dir, 0 ≤ channelRate R u dir := SharedKilledGenerator.active_channel_nonneg R hA.1 false
  have hd := (profileProbability_hasDerivWithinAt_zero R hn _ _ (mem_profileBox (upProfileStarts a))
    (upProfileTest b)).const_mul (upWeight R b / upWeight R a)
  change HasDerivWithinAt _ (upRawGenerator R a b) (Ici 0) 0 at hd
  have he (t : ℝ) (ht : 0 ≤ t) :
      upKernel R t a b = upWeight R b / upWeight R a *
        (law R).real (profileEvent R (upProfileStarts a) (upProfileTest b) t) := by
    calc
      _ = upJointKernel R 0 t a b := BlockFlowDifferences.upKernel_eq_upJointKernel R hA ⟨t,ht⟩ a b
      _ = _ := by rw [upJointKernel, ← measureReal_def,
        measureReal_congr (upEvent_ae_profileEvent R hA a b t ht)]
  exact hd.congr (fun t ht => he t ht) (he 0 le_rfl)

theorem sameKernel_hasDerivWithinAt_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a b : SameState R n) :
    HasDerivWithinAt (fun t => sameKernel R t a b) (sameRawGenerator R a b) (Ici 0) 0 := by
  have hn : ∀ u dir, 0 ≤ channelRate (dualRates R) u dir :=
    SharedKilledGenerator.active_channel_nonneg R hA.1 true
  have hd := (profileProbability_hasDerivWithinAt_zero _ hn _ _
    (mem_profileBox (sameProfileStarts a)) (sameProfileTest b)).const_mul (sameWeight R b / sameWeight R a)
  change HasDerivWithinAt _ (sameRawGenerator R a b) (Ici 0) 0 at hd
  have he (t : ℝ) (ht : 0 ≤ t) :
      sameKernel R t a b = sameWeight R b / sameWeight R a *
        (law (dualRates R)).real (profileEvent (dualRates R) (sameProfileStarts a) (sameProfileTest b) t) := by
    calc
      _ = sameJointKernel R 0 t a b := BlockFlowDifferences.sameKernel_eq_sameJointKernel R hA ⟨t,ht⟩ a b
      _ = _ := by rw [sameJointKernel, ← measureReal_def,
        measureReal_congr (sameEvent_ae_profileEvent R hA a b t ht)]
  exact hd.congr (fun t ht => he t ht) (he 0 le_rfl)

/-- The generator of the actual two-level Doob tilt. On the diagonal the
time normalization contributes the term `-c`. -/
def tiltGenerator {α : Type*} (Q : α → α → ℝ) (h : α → ℝ)
    (c : ℝ) (a b : α) : ℝ :=
  (h b / h a) * Q a b - c * DetStructures.delta a b

theorem doobKernel_hasDerivWithinAt_zero {α : Type*} (K : ℝ → α → α → ℝ)
    (Q : α → α → ℝ) (h : α → ℝ) (c : ℝ) (a b : α) (ha : h a ≠ 0)
    (hz : K 0 a b = DetStructures.delta a b)
    (hd : HasDerivWithinAt (fun t => K t a b) (Q a b) (Ici 0) 0) :
    HasDerivWithinAt (fun t => BlockDoobProjectionAlgebra.kernel K h c t a b)
      (tiltGenerator Q h c a b) (Ici 0) 0 := by
  classical
  have he : HasDerivAt (fun t : ℝ => Real.exp (-c*t)) (-c) 0 := by
    simpa only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] using
      (HasDerivAt.const_mul (-c) (hasDerivAt_id (0 : ℝ))).exp
  have H := he.hasDerivWithinAt.mul (hd.const_mul (h b / h a))
  have hδ : (h b / h a) * DetStructures.delta a b = DetStructures.delta a b := by
    by_cases hex : a = b
    · subst b
      simp [DetStructures.delta,div_self ha]
    · simp [DetStructures.delta,hex]
  have hf (t : ℝ) : BlockDoobProjectionAlgebra.kernel K h c t a b =
      Real.exp (-c * t) * ((h b / h a) * K t a b) := by
    unfold BlockDoobProjectionAlgebra.kernel DoobTransform.scale
    ring
  simp only [hz,hδ, mul_zero, Real.exp_zero, one_mul] at H
  simp_rw [hf]
  convert H using 1
  simp only [tiltGenerator]
  ring

open BlockDoobProjection

theorem upKernelH_hasDerivWithinAt_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y) (c : ℝ) (a b : UpState R n) :
    HasDerivWithinAt (fun t => upKernelH R h c t a b)
      (tiltGenerator (upRawGenerator R) (h ∘ UpState.y) c a b) (Ici 0) 0 := by
  apply doobKernel_hasDerivWithinAt_zero (upKernel R) (upRawGenerator R) (h ∘ UpState.y) c a b (hh a.y).ne'
  · classical
    simpa only [DetStructures.delta] using BlockFlowDifferences.upKernel_zero R hA a b
  · exact upKernel_hasDerivWithinAt_zero R hA a b

theorem sameKernelH_hasDerivWithinAt_zero (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ y, 0 < h y) (c : ℝ) (a b : SameState R n) :
    HasDerivWithinAt (fun t => sameKernelH R h c t a b)
      (tiltGenerator (sameRawGenerator R) (h ∘ SameState.y) c a b) (Ici 0) 0 := by
  apply doobKernel_hasDerivWithinAt_zero (sameKernel R) (sameRawGenerator R) (h ∘ SameState.y) c a b (hh a.y).ne'
  · classical
    simpa only [DetStructures.delta] using BlockFlowDifferences.sameKernel_zero R hA a b
  · exact sameKernel_hasDerivWithinAt_zero R hA a b

end KM.Graphical.BlockFirstJump
