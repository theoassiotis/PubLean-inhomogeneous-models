module

public import KM.Graphical.NaturalDualFiniteLaw

/-! Actual finite shared-clock rows on the live ordered chamber.
Both half-line parities and the bilateral lattice use the same clock law.
The half-line cemetery is excluded by the live-state type. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.Operator
namespace KM.Graphical.SharedKilledFinite
open ClockRenewal ClockPastFuture FlowShift FiniteFlow InfiniteFlow FiniteGraphicalLaw
open FiniteGraphicalExpansion LocalJumpLaw

abbrev Live (R : Rates) (n B : ℕ) := {a : BoxConfig n B // validConfig R (boxConfig a)}

noncomputable instance liveFintype (R : Rates) (n B : ℕ) :
    Fintype (Live R n B) := Fintype.ofFinite _

def liveRow {R : Rates} {n B : ℕ} (a : Live R n B) : Fin n → ℤ :=
  boxConfig a.val

theorem liveRow_injective (R : Rates) (n B : ℕ) :
    Function.Injective (liveRow (R := R) (n := n) (B := B)) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact boxSite_injective B (congrFun h i)

def Safe (R : Rates) (B : ℕ) {n : ℕ} (x : Fin n → ℤ) : Prop :=
  validConfig R x ∧ ∀ i, x i ∈ box B

theorem safe_iff_exists_live (R : Rates) (B : ℕ) {n : ℕ} (z : Fin n → ℤ) :
    Safe R B z ↔ ∃ b : Live R n B, liveRow b = z := by
  constructor
  · rintro ⟨hz, hb⟩
    choose b h using fun i => boxSite_surjective B (hb i)
    have he : boxConfig b = z := funext h
    exact ⟨⟨b, he.symm ▸ hz⟩, he⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b.property, fun i => boxSite_mem _ (b.val i)⟩

/-- All labels follow the same actual finite clock sample. -/
def row (R : Rates) (B : ℕ) {n : ℕ} (s t : ℝ) (x : Fin n → ℤ)
    (ω : Sample) : Fin n → ℤ :=
  fun i => finite R (box B) s t (x i) ω

theorem row_measurable (R : Rates) (B : ℕ) {n : ℕ} (s t : ℝ) (x : Fin n → ℤ) :
    Measurable (row R B s t x) :=
  Measurable.of_eval fun i => finite_measurable R (box B) s t (x i)

theorem row_comp {R : Rates} {B n : ℕ} {ω : Sample} (hn : NoSimultaneous R ω)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (x : Fin n → ℤ) :
    row R B s t x ω = row R B u t (row R B s u x ω) ω :=
  funext fun i => finite_comp hn (box B) hsu hut (x i)

theorem finite_fixes_nonlive (R : Rates) (sites : Finset ℤ) {x : ℤ}
    (hx : ¬ InLattice R.lattice x) (s t : ℝ) (ω : Sample) :
    finite R sites s t x ω = x := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  apply run_fixes_avoided
  intro c hc hcx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  obtain ⟨future, k, hk⟩ := ((mem_siteEvents_iff R sites s t ω a).mp ha).2.2.2
  have hzero : channelRate R a.2.site a.2.direction = 0 := by
    simp [channelRate, hcx, hx]
  simp [arrowTime, hzero] at hk

/-- A shared row can only enter the live strict chamber from another live
strict row, since crossings are impossible, coalescence is permanent, and
non-live sites and exited sites are fixed by the finite driver. -/
theorem safe_of_row_safe (R : Rates) (B : ℕ) {n : ℕ} (s t : ℝ)
    (x : Fin n → ℤ) (ω : Sample) (h : Safe R B (row R B s t x ω)) :
    Safe R B x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    exact lt_of_not_ge (fun hji =>
      (not_le_of_gt (h.1.1 hij)) (finite_monotone R (box B) s t ω hji))
  · intro i
    by_contra hi
    have he : row R B s t x ω i = x i := finite_fixes_nonlive R (box B) hi s t ω
    exact hi (he ▸ h.1.2 i)
  · intro i
    by_contra hi
    have he : row R B s t x ω i = x i := finite_fixes_outside R (box B) hi s t ω
    exact hi (he ▸ h.2 i)

/-- A live strict terminal row in the finite shared driver is equivalent to
the same endpoint with survival throughout the entire closed horizon. -/
theorem row_endpoint_iff_survival {R : Rates} {B n : ℕ} {ω : Sample}
    (hn : NoSimultaneous R ω) {t : ℝ} (_ht : 0 ≤ t)
    (x : Fin n → ℤ) (b : Live R n B) :
    row R B 0 t x ω = liveRow b ↔
      row R B 0 t x ω = liveRow b ∧ ∀ u, 0 ≤ u → u ≤ t → Safe R B (row R B 0 u x ω) := by
  have hsafe : Safe R B (liveRow b) := (safe_iff_exists_live R B _).mpr ⟨b,rfl⟩
  refine ⟨fun h => ⟨h, fun u hu hut => ?_⟩, And.left⟩
  apply safe_of_row_safe R B u t _ ω
  rw [← row_comp hn hu hut, h]
  exact hsafe

def endpoint (R : Rates) {n B : ℕ} (t : ℝ) (a b : Live R n B) : Set Sample :=
  {ω | row R B 0 t (liveRow a) ω = liveRow b}

theorem endpoint_measurable (R : Rates) {n B : ℕ} (t : ℝ) (a b : Live R n B) :
    MeasurableSet (endpoint R t a b) :=
  (row_measurable R B 0 t (liveRow a)) (measurableSet_singleton (liveRow b))

def mass (R : Rates) {n B : ℕ} (t : ℝ) (a b : Live R n B) : ℝ≥0∞ :=
  law R (endpoint R t a b)

def kernel (R : Rates) (n B : ℕ) (t : ℝ) : Matrix (Live R n B) (Live R n B) ℝ :=
  fun a b => (mass R t a b).toReal

theorem kernel_apply (R : Rates) {n B : ℕ} (t : ℝ) (a b : Live R n B) :
    kernel R n B t a b = (law R).real (endpoint R t a b) := rfl

@[simp] theorem kernel_zero (R : Rates) (n B : ℕ) : kernel R n B 0 = 1 := by
  ext a b
  have h (ω : Sample) : row R B 0 0 (liveRow a) ω = liveRow a := by
    funext i
    exact finite_same_time R (box B) 0 (liveRow a i) ω
  simp only [kernel_apply, endpoint, h, Matrix.one_apply]
  by_cases he : a = b
  · simp [he]
  · have hn : liveRow a ≠ liveRow b := fun h => he (liveRow_injective R n B h)
    simp [he, hn]

/-- The future random map on integer rows, obtained by applying the same
scalar flow map in every coordinate. -/
def futureRowMap (R : Rates) (B n : ℕ) (s t : ℝ≥0) (ω : Sample) (x : Fin n → ℤ) :
    Fin n → ℤ := row R B s ((s : ℝ)+t) x ω

theorem futureRowMap_measurable (R : Rates) (B n : ℕ) (s t : ℝ≥0) :
    Measurable (futureRowMap R B n s t) :=
  Measurable.of_eval fun x => row_measurable R B s ((s : ℝ)+t) x

theorem pastField_indep_futureRowMap (R : Rates) (B n : ℕ) (s t : ℝ≥0) :
    IndepFun (pastField s) (futureRowMap R B n s t) (law R) := by
  let liftMap : (ℤ → ℤ) → ((Fin n → ℤ) → (Fin n → ℤ)) := fun f x i => f (x i)
  have hm : Measurable liftMap :=
    Measurable.of_eval fun x => Measurable.of_eval fun i => measurable_pi_apply (x i)
  exact (pastField_indep_futureFiniteMap R (box B) s t).comp measurable_id hm

theorem future_row_mass (R : Rates) (B : ℕ) {n : ℕ} (s t : ℝ≥0) (x y : Fin n → ℤ) :
    law R {ω | row R B s ((s : ℝ)+t) x ω = y} =
      law R {ω | row R B 0 t x ω = y} := by
  have he : row R B 0 t x ∘ futureSample s =ᵐ[law R] row R B s ((s : ℝ)+t) x := by
    filter_upwards [ae_noSimultaneous R,ae_all_good R] with ω hn hg
    funext i
    simpa only [Function.comp_def,row,add_zero] using
      (finite_translation (s := (s : ℝ)) (a := (0 : ℝ)) (b := (t : ℝ))
        s.2 (show (0 : ℝ) ≤ 0 by rfl) hg hn (box B) (x i))
  have hmap : (law R).map (row R B 0 t x ∘ futureSample s) =
      (law R).map (row R B s ((s : ℝ)+t) x) := Measure.map_congr he
  rw [← Measure.map_map (row_measurable R B 0 t x) (futureSample_measurable s),
    map_futureSample R (s := (s : ℝ)) s.2] at hmap
  have h := congrArg (fun μ : Measure (Fin n → ℤ) => μ {y}) hmap.symm
  simpa only [Measure.map_apply (row_measurable R B 0 t x) (measurableSet_singleton y),
    Measure.map_apply (row_measurable R B s ((s : ℝ)+t) x) (measurableSet_singleton y),
    Set.preimage, Set.mem_singleton_iff] using h

/-- The CK identity discards unsafe intermediate rows using the actual
deterministic no-reentry property. -/
theorem mass_comp (R : Rates) {n B : ℕ} (s t : ℝ≥0) (a b : Live R n B) :
    mass R ((s : ℝ)+t) a b = ∑ c : Live R n B, mass R s a c * mass R t c b := by
  let Y : (Index → PastTime s → ℕ) → (Fin n → ℤ) :=
    fun p i => finiteEndpointFactor R (box B) s (liveRow a i) p
  have hY : Measurable Y :=
    Measurable.of_eval fun i => finiteEndpointFactor_measurable R (box B) s (liveRow a i)
  have hYae : Y ∘ pastField s =ᵐ[law R] row R B 0 s (liveRow a) := by
    have hy : ∀ᵐ ω ∂law R, ∀ i : Fin n,
        finiteEndpointFactor R (box B) s (liveRow a i) (pastField s ω) =
          finite R (box B) 0 s (liveRow a i) ω :=
      ae_all_iff.mpr (fun i => ae_finiteEndpointFactor R (box B) s (liveRow a i))
    filter_upwards [hy] with ω hω
    exact funext hω
  have hi := (pastField_indep_futureRowMap R B n s t).comp hY measurable_id
  have hmass := RandomMapComposition.endpoint_mass (law R) (Y ∘ pastField s)
    (futureRowMap R B n s t) (hY.comp (pastField_measurable s))
    (futureRowMap_measurable R B n s t) hi (liveRow b)
  have hleft : {ω | futureRowMap R B n s t ω ((Y ∘ pastField s) ω) = liveRow b} =ᵐ[law R]
      endpoint R ((s : ℝ)+t) a b := by
    filter_upwards [hYae, ae_noSimultaneous R] with ω hω hn
    change (row R B s ((s : ℝ)+t) ((Y ∘ pastField s) ω) ω = liveRow b) =
      (row R B 0 ((s : ℝ)+t) (liveRow a) ω = liveRow b)
    have hc : row R B 0 ((s : ℝ)+t) (liveRow a) ω =
        row R B s ((s : ℝ)+t) (row R B 0 s (liveRow a) ω) ω :=
      row_comp (B := B) hn s.2 (le_add_of_nonneg_right t.2) (liveRow a)
    rw [hω, ← hc]
  have hright (z : Fin n → ℤ) :
      law R {ω | (Y ∘ pastField s) ω = z} = law R {ω | row R B 0 s (liveRow a) ω = z} := by
    apply measure_congr
    filter_upwards [hYae] with ω hω
    simp only [hω]
  rw [mass, ← measure_congr hleft, hmass]
  simp_rw [hright]
  let e : Live R n B ↪ (Fin n → ℤ) := ⟨liveRow, liveRow_injective R n B⟩
  rw [tsum_eq_sum (s := Finset.univ.map e)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro c _
    change _ * law R {ω | row R B s ((s : ℝ)+t) (liveRow c) ω = liveRow b} = _
    rw [future_row_mass]
    rfl
  · intro z hz
    have hns : ¬ Safe R B z := by
      intro h
      obtain ⟨c, rfl⟩ := (safe_iff_exists_live R B z).mp h
      exact hz (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩)
    have hempty : {ω | futureRowMap R B n s t ω z = liveRow b} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hw
      change row R B s ((s : ℝ)+t) z ω = liveRow b at hw
      have hb : Safe R B (row R B s ((s : ℝ)+t) z ω) := by
        rw [hw]
        exact (safe_iff_exists_live R B _).mpr ⟨b,rfl⟩
      exact hns (safe_of_row_safe R B _ _ _ ω hb)
    simp only [hempty, measure_empty, mul_zero]

theorem kernel_comp (R : Rates) (n B : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    kernel R n B (s+t) = kernel R n B s * kernel R n B t := by
  ext a b
  change (mass R (s+t) a b).toReal = ∑ c : Live R n B, (mass R s a c).toReal * (mass R t c b).toReal
  have hc : mass R (s+t) a b = ∑ c : Live R n B, mass R s a c * mass R t c b :=
    mass_comp R ⟨s,hs⟩ ⟨t,ht⟩ a b
  rw [hc, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro c hc
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Actual derivative contributions from each source arrow. The identity
subtraction retains loss when an arrow leaves the living ordered chamber. -/
def arrowGenerator (R : Rates) (n B : ℕ) : Matrix (Live R n B) (Live R n B) ℝ :=
  fun a b => ∑ c ∈ channels (box B), channelRate R c.1 c.2 *
    ((if (fun i => FiniteArrows.update ⟨c.1,c.2⟩ (boxConfig a.val i)) =
        boxConfig b.val then 1 else 0) - (if a = b then 1 else 0))

def caseRow (B : ℕ) {n : ℕ} (x : Fin n → ℤ) (c : RingCase (box B)) : Fin n → ℤ :=
  fun i => caseValue (box B) (x i) c

theorem caseEvent_row (R : Rates) (B : ℕ) {n : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x : Fin n → ℤ) (c : RingCase (box B)) :
    ∀ᵐ ω ∂law R, ω ∈ caseEvent R (box B) t c → row R B 0 t x ω = caseRow B x c := by
  have h : ∀ᵐ ω ∂law R, ∀ i : Fin n, ω ∈ caseEvent R (box B) t c →
      finite R (box B) 0 t (x i) ω = caseValue (box B) (x i) c :=
    ae_all_iff.mpr (fun i => caseEvent_value R (box B) t ht (x i) c)
  filter_upwards [h] with ω hω hw
  exact funext (fun i => hω i hw)

def caseMatrix (R : Rates) (n B : ℕ) (c : RingCase (box B)) :
    Matrix (Live R n B) (Live R n B) ℝ :=
  fun a b => if caseRow B (liveRow a) c = liveRow b then 1 else 0

def leadingMatrix (R : Rates) (n B : ℕ) (t : ℝ) : Matrix (Live R n B) (Live R n B) ℝ :=
  ∑ c : RingCase (box B), caseWeight R (box B) t c • caseMatrix R n B c

theorem leadingMatrix_apply (R : Rates) {n B : ℕ} (t : ℝ) (a b : Live R n B) :
    leadingMatrix R n B t a b =
      ∑ c : RingCase (box B), if caseRow B (liveRow a) c = liveRow b then caseWeight R (box B) t c else 0 := by
  simp only [leadingMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, caseMatrix]
  apply Finset.sum_congr rfl
  intro c hc
  split_ifs <;> simp

theorem kernel_error (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) {n B : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : Live R n B) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ remainderBound R (box B) t ∧
      kernel R n B t a b = leadingMatrix R n B t a b + r := by
  let code : (Fin n → ℤ) → ℤ := fun z => if z = liveRow b then 1 else 0
  have hc : ∀ z, code z = 1 ↔ z = liveRow b := by
    intro z
    unfold code
    split_ifs <;> simp_all
  have hf := (measurable_of_countable code).comp (row_measurable R B 0 t (liveRow a))
  have hv (c : RingCase (box B)) :
      ∀ᵐ ω ∂law R, ω ∈ caseEvent R (box B) t c →
        (code ∘ row R B 0 t (liveRow a)) ω = code (caseRow B (liveRow a) c) := by
    filter_upwards [caseEvent_row R B t ht (liveRow a) c] with ω hω hm
    exact congrArg code (hω hm)
  obtain ⟨r, hr, hrb, he⟩ := finite_partition_error (law R) (code ∘ row R B 0 t (liveRow a)) hf
    (caseEvent R (box B) t) (caseEvent_measurable R (box B) t) (caseEvent_disjoint R (box B) t)
    (fun c => code (caseRow B (liveRow a) c)) hv (1 : ℤ)
  simp only [Function.comp_apply, hc] at he
  simp only [NaturalDualFiniteLaw.caseEvent_weight R hR (box B) t ht, sum_caseWeight] at hrb he
  exact ⟨r, hr, hrb, by simpa only [kernel_apply, endpoint, leadingMatrix_apply] using he⟩

theorem leadingMatrix_hasDerivAt_zero (R : Rates) (n B : ℕ) :
    HasDerivAt (leadingMatrix R n B) (arrowGenerator R n B) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
    (caseWeight_hasDerivAt_zero R (box B) c).smul_const (caseMatrix R n B c))
  have he : (∑ c : RingCase (box B), caseDerivative R (box B) c • caseMatrix R n B c) =
      arrowGenerator R n B := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, caseMatrix]
    rw [Fintype.sum_option]
    have hsum :
        (∑ c : {c : Channel // c ∈ channels (box B)}, caseDerivative R (box B) (some c) *
            (if caseRow B (liveRow a) (some c) = liveRow b then 1 else 0)) =
        ∑ c ∈ channels (box B), channelRate R c.1 c.2 *
          (if (fun i => FiniteArrows.update ⟨c.1,c.2⟩ (boxConfig a.val i)) = boxConfig b.val then 1 else 0) :=
      Finset.sum_coe_sort (channels (box B)) (fun c => channelRate R c.1 c.2 *
        (if (fun i => FiniteArrows.update ⟨c.1,c.2⟩ (boxConfig a.val i)) =
          boxConfig b.val then (1 : ℝ) else 0))
    have hn : caseRow B (liveRow a) none = liveRow b ↔ a = b :=
      (liveRow_injective R n B).eq_iff
    rw [hsum]
    simp only [hn, caseDerivative, arrowGenerator, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, totalRate]
    ring
  rw [he] at h
  exact h

theorem remainderBound_nonneg (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ remainderBound R (box B) t := by
  obtain ⟨r,hr,hrb,_⟩ := NaturalDualFiniteLaw.finite_probability_error R hR (box B) t ht 0 0
  exact hr.trans hrb

theorem kernel_norm_error (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d)
    (n B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖kernel R n B t - leadingMatrix R n B t‖ ≤
      Fintype.card (Live R n B) * remainderBound R (box B) t := by
  apply matrix_norm_le_card_mul _ _ (remainderBound_nonneg R hR B t ht)
  intro a b
  obtain ⟨r,hr,hrb,he⟩ := kernel_error R hR t ht a b
  simp only [Matrix.sub_apply, he, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hr]
  exact hrb

theorem kernel_hasDerivWithinAt_zero (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (n B : ℕ) :
    HasDerivWithinAt (kernel R n B) (arrowGenerator R n B) (Ici 0) 0 := by
  let c := (Fintype.card (Live R n B) : ℝ)
  have hr : HasDerivAt (fun t => c * remainderBound R (box B) t) 0 0 := by
    simpa only [mul_zero] using HasDerivAt.const_mul c (remainderBound_hasDerivAt_zero R (box B))
  apply hasDerivWithinAt_of_norm_error (kernel R n B) (leadingMatrix R n B)
    (fun t => c * remainderBound R (box B) t) (arrowGenerator R n B)
    (leadingMatrix_hasDerivAt_zero R n B) hr
  · simp [remainderBound]
  · have h := kernel_norm_error R hR n B 0 le_rfl
    have he : ‖kernel R n B 0 - leadingMatrix R n B 0‖ = 0 :=
      le_antisymm (by simpa [remainderBound] using h) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  · exact kernel_norm_error R hR n B

theorem kernel_row_sum_le_one (R : Rates) (n B : ℕ) (t : ℝ) (a : Live R n B) :
    (∑ b : Live R n B, kernel R n B t a b) ≤ 1 := by
  have hd : Pairwise (fun b c : Live R n B => Disjoint (endpoint R t a b) (endpoint R t a c)) := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    intro ω hb hc
    exact hbc (liveRow_injective R n B (hb.symm.trans hc))
  simp only [kernel_apply]
  rw [← measureReal_iUnion_fintype hd (endpoint_measurable R t a)]
  exact (measureReal_mono (μ := law R) (subset_univ _)).trans_eq probReal_univ

theorem kernel_norm_le_one (R : Rates) (n B : ℕ) (t : ℝ) : ‖kernel R n B t‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hs : (Finset.univ.sup fun a : Live R n B => ∑ b : Live R n B, ‖kernel R n B t a b‖₊) ≤ (1 : ℝ≥0) := by
    apply Finset.sup_le
    intro a ha
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_one]
    have hn (b : Live R n B) : ‖kernel R n B t a b‖ = kernel R n B t a b :=
      Real.norm_of_nonneg ENNReal.toReal_nonneg
    simp_rw [hn]
    exact kernel_row_sum_le_one R n B t a
  exact_mod_cast hs

theorem kernel_continuousOn (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (n B : ℕ) :
    ContinuousOn (kernel R n B) (Ici 0) := by
  exact ContractiveSemigroupContinuity.continuousOn_of_right_zero (kernel R n B)
    (kernel_zero R n B) (kernel_comp R n B) (fun t _ => kernel_norm_le_one R n B t)
    (kernel_hasDerivWithinAt_zero R hR n B).continuousWithinAt

/-- The actual killed finite shared row is governed by the exponential of
the rate-weighted one-arrow generator on the live strict chamber. -/
theorem kernel_eq_exp (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) (n B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    kernel R n B t = NormedSpace.exp (t • arrowGenerator R n B) := by
  exact BanachSemigroupUniqueness.eq_exp_of_right_semigroup (kernel R n B)
    (arrowGenerator R n B) (kernel_zero R n B) (kernel_continuousOn R hR n B)
    (kernel_comp R n B) (kernel_hasDerivWithinAt_zero R hR n B) t ht

/-- The exponential also gives the actual closed-horizon safe-event mass.
The equality with the measurable live endpoint event holds almost surely. -/
theorem survival_mass_eq_exp (R : Rates) (hR : ∀ x d, 0 ≤ channelRate R x d) {n B : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : Live R n B) :
    law R {ω | row R B 0 t (liveRow a) ω = liveRow b ∧
        ∀ u, 0 ≤ u → u ≤ t → Safe R B (row R B 0 u (liveRow a) ω)} =
      ENNReal.ofReal (NormedSpace.exp (t • arrowGenerator R n B) a b) := by
  have he : {ω | row R B 0 t (liveRow a) ω = liveRow b ∧
        ∀ u, 0 ≤ u → u ≤ t → Safe R B (row R B 0 u (liveRow a) ω)} =ᵐ[law R]
      endpoint R t a b := by
    filter_upwards [ae_noSimultaneous R] with ω hω
    apply propext
    exact (row_endpoint_iff_survival hω ht (liveRow a) b).symm
  rw [measure_congr he, ← kernel_eq_exp R hR n B t ht]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end KM.Graphical.SharedKilledFinite
