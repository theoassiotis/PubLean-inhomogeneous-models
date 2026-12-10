module

public import KM.BoundedCoalescing

/-! Prefix projectivity of the actual finite coalescing family.  Prefix labels
retain all occupied clusters that they can see.  Extra labels contribute only
idle channels after projection; thinning the common clock removes them. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace KM.CoalescingProjectivity

abbrev State := BoundedPaths.State
abbrev Row (N : ℕ) := BoundedCoalescing.Row N
abbrev Environment := BoundedPaths.Environment

def incl {M N : ℕ} (h : M ≤ N) (i : Fin (M + 1)) : Fin (N + 1) :=
  i.castLE (Nat.succ_le_succ h)

theorem incl_injective {M N : ℕ} (h : M ≤ N) : Function.Injective (incl h) := by
  intro i j he
  apply Fin.ext
  simpa [incl] using congrArg Fin.val he

def projRow {M N : ℕ} (h : M ≤ N) (x : Row N) : Row M :=
  fun i => x (incl h i)

theorem projRow_clusterUpdate {M N : ℕ} (h : M ≤ N) (x : Row N)
    (i : Fin (M + 1)) (z : State) :
    projRow h (BoundedCoalescing.clusterUpdate x (incl h i) z) =
      BoundedCoalescing.clusterUpdate (projRow h x) i z := rfl

theorem representative_incl_iff {M N : ℕ} (h : M ≤ N) (x : Row N)
    (i : Fin (M + 1)) :
    BoundedCoalescing.Representative x (incl h i) ↔
      BoundedCoalescing.Representative (projRow h x) i := by
  constructor
  · intro hr j hj he
    exact hr (incl h j) (by simpa [incl] using hj) he
  · intro hr j hj he
    have hjM : j.val < M + 1 := by
      have hi := i.isLt
      change j.val < i.val at hj
      omega
    let j' : Fin (M + 1) := ⟨j.val, hjM⟩
    have hjEq : incl h j' = j := Fin.ext rfl
    have hjlt : j' < i := by simpa [j', Fin.lt_def, incl] using hj
    exact hr j' hjlt (by simpa [projRow, hjEq] using he)

theorem projRow_clusterUpdate_outside {M N : ℕ} (h : M ≤ N)
    (x : Row N) (r : Fin (N + 1)) (z : State)
    (hr : r ∉ Set.range (incl h))
    (hrep : BoundedCoalescing.Representative x r) :
    projRow h (BoundedCoalescing.clusterUpdate x r z) = projRow h x := by
  funext i
  have hlt : incl h i < r := by
    have hrval : M + 1 ≤ r.val := by
      by_contra hbad
      have hv : r.val < M + 1 := by omega
      exact hr ⟨⟨r.val, hv⟩, Fin.ext rfl⟩
    change (incl h i).val < r.val
    have hi := i.isLt
    simp only [incl, Fin.val_castLE]
    omega
  have hne := hrep (incl h i) hlt
  simp [projRow, BoundedCoalescing.clusterUpdate, hne]

private theorem delta_nonneg {α : Type*} (x y : α) :
    0 ≤ DetStructures.delta x y := by
  unfold DetStructures.delta
  split_ifs <;> norm_num

private theorem delta_hasSum {α : Type*} [Countable α] (x : α) :
    HasSum (DetStructures.delta x) 1 := by
  have he : DetStructures.delta x = fun y => if y = x then (1 : ℝ) else 0 := by
    funext y
    simp [DetStructures.delta, eq_comm]
  rw [he]
  exact hasSum_ite_eq x 1

private theorem push_add {α β : Type*} [Countable α] (π : α → β)
    (w v : α → ℝ) (hw : Summable w) (hv : Summable v)
    (hwn : ∀ a, 0 ≤ w a) (hvn : ∀ a, 0 ≤ v a) (b : β) :
    DetStructures.countingPushforward π (fun a => w a + v a) b =
      DetStructures.countingPushforward π w b +
        DetStructures.countingPushforward π v b := by
  have hwi : Summable (fun a => if π a = b then w a else 0) := by
    apply Summable.of_nonneg_of_le _ _ hw
    · intro a
      split_ifs <;> simp [hwn]
    · intro a
      split_ifs <;> simp [hwn]
  have hvi : Summable (fun a => if π a = b then v a else 0) := by
    apply Summable.of_nonneg_of_le _ _ hv
    · intro a
      split_ifs <;> simp [hvn]
    · intro a
      split_ifs <;> simp [hvn]
  unfold DetStructures.countingPushforward
  convert hwi.tsum_add hvi using 1
  apply tsum_congr
  intro a
  by_cases h : π a = b <;> simp [h]

private theorem push_smul {α β : Type*} [Countable α] (π : α → β)
    (w : α → ℝ) (r : ℝ) (b : β) :
    DetStructures.countingPushforward π (fun a => r * w a) b =
      r * DetStructures.countingPushforward π w b := by
  unfold DetStructures.countingPushforward
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  by_cases h : π a = b <;> simp [h]

private theorem push_three {α β : Type*} [Countable α] (π : α → β)
    (a₁ a₂ a₃ : α) (r₁ r₂ r₃ : ℝ)
    (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃) (b : β) :
    DetStructures.countingPushforward π
      (fun a => r₁ * DetStructures.delta a₁ a +
        r₂ * DetStructures.delta a₂ a + r₃ * DetStructures.delta a₃ a) b =
      r₁ * DetStructures.delta (π a₁) b +
        r₂ * DetStructures.delta (π a₂) b +
        r₃ * DetStructures.delta (π a₃) b := by
  have hs (r : ℝ) (a : α) :
      Summable (fun z => r * DetStructures.delta a z) :=
    (delta_hasSum a).summable.mul_left r
  have hnon (r : ℝ) (hr : 0 ≤ r) (a z : α) :
      0 ≤ r * DetStructures.delta a z := mul_nonneg hr (delta_nonneg a z)
  rw [push_add π
    (fun a => r₁ * DetStructures.delta a₁ a + r₂ * DetStructures.delta a₂ a)
    (fun a => r₃ * DetStructures.delta a₃ a)
    ((hs r₁ a₁).add (hs r₂ a₂)) (hs r₃ a₃)
    (fun a => add_nonneg (hnon r₁ h₁ a₁ a) (hnon r₂ h₂ a₂ a))
    (hnon r₃ h₃ a₃) b]
  rw [push_add π (fun a => r₁ * DetStructures.delta a₁ a)
    (fun a => r₂ * DetStructures.delta a₂ a)
    (hs r₁ a₁) (hs r₂ a₂) (hnon r₁ h₁ a₁) (hnon r₂ h₂ a₂) b]
  simp only [push_smul, DetStructures.countingPushforward_delta]

private theorem push_sum {α β ι : Type*} [Countable α] (π : α → β)
    (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i))
    (hn : ∀ i ∈ s, ∀ a, 0 ≤ f i a) (b : β) :
    DetStructures.countingPushforward π (fun a => ∑ i ∈ s, f i a) b =
      ∑ i ∈ s, DetStructures.countingPushforward π (f i) b := by
  have hs (i : ι) (hi : i ∈ s) :
      Summable (fun a => if π a = b then f i a else 0) := by
    apply Summable.of_nonneg_of_le _ _ (hf i hi)
    · intro a
      split_ifs <;> simp [hn i hi a]
    · intro a
      split_ifs <;> simp [hn i hi a]
  unfold DetStructures.countingPushforward
  calc
    (∑' a, if π a = b then ∑ i ∈ s, f i a else 0) =
        ∑' a, ∑ i ∈ s, if π a = b then f i a else 0 := by
          apply tsum_congr
          intro a
          by_cases h : π a = b <;> simp [h]
    _ = ∑ i ∈ s, ∑' a, if π a = b then f i a else 0 :=
      Summable.tsum_finsetSum (fun i hi => hs i hi)

private theorem push_channel (E : Environment) (dual : Bool)
    {M N : ℕ} (h : M ≤ N) (x : Row N) (r : Fin (N + 1)) (y : Row M) :
    DetStructures.countingPushforward (projRow h)
      (BoundedCoalescing.channel E dual x r) y =
      if BoundedCoalescing.Representative x r then
        match x r with
        | none => DetStructures.delta (projRow h x) y
        | some k =>
            BoundedPaths.birthRate E dual k / E.clock *
              DetStructures.delta
                (projRow h (BoundedCoalescing.clusterUpdate x r (some (k + 1)))) y +
            BoundedPaths.deathRate E dual k / E.clock *
              DetStructures.delta
                (projRow h (BoundedCoalescing.clusterUpdate x r (BoundedPaths.down k))) y +
            (1 - (BoundedPaths.birthRate E dual k +
              BoundedPaths.deathRate E dual k) / E.clock) *
              DetStructures.delta (projRow h x) y
      else DetStructures.delta (projRow h x) y := by
  unfold BoundedCoalescing.channel
  split_ifs with hrep
  · cases hr : x r with
    | none => exact DetStructures.countingPushforward_delta _ x y
    | some k =>
      exact push_three _ _ _ _ _ _ _
        (div_nonneg (BoundedPaths.birthRate_nonneg E dual k) E.clock_pos.le)
        (div_nonneg (BoundedPaths.deathRate_nonneg E dual k) E.clock_pos.le)
        (sub_nonneg.mpr ((div_le_one E.clock_pos).mpr
          (BoundedPaths.totalRate_le E dual k))) y
  · exact DetStructures.countingPushforward_delta _ x y

theorem push_channel_inside (E : Environment) (dual : Bool)
    {M N : ℕ} (h : M ≤ N) (x : Row N)
    (i : Fin (M + 1)) (y : Row M) :
    DetStructures.countingPushforward (projRow h)
      (BoundedCoalescing.channel E dual x (incl h i)) y =
        BoundedCoalescing.channel E dual (projRow h x) i y := by
  rw [push_channel]
  unfold BoundedCoalescing.channel
  rw [representative_incl_iff]
  by_cases hrep : BoundedCoalescing.Representative (projRow h x) i
  · simp only [ite_eq_left hrep]
    simp only [projRow_clusterUpdate]
    rfl
  · simp [hrep]

theorem push_channel_outside (E : Environment) (dual : Bool)
    {M N : ℕ} (h : M ≤ N) (x : Row N)
    (r : Fin (N + 1)) (hr : r ∉ Set.range (incl h)) (y : Row M) :
    DetStructures.countingPushforward (projRow h)
      (BoundedCoalescing.channel E dual x r) y =
        DetStructures.delta (projRow h x) y := by
  rw [push_channel]
  by_cases hrep : BoundedCoalescing.Representative x r
  · simp only [ite_eq_left hrep]
    cases hx : x r with
    | none => rfl
    | some k =>
      have hu := projRow_clusterUpdate_outside h x r (some (k + 1)) hr hrep
      have hd := projRow_clusterUpdate_outside h x r (BoundedPaths.down k) hr hrep
      change BoundedPaths.birthRate E dual k / E.clock *
          DetStructures.delta
            (projRow h (BoundedCoalescing.clusterUpdate x r (some (k + 1)))) y +
        BoundedPaths.deathRate E dual k / E.clock *
          DetStructures.delta
            (projRow h (BoundedCoalescing.clusterUpdate x r (BoundedPaths.down k))) y +
        (1 - (BoundedPaths.birthRate E dual k +
          BoundedPaths.deathRate E dual k) / E.clock) *
          DetStructures.delta (projRow h x) y =
            DetStructures.delta (projRow h x) y
      rw [hu, hd]
      ring
  · simp [hrep]

/-- Projecting one full clock ring keeps the `M+1` visible channels; the
remaining `N-M` channels contribute only an idle atom. -/
theorem holding_projRow (E : Environment) (dual : Bool)
    {M N : ℕ} (h : M ≤ N) (x : Row N) (y : Row M) :
    DetStructures.countingPushforward (projRow h)
      (BoundedCoalescing.holding E dual x) y =
        UniformizationClock.lazify
          (((M : ℝ) + 1) / ((N : ℝ) + 1))
          (BoundedCoalescing.holding E dual) (projRow h x) y := by
  let s : Finset (Fin (N + 1)) := Finset.univ.image (incl h)
  have hsCard : s.card = M + 1 := by
    exact (Finset.card_image_iff.mpr
      (fun i _ j _ he => incl_injective h he)).trans (by simp)
  have hsComp : sᶜ.card = N - M := by
    rw [Finset.card_compl, hsCard]
    simp
  have hform : BoundedCoalescing.holding E dual x = fun z =>
      (1 / (N + 1 : ℕ)) *
        ∑ r : Fin (N + 1), BoundedCoalescing.channel E dual x r z := by
    funext z
    simp [BoundedCoalescing.holding, div_eq_mul_inv, mul_comm]
  rw [hform, push_smul]
  rw [push_sum (projRow h) Finset.univ (BoundedCoalescing.channel E dual x)
    (fun r _ => (BoundedCoalescing.channel_hasSum E dual x r).summable)
    (fun r _ z => BoundedCoalescing.channel_nonneg E dual x z r)]
  have hsplit : (∑ r : Fin (N + 1),
      DetStructures.countingPushforward (projRow h)
        (BoundedCoalescing.channel E dual x r) y) =
      (∑ i : Fin (M + 1),
        BoundedCoalescing.channel E dual (projRow h x) i y) +
      (N - M : ℕ) * DetStructures.delta (projRow h x) y := by
    let f : Fin (N + 1) → ℝ := fun r =>
      DetStructures.countingPushforward (projRow h)
        (BoundedCoalescing.channel E dual x r) y
    calc
      (∑ r : Fin (N + 1), f r) =
          (∑ r ∈ s, f r) + (∑ r ∈ sᶜ, f r) :=
        (Finset.sum_add_sum_compl s f).symm
      _ = (∑ i : Fin (M + 1),
          BoundedCoalescing.channel E dual (projRow h x) i y) +
          (N - M : ℕ) * DetStructures.delta (projRow h x) y := by
        have hi : (∑ r ∈ s, f r) =
            ∑ i : Fin (M + 1),
              BoundedCoalescing.channel E dual (projRow h x) i y := by
          rw [show s = Finset.univ.image (incl h) from rfl,
            Finset.sum_image (fun i _ j _ he => incl_injective h he)]
          exact Finset.sum_congr rfl (fun i _ => push_channel_inside E dual h x i y)
        have ho : (∑ r ∈ sᶜ, f r) =
            (N - M : ℕ) * DetStructures.delta (projRow h x) y := by
          have hother (r : Fin (N + 1)) (hr : r ∈ sᶜ) :
              f r = DetStructures.delta (projRow h x) y := by
            have hrange : r ∉ Set.range (incl h) := by
              intro he
              obtain ⟨i, rfl⟩ := he
              exact (Finset.mem_compl.mp hr)
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            exact push_channel_outside E dual h x r hrange y
          rw [Finset.sum_congr rfl hother]
          simp [hsComp]
        rw [hi, ho]
  rw [hsplit]
  unfold UniformizationClock.lazify BoundedCoalescing.holding
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc : ((N - M : ℕ) : ℝ) = (N : ℝ) - M := Nat.cast_sub h
  push_cast
  rw [hc]
  field_simp
  ring

/-- Strong projectivity of the actual coalescing transition kernels. -/
theorem kernel_projRow (E : Environment) (dual : Bool)
    {M N : ℕ} (h : M ≤ N) (t : ℝ) (ht : 0 ≤ t)
    (x : Row N) (y : Row M) :
    DetStructures.countingPushforward (projRow h)
      (BoundedCoalescing.kernel E dual t x) y =
        BoundedCoalescing.kernel E dual t (projRow h x) y := by
  let a : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hM : 0 ≤ (M : ℝ) + 1 := by positivity
  have ha0 : 0 ≤ a := div_nonneg hM hN.le
  have ha1 : a ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast Nat.succ_le_succ h)
  have hq (z : Row M) : DetStructures.CountingProbability
      (UniformizationClock.lazify a (BoundedCoalescing.holding E dual) z) :=
    UniformizationClock.lazify_countingProbability
      (BoundedCoalescing.holding_countingProbability E dual) ha0 ha1 z
  have hπ (z : Row N) (w : Row M) :
      DetStructures.countingPushforward (projRow h)
        (BoundedCoalescing.holding E dual z) w =
      UniformizationClock.lazify a (BoundedCoalescing.holding E dual)
        (projRow h z) w := holding_projRow E dual h z w
  have hlump := DetStructures.poissonEvolution_lumping
    (BoundedCoalescing.holding_countingProbability E dual) hq
    (projRow h) hπ (BoundedCoalescing.jointClock E N) t
    (mul_nonneg (BoundedCoalescing.jointClock_pos E N).le ht) x y
  change DetStructures.countingPushforward (projRow h)
    (BoundedCoalescing.kernel E dual t x) y = _ at hlump
  rw [hlump]
  change DetStructures.poissonEvolution (BoundedCoalescing.jointClock E N)
    (UniformizationClock.lazify a (BoundedCoalescing.holding E dual))
      t (projRow h x) y = _
  rw [UniformizationClock.poissonEvolution_lazify
    (BoundedCoalescing.holding_countingProbability E dual) a ha0 ha1
    (BoundedCoalescing.jointClock E N) t
    (mul_nonneg (BoundedCoalescing.jointClock_pos E N).le ht)]
  have hc : BoundedCoalescing.jointClock E N * a =
      BoundedCoalescing.jointClock E M := by
    unfold a BoundedCoalescing.jointClock
    have hne : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [hc]
  rfl

theorem kernel_projRow_hasSum (E : Environment) (dual : Bool)
    {M N : ℕ} (h : M ≤ N) (t : ℝ) (ht : 0 ≤ t)
    (x : Row N) (y : Row M) :
    HasSum (fun z : Row N =>
      if projRow h z = y then BoundedCoalescing.kernel E dual t x z else 0)
        (BoundedCoalescing.kernel E dual t (projRow h x) y) := by
  have hp := DetStructures.poissonEvolution_countingProbability
    (BoundedCoalescing.holding_countingProbability E dual)
    (BoundedCoalescing.jointClock E N) t
    (mul_nonneg (BoundedCoalescing.jointClock_pos E N).le ht) x
  have hs : Summable (fun z : Row N =>
      if projRow h z = y then BoundedCoalescing.kernel E dual t x z else 0) := by
    apply Summable.of_nonneg_of_le _ _ hp.2.1
    · intro z
      split_ifs <;> first | exact hp.1 z | exact le_rfl
    · intro z
      split_ifs <;> first | exact le_rfl | exact hp.1 z
  apply hs.hasSum_iff.mpr
  rw [← kernel_projRow E dual h t ht x y]
  unfold DetStructures.countingPushforward
  apply tsum_congr
  intro z
  by_cases hz : projRow h z = y <;> simp [hz]

theorem fdd_projRow_lumping (E : Environment) (dual : Bool)
    {M N m : ℕ} (h : M ≤ N) (x : Row N)
    (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m + 1) → Row M) :
    (∑' states : Fin (m + 1) → Row N,
      if (fun j => projRow h (states j)) = a then
        DetStructures.fdd (BoundedCoalescing.kernel E dual)
          (DetStructures.delta x) (fun j => (times j : ℝ)) states else 0) =
      DetStructures.fdd (BoundedCoalescing.kernel E dual)
        (DetStructures.delta (projRow h x)) (fun j => (times j : ℝ)) a := by
  have hP (t : ℝ) (ht : 0 ≤ t) (z : Row N) :
      DetStructures.CountingProbability (BoundedCoalescing.kernel E dual t z) :=
    DetStructures.poissonEvolution_countingProbability
      (BoundedCoalescing.holding_countingProbability E dual)
      (BoundedCoalescing.jointClock E N) t
      (mul_nonneg (BoundedCoalescing.jointClock_pos E N).le ht) z
  have hQ (t : ℝ) (ht : 0 ≤ t) (z : Row M) :
      DetStructures.CountingProbability (BoundedCoalescing.kernel E dual t z) :=
    DetStructures.poissonEvolution_countingProbability
      (BoundedCoalescing.holding_countingProbability E dual)
      (BoundedCoalescing.jointClock E M) t
      (mul_nonneg (BoundedCoalescing.jointClock_pos E M).le ht) z
  have hm : Monotone (fun j : Fin (m + 1) => (times j : ℝ)) :=
    fun _ _ hij => hmono hij
  have hf := DetStructures.MarkovFunctions.fdd_projection_lumping
    (projRow h) (BoundedCoalescing.kernel E dual)
    (BoundedCoalescing.kernel E dual) hP hQ
    (fun t ht z w => (kernel_projRow_hasSum E dual h t ht z w).congr_fun
      (fun y => by by_cases hy : projRow h y = w <;> simp [hy]))
    (DetStructures.delta_countingProbability x) m
    (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) hm a
  have hdelta : DetStructures.countingPushforward (projRow h)
      (DetStructures.delta x) = DetStructures.delta (projRow h x) := by
    funext w
    exact DetStructures.countingPushforward_delta _ x w
  rw [hdelta] at hf
  convert hf using 1
  apply tsum_congr
  intro states
  by_cases he : (fun j => projRow h (states j)) = a <;> simp [he]

/-- Every finite prefix of the actual coalescing path has the full FDD law
of the separately constructed smaller coalescing path, for all start rows. -/
theorem pathLaw_projRow_fdd (E : Environment) (dual : Bool)
    {M N m : ℕ} (h : M ≤ N) (x : Row N)
    (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m + 1) → Row M) :
    (BoundedCoalescing.pathLaw E dual x).real
      {ω | (fun j => projRow h (BoundedCoalescing.process (times j) ω)) = a} =
      DetStructures.fdd (BoundedCoalescing.kernel E dual)
        (DetStructures.delta (projRow h x)) (fun j => (times j : ℝ)) a := by
  let F : BoundedCoalescing.Sample N → Fin (m + 1) → Row N :=
    fun ω j => BoundedCoalescing.process (times j) ω
  let S : Set (Fin (m + 1) → Row N) :=
    {states | (fun j => projRow h (states j)) = a}
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro j
    exact DetStructures.Path.measurable_timeState _
  have hset : {ω : BoundedCoalescing.Sample N |
      (fun j => projRow h (BoundedCoalescing.process (times j) ω)) = a} =
        F ⁻¹' S := rfl
  have hsum := MeasureTheory.tsum_measure_preimage_singleton
    (μ := BoundedCoalescing.pathLaw E dual x) (s := S)
    (Set.to_countable _) (f := F)
    (fun states _ => hF (measurableSet_singleton states))
  rw [measureReal_def, hset, ← hsum, ENNReal.tsum_toReal_eq]
  · have hP (t : ℝ) (ht : 0 ≤ t) (z : Row N) :
        DetStructures.CountingProbability (BoundedCoalescing.kernel E dual t z) :=
      DetStructures.poissonEvolution_countingProbability
        (BoundedCoalescing.holding_countingProbability E dual)
        (BoundedCoalescing.jointClock E N) t
        (mul_nonneg (BoundedCoalescing.jointClock_pos E N).le ht) z
    have hm : Monotone (fun j : Fin (m + 1) => (times j : ℝ)) :=
      fun _ _ hij => hmono hij
    have hp := DetStructures.MarkovFunctions.fdd_countingProbability
      (BoundedCoalescing.kernel E dual) hP
      (DetStructures.delta_countingProbability x) m
      (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) hm
    have hfiber (states : {states // states ∈ S}) :
        F ⁻¹' {states.val} =
          {ω : BoundedCoalescing.Sample N |
            (fun j => BoundedCoalescing.process (times j) ω) = states.val} := rfl
    simp_rw [hfiber]
    simp_rw [BoundedCoalescing.pathLaw_fdd E dual x times hmono]
    calc
      (∑' states : {states // states ∈ S},
        (ENNReal.ofReal (DetStructures.fdd (BoundedCoalescing.kernel E dual)
          (DetStructures.delta x) (fun j => (times j : ℝ)) states.val)).toReal) =
          ∑' states : {states // states ∈ S},
            DetStructures.fdd (BoundedCoalescing.kernel E dual)
              (DetStructures.delta x) (fun j => (times j : ℝ)) states.val := by
            apply tsum_congr
            intro states
            exact ENNReal.toReal_ofReal (hp.1 states.val)
      _ = ∑' states : Fin (m + 1) → Row N,
          if (fun j => projRow h (states j)) = a then
            DetStructures.fdd (BoundedCoalescing.kernel E dual)
              (DetStructures.delta x) (fun j => (times j : ℝ)) states else 0 := by
            simpa only [S, Set.coe_ofPred, Set.indicator_apply,
              Set.mem_ofPred_eq] using
              (tsum_subtype S (DetStructures.fdd (BoundedCoalescing.kernel E dual)
                (DetStructures.delta x) (fun j => (times j : ℝ))))
      _ = _ := fdd_projRow_lumping E dual h x times hmono a
  · intro states
    exact measure_ne_top _ _

theorem pathLaw_projRow_fdd_probability (E : Environment) (dual : Bool)
    {M N m : ℕ} (h : M ≤ N) (x : Row N)
    (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m + 1) → Row M) :
    BoundedCoalescing.pathLaw E dual x
      {ω | (fun j => projRow h (BoundedCoalescing.process (times j) ω)) = a} =
      BoundedCoalescing.pathLaw E dual (projRow h x)
        {ω | (fun j => BoundedCoalescing.process (times j) ω) = a} := by
  have hreal := pathLaw_projRow_fdd E dual h x times hmono a
  have hEq := congrArg ENNReal.ofReal hreal
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hEq
  rw [BoundedCoalescing.pathLaw_fdd E dual (projRow h x) times hmono a]
  exact hEq


end KM.CoalescingProjectivity
