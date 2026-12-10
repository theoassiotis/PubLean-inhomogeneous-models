module

public import KM.BoundedNoncolliding
public import KM.UniformizationClock
public import KM.FiniteBoxComparison
public import DetStructures.MarkovFunctions.Lumping

/-! Actual bounded-rate coalescing birth--death rows.  A label is active only
when it is the first label at its current state.  An active birth or death
updates every label in that cluster, so a cluster jumps at the single-site
rate, independently of its number of labels.  The parameter `N` describes
`N + 1` labels. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal
namespace KM.BoundedCoalescing

open BoundedPaths

abbrev State := BoundedPaths.State
abbrev Row (N : ℕ) := Fin (N + 1) → State
abbrev Sample (N : ℕ) := DetStructures.Path.Sample (Row N)

/-- Exactly one active label is selected for each occupied cluster. -/
def Representative {N : ℕ} (x : Row N) (i : Fin (N + 1)) : Prop :=
  ∀ j : Fin (N + 1), j < i → x j ≠ x i

def first {N : ℕ} (x : Row N) (i : Fin (N + 1)) : Fin (N + 1) :=
  Fin.find (fun j => x j = x i) ⟨i, rfl⟩

theorem first_same {N : ℕ} (x : Row N) (i : Fin (N + 1)) :
    x (first x i) = x i :=
  Fin.find_spec (p := fun j => x j = x i) ⟨i, rfl⟩

theorem first_representative {N : ℕ} (x : Row N) (i : Fin (N + 1)) :
    Representative x (first x i) := by
  intro j hj he
  exact (Fin.find_min (p := fun j => x j = x i) ⟨i, rfl⟩ hj)
    (he.trans (first_same x i))

theorem representative_eq_first {N : ℕ} (x : Row N)
    (i j : Fin (N + 1)) (hj : Representative x j) (heq : x j = x i) :
    j = first x i := by
  have hle : first x i ≤ j := le_of_not_gt (by
    intro h
    exact (Fin.find_min (p := fun k => x k = x i) ⟨i, rfl⟩ h) heq)
  have hge : j ≤ first x i := le_of_not_gt (by
    intro h
    exact (hj _ h) ((first_same x i).trans heq.symm))
  exact le_antisymm hge hle

def clusterUpdate {N : ℕ} (x : Row N) (i : Fin (N + 1)) (z : State) : Row N :=
  fun j => if x j = x i then z else x j

theorem clusterUpdate_eq_of_eq {N : ℕ} (x : Row N) (i j k : Fin (N + 1))
    (z : State) (h : x j = x k) :
    clusterUpdate x i z j = clusterUpdate x i z k := by
  simp only [clusterUpdate, h]

def rank : State → ℤ
  | none => -1
  | some k => k

def WeaklyOrdered {N : ℕ} (x : Row N) : Prop :=
  Monotone (rank ∘ x)

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp [rank] at h ⊢
  omega

private theorem clusterUpdate_monotone_of_bounds {N : ℕ} (x : Row N)
    (hx : WeaklyOrdered x) (i : Fin (N + 1)) (z : State)
    (hbelow : ∀ a, rank a < rank (x i) → rank a ≤ rank z)
    (habove : ∀ a, rank (x i) < rank a → rank z ≤ rank a) :
    WeaklyOrdered (clusterUpdate x i z) := by
  intro j l hjl
  by_cases hj : x j = x i <;> by_cases hl : x l = x i
  · simp [clusterUpdate, hj, hl]
  · have hle : rank (x i) ≤ rank (x l) := by
      simpa only [Function.comp_apply, hj] using hx hjl
    have hne : rank (x i) ≠ rank (x l) := by
      intro h
      exact hl ((rank_injective h).symm)
    change rank (clusterUpdate x i z j) ≤ rank (clusterUpdate x i z l)
    simpa [clusterUpdate, hj, hl] using habove (x l) (lt_of_le_of_ne hle hne)
  · have hle : rank (x j) ≤ rank (x i) := by
      simpa only [Function.comp_apply, hl] using hx hjl
    have hne : rank (x j) ≠ rank (x i) := by
      intro h
      exact hj (rank_injective h)
    change rank (clusterUpdate x i z j) ≤ rank (clusterUpdate x i z l)
    simpa [clusterUpdate, hj, hl] using hbelow (x j) (lt_of_le_of_ne hle hne)
  · simpa [clusterUpdate, hj, hl] using hx hjl

theorem clusterUpdate_up_monotone {N : ℕ} (x : Row N)
    (hx : WeaklyOrdered x) (i : Fin (N + 1)) (k : ℕ) (hi : x i = some k) :
    WeaklyOrdered (clusterUpdate x i (some (k + 1))) := by
  apply clusterUpdate_monotone_of_bounds x hx i _
  · intro a h
    simp [hi, rank] at h ⊢
    omega
  · intro a h
    simp [hi, rank] at h ⊢
    omega

theorem clusterUpdate_down_monotone {N : ℕ} (x : Row N)
    (hx : WeaklyOrdered x) (i : Fin (N + 1)) (k : ℕ) (hi : x i = some k) :
    WeaklyOrdered (clusterUpdate x i (down k)) := by
  apply clusterUpdate_monotone_of_bounds x hx i _
  · intro a h
    cases k <;> cases a <;> simp [hi, down, rank] at h ⊢ <;> omega
  · intro a h
    cases k <;> cases a <;> simp [hi, down, rank] at h ⊢ <;> omega

/-- One selected label channel: a nonrepresentative channel idles. -/
def channel (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) (i : Fin (N + 1)) (y : Row N) : ℝ :=
  if Representative x i then
    match x i with
    | none => DetStructures.delta x y
    | some k =>
        birthRate E dual k / E.clock *
          DetStructures.delta (clusterUpdate x i (some (k + 1))) y +
        deathRate E dual k / E.clock *
          DetStructures.delta (clusterUpdate x i (down k)) y +
        (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
          DetStructures.delta x y
  else DetStructures.delta x y

def holding (E : Environment) (dual : Bool) {N : ℕ} (x y : Row N) : ℝ :=
  (∑ i : Fin (N + 1), channel E dual x i y) / (N + 1 : ℕ)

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

theorem channel_nonneg (E : Environment) (dual : Bool) {N : ℕ}
    (x y : Row N) (i : Fin (N + 1)) : 0 ≤ channel E dual x i y := by
  unfold channel
  split_ifs with hrep
  · cases h : x i with
    | none => exact delta_nonneg x y
    | some k =>
      apply add_nonneg
      · exact add_nonneg
          (mul_nonneg (div_nonneg (birthRate_nonneg E dual k) E.clock_pos.le)
            (delta_nonneg _ _))
          (mul_nonneg (div_nonneg (deathRate_nonneg E dual k) E.clock_pos.le)
            (delta_nonneg _ _))
      · exact mul_nonneg
          (sub_nonneg.mpr ((div_le_one E.clock_pos).mpr (totalRate_le E dual k)))
          (delta_nonneg _ _)
  · exact delta_nonneg x y

theorem channel_hasSum (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) (i : Fin (N + 1)) : HasSum (channel E dual x i) 1 := by
  unfold channel
  split_ifs with hrep
  · cases h : x i with
    | none => exact delta_hasSum x
    | some k =>
      have hs := (((delta_hasSum (clusterUpdate x i (some (k + 1)))).mul_left
          (birthRate E dual k / E.clock)).add
          ((delta_hasSum (clusterUpdate x i (down k))).mul_left
            (deathRate E dual k / E.clock))).add
          ((delta_hasSum x).mul_left
            (1 - (birthRate E dual k + deathRate E dual k) / E.clock))
      convert hs using 1; ring
  · exact delta_hasSum x

theorem holding_nonneg (E : Environment) (dual : Bool) {N : ℕ}
    (x y : Row N) : 0 ≤ holding E dual x y := by
  exact div_nonneg (Finset.sum_nonneg (fun i _ => channel_nonneg E dual x y i))
    (by positivity)

theorem holding_hasSum (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) : HasSum (holding E dual x) 1 := by
  have hs := (hasSum_sum (s := Finset.univ)
    (fun i _ => channel_hasSum E dual x i)).div_const (N + 1 : ℕ)
  change HasSum (holding E dual x) 1
  convert hs using 1
  · rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    exact (div_self hn).symm

theorem holding_countingProbability (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) : DetStructures.CountingProbability (holding E dual x) :=
  ⟨holding_nonneg E dual x, (holding_hasSum E dual x).summable,
    (holding_hasSum E dual x).tsum_eq⟩

private theorem push_channel_eval (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i r : Fin (N + 1)) (b : State) :
    DetStructures.countingPushforward (fun y : Row N => y i)
      (channel E dual x r) b =
      if Representative x r then
        match x r with
        | none => DetStructures.delta (x i) b
        | some k =>
            birthRate E dual k / E.clock *
              DetStructures.delta (clusterUpdate x r (some (k + 1)) i) b +
            deathRate E dual k / E.clock *
              DetStructures.delta (clusterUpdate x r (down k) i) b +
            (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
              DetStructures.delta (x i) b
      else DetStructures.delta (x i) b := by
  unfold channel
  split_ifs with hrep
  · cases h : x r with
    | none => exact DetStructures.countingPushforward_delta _ x b
    | some k =>
      exact push_three _ _ _ _ _ _ _
        (div_nonneg (birthRate_nonneg E dual k) E.clock_pos.le)
        (div_nonneg (deathRate_nonneg E dual k) E.clock_pos.le)
        (sub_nonneg.mpr ((div_le_one E.clock_pos).mpr (totalRate_le E dual k))) b
  · exact DetStructures.countingPushforward_delta _ x b

private theorem push_channel_first (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i : Fin (N + 1)) (b : State) :
    DetStructures.countingPushforward (fun y : Row N => y i)
      (channel E dual x (first x i)) b = BoundedPaths.holding E dual (x i) b := by
  rw [push_channel_eval, ite_eq_left (first_representative x i)]
  have he := first_same x i
  cases h : x i with
  | none =>
    rw [he, h]
    simp [BoundedPaths.holding, BoundedPaths.atom, DetStructures.delta, eq_comm]
  | some k =>
    have hr : x (first x i) = some k := he.trans h
    rw [hr]
    have hu : clusterUpdate x (first x i) (some (k + 1)) i = some (k + 1) := by
      simp [clusterUpdate, he]
    have hd : clusterUpdate x (first x i) (down k) i = down k := by
      simp [clusterUpdate, he]
    change birthRate E dual k / E.clock *
        DetStructures.delta (clusterUpdate x (first x i) (some (k + 1)) i) b +
      deathRate E dual k / E.clock *
        DetStructures.delta (clusterUpdate x (first x i) (down k) i) b +
      (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
        DetStructures.delta (some k) b = BoundedPaths.holding E dual (some k) b
    rw [hu, hd]
    simp only [BoundedPaths.holding, BoundedPaths.atom_eq_mul_delta]

private theorem push_channel_other (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i r : Fin (N + 1)) (b : State)
    (hr : r ≠ first x i) :
    DetStructures.countingPushforward (fun y : Row N => y i)
      (channel E dual x r) b = DetStructures.delta (x i) b := by
  rw [push_channel_eval]
  by_cases hrep : Representative x r
  · have hneq : x r ≠ x i := by
      intro heq
      exact hr (representative_eq_first x i r hrep heq)
    simp only [ite_eq_left hrep]
    cases h : x r with
    | none => rfl
    | some k =>
      have hu : clusterUpdate x r (some (k + 1)) i = x i := by
        simp [clusterUpdate, Ne.symm hneq]
      have hd : clusterUpdate x r (down k) i = x i := by
        simp [clusterUpdate, Ne.symm hneq]
      change birthRate E dual k / E.clock *
          DetStructures.delta (clusterUpdate x r (some (k + 1)) i) b +
        deathRate E dual k / E.clock *
          DetStructures.delta (clusterUpdate x r (down k) i) b +
        (1 - (birthRate E dual k + deathRate E dual k) / E.clock) *
          DetStructures.delta (x i) b = DetStructures.delta (x i) b
      rw [hu, hd]
      ring
  · simp [hrep]

private theorem push_holding_eval (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i : Fin (N + 1)) (b : State) :
    DetStructures.countingPushforward (fun y : Row N => y i)
      (holding E dual x) b =
      (BoundedPaths.holding E dual (x i) b +
        (N : ℝ) * DetStructures.delta (x i) b) / (N + 1 : ℕ) := by
  have hform : holding E dual x = fun y => (1 / (N + 1 : ℕ)) *
      ∑ r : Fin (N + 1), channel E dual x r y := by
    funext y
    simp [holding, div_eq_mul_inv, mul_comm]
  rw [hform, push_smul]
  rw [push_sum (fun y : Row N => y i) Finset.univ (channel E dual x)
    (fun r _ => (channel_hasSum E dual x r).summable)
    (fun r _ y => channel_nonneg E dual x y r)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (first x i))]
  rw [push_channel_first]
  have hother (r : Fin (N + 1)) (hr : r ∈ Finset.univ.erase (first x i)) :
      DetStructures.countingPushforward (fun y : Row N => y i)
        (channel E dual x r) b = DetStructures.delta (x i) b :=
    push_channel_other E dual x i r b (Finset.ne_of_mem_erase hr)
  rw [Finset.sum_congr rfl hother]
  have hcard : (Finset.univ.erase (first x i)).card = N := by simp
  simp only [Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  ring

def jointClock (E : Environment) (N : ℕ) : ℝ := (N + 1 : ℕ) * E.clock

theorem jointClock_pos (E : Environment) (N : ℕ) : 0 < jointClock E N :=
  mul_pos (by positivity) E.clock_pos

def kernel (E : Environment) (dual : Bool) {N : ℕ} :
    ℝ → Row N → Row N → ℝ :=
  DetStructures.poissonEvolution (jointClock E N) (holding E dual)

/-- The selected label sees one birth--death channel among `N + 1` clock
channels and idles on the remaining `N` channels. -/
def coordinateHolding (E : Environment) (dual : Bool) (N : ℕ)
    (a b : State) : ℝ :=
  (BoundedPaths.holding E dual a b +
    (N : ℝ) * DetStructures.delta a b) / (N + 1 : ℕ)

theorem coordinateHolding_lazify_formula (E : Environment) (dual : Bool)
    (N : ℕ) (a b : State) :
    coordinateHolding E dual N a b =
      (1 / (N + 1 : ℕ)) * BoundedPaths.holding E dual a b +
        (1 - 1 / (N + 1 : ℕ)) * DetStructures.delta a b := by
  unfold coordinateHolding
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem coordinateHolding_countingProbability (E : Environment)
    (dual : Bool) (N : ℕ) (a : State) :
    DetStructures.CountingProbability (coordinateHolding E dual N a) := by
  have hnon (b : State) : 0 ≤ coordinateHolding E dual N a b :=
    div_nonneg (add_nonneg (BoundedPaths.holding_nonneg E dual a b)
      (mul_nonneg (by positivity) (delta_nonneg a b))) (by positivity)
  have hs := ((BoundedPaths.holding_hasSum E dual a).add
    ((delta_hasSum a).mul_left (N : ℝ))).div_const (N + 1 : ℕ)
  have hsum : HasSum (coordinateHolding E dual N a) 1 := by
    convert hs using 1
    · rfl
    · simp only [mul_one]
      have hn : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      convert (div_self hn).symm using 1; ring
  exact ⟨hnon, hsum.summable, hsum.tsum_eq⟩

theorem coordinate_lumping (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i : Fin (N + 1)) (b : State) :
    DetStructures.countingPushforward (fun y : Row N => y i)
      (holding E dual x) b = coordinateHolding E dual N (x i) b :=
  push_holding_eval E dual x i b

def coordinateKernel (E : Environment) (dual : Bool) (N : ℕ) :
    ℝ → State → State → ℝ :=
  DetStructures.poissonEvolution (jointClock E N) (coordinateHolding E dual N)

/-- The idle coordinate channels are exactly a thinning of the common clock.
Thus each coordinate has the *same* transition kernel as the constructed
single birth--death path. -/
theorem coordinateKernel_eq_single (E : Environment) (dual : Bool)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (a b : State) :
    coordinateKernel E dual N t a b = BoundedPaths.kernel E dual t a b := by
  have he : coordinateHolding E dual N =
      UniformizationClock.lazify (1 / ((N : ℝ) + 1))
        (BoundedPaths.holding E dual) := by
    funext x y
    simpa only [UniformizationClock.lazify, Nat.cast_add, Nat.cast_one] using
      coordinateHolding_lazify_formula E dual N x y
  rw [coordinateKernel, he]
  simpa only [jointClock, Nat.cast_add, Nat.cast_one, BoundedPaths.kernel] using
    UniformizationClock.natural_clock_thinning
      (BoundedPaths.holding_countingProbability E dual) E.clock E.clock_pos.le
      N t ht a b

/-- The actual coalescing transition law projects to the one-coordinate
Poisson law of its explicitly lazy holding matrix. -/
theorem kernel_coordinate_lumping (E : Environment) (dual : Bool)
    {N : ℕ} (t : ℝ) (ht : 0 ≤ t) (x : Row N)
    (i : Fin (N + 1)) (b : State) :
    DetStructures.countingPushforward (fun y : Row N => y i)
      (kernel E dual t x) b = coordinateKernel E dual N t (x i) b := by
  exact DetStructures.poissonEvolution_lumping
    (holding_countingProbability E dual)
    (coordinateHolding_countingProbability E dual N)
    (fun y : Row N => y i)
    (fun a b => coordinate_lumping E dual a i b)
    (jointClock E N) t (mul_nonneg (jointClock_pos E N).le ht) x b

theorem kernel_coordinate_hasSum_single (E : Environment) (dual : Bool)
    {N : ℕ} (t : ℝ) (ht : 0 ≤ t) (x : Row N)
    (i : Fin (N + 1)) (b : State) :
    HasSum (fun y : Row N => if y i = b then kernel E dual t x y else 0)
      (BoundedPaths.kernel E dual t (x i) b) := by
  have hp := DetStructures.poissonEvolution_countingProbability
    (holding_countingProbability E dual) (jointClock E N) t
    (mul_nonneg (jointClock_pos E N).le ht) x
  have hs : Summable (fun y : Row N =>
      if y i = b then kernel E dual t x y else 0) := by
    apply Summable.of_nonneg_of_le _ _ hp.2.1
    · intro y
      split_ifs <;> first | exact hp.1 y | exact le_rfl
    · intro y
      split_ifs <;> first | exact le_rfl | exact hp.1 y
  apply hs.hasSum_iff.mpr
  rw [← coordinateKernel_eq_single E dual N t ht (x i) b,
    ← kernel_coordinate_lumping E dual t ht x i b]
  unfold DetStructures.countingPushforward
  apply tsum_congr
  intro y
  by_cases h : y i = b <;> simp [h]

theorem fdd_coordinate_lumping (E : Environment) (dual : Bool)
    {N m : ℕ} (x : Row N) (i : Fin (N + 1))
    (times : Fin (m + 1) → ℝ≥0)
    (hmono : Monotone times) (a : Fin (m + 1) → State) :
    (∑' states : Fin (m + 1) → Row N,
      if (fun j => states j i) = a then
        DetStructures.fdd (kernel E dual) (DetStructures.delta x)
          (fun j => (times j : ℝ)) states else 0) =
      DetStructures.fdd (BoundedPaths.kernel E dual)
        (DetStructures.delta (x i)) (fun j => (times j : ℝ)) a := by
  have hP (t : ℝ) (ht : 0 ≤ t) (z : Row N) :
      DetStructures.CountingProbability (kernel E dual t z) :=
    DetStructures.poissonEvolution_countingProbability
      (holding_countingProbability E dual) (jointClock E N) t
      (mul_nonneg (jointClock_pos E N).le ht) z
  have hQ (t : ℝ) (ht : 0 ≤ t) (z : State) :
      DetStructures.CountingProbability (BoundedPaths.kernel E dual t z) :=
    DetStructures.poissonEvolution_countingProbability
      (BoundedPaths.holding_countingProbability E dual) E.clock t
      (mul_nonneg E.clock_pos.le ht) z
  have hm : Monotone (fun j : Fin (m + 1) => (times j : ℝ)) :=
    fun _ _ h => hmono h
  have h := DetStructures.MarkovFunctions.fdd_projection_lumping
    (fun z : Row N => z i) (kernel E dual) (BoundedPaths.kernel E dual)
    hP hQ (fun t ht z b =>
      (kernel_coordinate_hasSum_single E dual t ht z i b).congr_fun
        (fun y => by by_cases h : y i = b <;> simp [h]))
    (DetStructures.delta_countingProbability x) m
    (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) hm a
  have hdelta : DetStructures.countingPushforward (fun z : Row N => z i)
      (DetStructures.delta x) = DetStructures.delta (x i) := by
    funext b
    exact DetStructures.countingPushforward_delta _ x b
  rw [hdelta] at h
  convert h using 1
  apply tsum_congr
  intro states
  by_cases he : (fun j => states j i) = a <;> simp [he]

/-- Idle channels change the clock but not a coordinate's birth--death
generator. -/
theorem coordinateGenerator_eq_single (E : Environment) (dual : Bool)
    (N : ℕ) (a b : State) :
    jointClock E N *
      (coordinateHolding E dual N a b - DetStructures.delta a b) =
        BoundedPaths.generator E dual a b := by
  rw [BoundedPaths.generator_eq_holding]
  unfold jointClock coordinateHolding
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem coordinateKernel_hasDerivAt_zero (E : Environment) (dual : Bool)
    (N : ℕ) (a b : State) :
    HasDerivAt (fun t => coordinateKernel E dual N t a b)
      (BoundedPaths.generator E dual a b) 0 := by
  rw [← coordinateGenerator_eq_single E dual N a b]
  exact DetStructures.poissonEvolution_hasDerivAt_zero
    (coordinateHolding_countingProbability E dual N) (jointClock E N) a b

/-- An update cannot separate two labels that already occupy the same site. -/
theorem holding_eq_zero_of_equal_split (E : Environment) (dual : Bool)
    {N : ℕ} (x y : Row N) (j k : Fin (N + 1))
    (hx : x j = x k) (hy : y j ≠ y k) : holding E dual x y = 0 := by
  have hxy : x ≠ y := by
    intro h
    apply hy
    calc
      y j = x j := (congrFun h j).symm
      _ = x k := hx
      _ = y k := congrFun h k
  have hupdate (i : Fin (N + 1)) (z : State) :
      clusterUpdate x i z ≠ y := by
    intro h
    apply hy
    calc
      y j = clusterUpdate x i z j := (congrFun h j).symm
      _ = clusterUpdate x i z k := clusterUpdate_eq_of_eq x i j k z hx
      _ = y k := congrFun h k
  have hch (i : Fin (N + 1)) : channel E dual x i y = 0 := by
    unfold channel
    split_ifs with hrep
    · cases h : x i with
      | none => simp [DetStructures.delta, hxy]
      | some m =>
        simp [DetStructures.delta, hxy, hupdate]
    · simp [DetStructures.delta, hxy]
  simp [holding, hch]

theorem holding_eq_zero_of_none_revives (E : Environment) (dual : Bool)
    {N : ℕ} (x y : Row N) (i : Fin (N + 1))
    (hx : x i = none) (hy : y i ≠ none) : holding E dual x y = 0 := by
  have hxy : x ≠ y := by
    intro h
    exact hy ((congrFun h i).symm.trans hx)
  have hupdate (r : Fin (N + 1)) (z : State) (hr : x r ≠ none) :
      clusterUpdate x r z ≠ y := by
    intro h
    apply hy
    calc
      y i = clusterUpdate x r z i := (congrFun h i).symm
      _ = none := by simp [clusterUpdate, hx, Ne.symm hr]
  have hch (r : Fin (N + 1)) : channel E dual x r y = 0 := by
    unfold channel
    split_ifs with hrep
    · cases h : x r with
      | none => simp [DetStructures.delta, hxy]
      | some k =>
        have hr : x r ≠ none := by simp [h]
        simp [DetStructures.delta, hxy, hupdate r _ hr]
    · simp [DetStructures.delta, hxy]
  simp [holding, hch]

theorem holding_eq_zero_of_order_violation (E : Environment) (dual : Bool)
    {N : ℕ} (x y : Row N) (hx : WeaklyOrdered x)
    (hy : ¬ WeaklyOrdered y) : holding E dual x y = 0 := by
  have hxy : x ≠ y := by
    intro h
    exact hy (h ▸ hx)
  have hch (i : Fin (N + 1)) : channel E dual x i y = 0 := by
    unfold channel
    split_ifs with hrep
    · cases h : x i with
      | none => simp [DetStructures.delta, hxy]
      | some k =>
        have hu : clusterUpdate x i (some (k + 1)) ≠ y := by
          intro he
          exact hy (he ▸ clusterUpdate_up_monotone x hx i k h)
        have hd : clusterUpdate x i (down k) ≠ y := by
          intro he
          exact hy (he ▸ clusterUpdate_down_monotone x hx i k h)
        simp [DetStructures.delta, hxy, hu, hd]
    · simp [DetStructures.delta, hxy]
  simp [holding, hch]

def pathLaw (E : Environment) (dual : Bool) {N : ℕ} (x : Row N) :
    Measure (Sample N) :=
  DetStructures.Path.pathMeasure (jointClock E N) (holding E dual)
    (holding_countingProbability E dual) x

instance pathLaw_probability (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) : IsProbabilityMeasure (pathLaw E dual x) :=
  DetStructures.Path.pathMeasure_probability (jointClock_pos E N) _ _ _

def process {N : ℕ} (t : ℝ) (ω : Sample N) : Row N :=
  DetStructures.Path.timeState t ω

@[simp] theorem process_zero {N : ℕ} (ω : Sample N) :
    process 0 ω = ω.2 0 := DetStructures.Path.timeState_zero ω

theorem pathLaw_initial (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) :
    (pathLaw E dual x).map (process 0) = Measure.dirac x := by
  let := DetStructures.Path.Clock.clockMeasure_probability (jointClock_pos E N)
  have he : process 0 = (fun z : ℕ → Row N => z 0) ∘ Prod.snd := by
    funext ω
    exact process_zero ω
  rw [he, ← Measure.map_map (measurable_pi_apply 0) measurable_snd]
  simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact DetStructures.Path.trajectoryMeasure_initial _ _ x

theorem pathLaw_ae_start (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) : ∀ᵐ ω ∂pathLaw E dual x, process 0 ω = x := by
  have h : ∀ᵐ y ∂(pathLaw E dual x).map (process 0), y = x := by
    rw [pathLaw_initial]
    simp
  exact ae_of_ae_map (DetStructures.Path.measurable_timeState 0).aemeasurable h

theorem process_cadlag {N : ℕ} (ω : Sample N) :
    IsCadlag (fun t : ℝ => process t ω) :=
  DetStructures.Path.timeState_isCadlag ω

theorem pathLaw_fdd (E : Environment) (dual : Bool) {N : ℕ} (x : Row N)
    {m : ℕ} (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m + 1) → Row N) :
    pathLaw E dual x {ω | (fun j => process (times j) ω) = a} =
      ENNReal.ofReal (DetStructures.fdd (kernel E dual)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) :=
  DetStructures.Path.pathMeasure_fdd (jointClock_pos E N) _ _ x times hmono a

theorem pathLaw_endpoint (E : Environment) (dual : Bool) {N : ℕ}
    (x y : Row N) (t : ℝ≥0) :
    pathLaw E dual x {ω | process t ω = y} =
      ENNReal.ofReal (kernel E dual t x y) := by
  have hfd : DetStructures.fdd (kernel E dual)
      (DetStructures.delta x) (fun _ : Fin 1 => (t : ℝ))
      (fun _ : Fin 1 => y) = kernel E dual t x y := by
    simp [DetStructures.fdd, DetStructures.delta]
  have he : {ω : Sample N | (fun _ : Fin 1 => process t ω) =
      (fun _ : Fin 1 => y)} = {ω : Sample N | process t ω = y} := by
    ext ω
    constructor
    · intro h
      change (fun _ : Fin 1 => process t ω) = (fun _ : Fin 1 => y) at h
      exact congrFun h 0
    · intro h
      change process t ω = y at h
      change (fun _ : Fin 1 => process t ω) = (fun _ : Fin 1 => y)
      funext j
      exact h
  rw [← he]
  rw [pathLaw_fdd E dual x (fun _ : Fin 1 => t) (monotone_const)
    (fun _ : Fin 1 => y), hfd]

/-- Actual one-time coordinate probability from the coalescing path law. -/
theorem pathLaw_coordinate_endpoint (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i : Fin (N + 1)) (b : State) (t : ℝ≥0) :
    (pathLaw E dual x).real {ω | process t ω i = b} =
      coordinateKernel E dual N t (x i) b := by
  have hset : {ω : Sample N | process t ω i = b} =
      (process t) ⁻¹' {y : Row N | y i = b} := rfl
  have hsum := MeasureTheory.tsum_measure_preimage_singleton
    (μ := pathLaw E dual x) (s := {y : Row N | y i = b})
    (Set.to_countable _) (f := process t)
    (fun y _ => (DetStructures.Path.measurable_timeState t)
      (measurableSet_singleton y))
  rw [measureReal_def, hset, ← hsum, ENNReal.tsum_toReal_eq]
  · simp only [Set.mem_ofPred_eq] at *
    simp_rw [show ∀ y : {y : Row N // y i = b},
      (process t) ⁻¹' {y.val} = {ω : Sample N | process t ω = y.val} from fun _ => rfl]
    simp_rw [pathLaw_endpoint]
    have hp := DetStructures.poissonEvolution_countingProbability
      (holding_countingProbability E dual) (jointClock E N) (t : ℝ)
      (mul_nonneg (jointClock_pos E N).le t.coe_nonneg) x
    rw [← kernel_coordinate_lumping E dual (t : ℝ) t.coe_nonneg x i b]
    unfold DetStructures.countingPushforward
    calc
      (∑' y : {y : Row N // y i = b},
        (ENNReal.ofReal (kernel E dual t x y.val)).toReal) =
          ∑' y : {y : Row N // y i = b}, kernel E dual t x y.val := by
            apply tsum_congr
            intro y
            exact ENNReal.toReal_ofReal (hp.1 y.val)
      _ = ∑' y : Row N, if y i = b then kernel E dual t x y else 0 := by
        simpa only [Set.coe_ofPred, Set.indicator_apply, Set.mem_ofPred_eq] using
          (tsum_subtype {y : Row N | y i = b} (kernel E dual t x))
      _ = _ := by
        apply tsum_congr
        intro y
        by_cases h : y i = b <;> simp [h]
  · intro y
    exact measure_ne_top _ _

/-- Every actual labelled coordinate has the bounded half-line birth--death
one-time marginal, regardless of past coalescences. -/
theorem pathLaw_coordinate_endpoint_single (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i : Fin (N + 1)) (b : State) (t : ℝ≥0) :
    (pathLaw E dual x).real {ω | process t ω i = b} =
      BoundedPaths.kernel E dual t (x i) b := by
  rw [pathLaw_coordinate_endpoint]
  exact coordinateKernel_eq_single E dual N t t.coe_nonneg (x i) b

                                                                   
                                                              
theorem pathLaw_coordinate_endpoint_source (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (i : Fin (N + 1)) (n m : ℕ)
    (hxi : x i = some n) (t : ℝ≥0) :
    ENNReal.ofReal ((pathLaw E dual x).real
      {ω | process t ω i = some m}) =
      KM.transitionMass E.rates dual t
        (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E m) := by
  rw [pathLaw_coordinate_endpoint_single, hxi]
  exact (FiniteBoxComparison.kernel_matches_minimal E)
    dual t t.coe_nonneg n m

/-- Full finite-dimensional law of each actual labelled coordinate.  This
uses strong lumping of the row kernel, including the positive first time. -/
theorem pathLaw_coordinate_fdd (E : Environment) (dual : Bool)
    {N m : ℕ} (x : Row N) (i : Fin (N + 1))
    (times : Fin (m + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m + 1) → State) :
    (pathLaw E dual x).real
      {ω | (fun j => process (times j) ω i) = a} =
      DetStructures.fdd (BoundedPaths.kernel E dual)
        (DetStructures.delta (x i)) (fun j => (times j : ℝ)) a := by
  let F : Sample N → Fin (m + 1) → Row N :=
    fun ω j => process (times j) ω
  let S : Set (Fin (m + 1) → Row N) :=
    {states | (fun j => states j i) = a}
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro j
    exact DetStructures.Path.measurable_timeState _
  have hset : {ω : Sample N | (fun j => process (times j) ω i) = a} =
      F ⁻¹' S := rfl
  have hsum := MeasureTheory.tsum_measure_preimage_singleton
    (μ := pathLaw E dual x) (s := S) (Set.to_countable _) (f := F)
    (fun states _ => hF (measurableSet_singleton states))
  rw [measureReal_def, hset, ← hsum, ENNReal.tsum_toReal_eq]
  · have hP (t : ℝ) (ht : 0 ≤ t) (z : Row N) :
        DetStructures.CountingProbability (kernel E dual t z) :=
      DetStructures.poissonEvolution_countingProbability
        (holding_countingProbability E dual) (jointClock E N) t
        (mul_nonneg (jointClock_pos E N).le ht) z
    have hm : Monotone (fun j : Fin (m + 1) => (times j : ℝ)) :=
      fun _ _ h => hmono h
    have hp := DetStructures.MarkovFunctions.fdd_countingProbability
      (kernel E dual) hP (DetStructures.delta_countingProbability x) m
      (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) hm
    have hfiber (states : {states // states ∈ S}) :
        F ⁻¹' {states.val} =
          {ω : Sample N | (fun j => process (times j) ω) = states.val} := rfl
    simp_rw [hfiber]
    simp_rw [pathLaw_fdd E dual x times hmono]
    calc
      (∑' states : {states // states ∈ S},
        (ENNReal.ofReal (DetStructures.fdd (kernel E dual)
          (DetStructures.delta x) (fun j => (times j : ℝ)) states.val)).toReal) =
          ∑' states : {states // states ∈ S},
            DetStructures.fdd (kernel E dual) (DetStructures.delta x)
              (fun j => (times j : ℝ)) states.val := by
            apply tsum_congr
            intro states
            exact ENNReal.toReal_ofReal (hp.1 states.val)
      _ = ∑' states : Fin (m + 1) → Row N,
          if (fun j => states j i) = a then
            DetStructures.fdd (kernel E dual) (DetStructures.delta x)
              (fun j => (times j : ℝ)) states else 0 := by
            simpa only [S, Set.coe_ofPred, Set.indicator_apply,
              Set.mem_ofPred_eq] using
              (tsum_subtype S (DetStructures.fdd (kernel E dual)
                (DetStructures.delta x) (fun j => (times j : ℝ))))
      _ = _ := fdd_coordinate_lumping E dual x i times hmono a
  · intro states
    exact measure_ne_top _ _

private theorem transitionKernel_ae_nonzero (E : Environment) (dual : Bool)
    {N : ℕ} (a : Row N) :
    ∀ᵐ b ∂DetStructures.Path.transitionKernel (holding E dual)
      (holding_countingProbability E dual) a, holding E dual a b ≠ 0 := by
  rw [ae_iff]
  change (DetStructures.Path.rowPMF (holding E dual)
    (holding_countingProbability E dual) a).toMeasure
    {b | ¬ holding E dual a b ≠ 0} = 0
  rw [PMF.toMeasure_apply _ (Set.to_countable _ |>.measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  change (if ¬ holding E dual a b ≠ 0 then ENNReal.ofReal (holding E dual a b)
    else 0) = 0
  by_cases hb : holding E dual a b = 0 <;> simp [hb]

theorem trajectory_ae_supported_updates (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) :
    ∀ᵐ Z ∂DetStructures.Path.trajectoryMeasure (holding E dual)
      (holding_countingProbability E dual) x, ∀ n,
      holding E dual (Z n) (Z (n + 1)) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  have hc : ∀ᵐ z ∂(DetStructures.Path.trajectoryMeasure (holding E dual)
      (holding_countingProbability E dual) x).map (Preorder.frestrictLe n),
      ∀ᵐ y ∂DetStructures.Path.historyKernel (holding E dual)
        (holding_countingProbability E dual) n z,
        holding E dual (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) y ≠ 0 :=
    Filter.Eventually.of_forall (fun z => transitionKernel_ae_nonzero E dual _)
  have hj := Measure.ae_compProd_of_ae_ae
    (p := fun z : (Finset.Iic n → Row N) × Row N =>
      holding E dual (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) z.2 ≠ 0)
    (Set.to_countable _ |>.measurableSet) hc
  rw [DetStructures.Path.trajectoryMeasure_prefix_next] at hj
  exact ae_of_ae_map
    (f := fun Z : ℕ → Row N => (Preorder.frestrictLe n Z, Z (n + 1))) (by fun_prop) hj

theorem pathLaw_ae_supported_updates (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) :
    ∀ᵐ ω ∂pathLaw E dual x, ∀ n,
      holding E dual (ω.2 n) (ω.2 (n + 1)) ≠ 0 := by
  have h : ∀ᵐ Z ∂(pathLaw E dual x).map Prod.snd, ∀ n,
      holding E dual (Z n) (Z (n + 1)) ≠ 0 := by
    let := DetStructures.Path.Clock.clockMeasure_probability (jointClock_pos E N)
    simp only [pathLaw, DetStructures.Path.pathMeasure, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact trajectory_ae_supported_updates E dual x
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- Once two labelled coordinates meet, they remain equal at all later
nonnegative real times, simultaneously for every pair of times and labels. -/
theorem pathLaw_ae_coalescing (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) :
    ∀ᵐ ω ∂pathLaw E dual x,
      ∀ (j k : Fin (N + 1)) (s t : ℝ), 0 ≤ s → s ≤ t →
        process s ω j = process s ω k → process t ω j = process t ω k := by
  filter_upwards [pathLaw_ae_supported_updates E dual x] with ω hω
  have hZ (j k : Fin (N + 1)) {n m : ℕ} (hnm : n ≤ m)
      (hn : ω.2 n j = ω.2 n k) : ω.2 m j = ω.2 m k := by
    induction m, hnm using Nat.le_induction with
    | base => exact hn
    | succ m _ ih =>
      by_contra hsplit
      exact hω m (holding_eq_zero_of_equal_split E dual _ _ j k ih hsplit)
  intro j k s t hs hst he
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simp only [process, DetStructures.Path.timeState, ite_eq_left hG] at he ⊢
    exact hZ j k (DetStructures.Path.Clock.count_mono hG hs hst) he
  · simpa only [process, DetStructures.Path.timeState, ite_eq_right hG] using he

/-- Each labelled cemetery state is absorbing at all later nonnegative real
times, even after its cluster merges with earlier cemetery labels. -/
theorem pathLaw_ae_none_absorbing (E : Environment) (dual : Bool) {N : ℕ}
    (x : Row N) :
    ∀ᵐ ω ∂pathLaw E dual x,
      ∀ (i : Fin (N + 1)) (s t : ℝ), 0 ≤ s → s ≤ t →
        process s ω i = none → process t ω i = none := by
  filter_upwards [pathLaw_ae_supported_updates E dual x] with ω hω
  have hZ (i : Fin (N + 1)) {n m : ℕ} (hnm : n ≤ m)
      (hn : ω.2 n i = none) : ω.2 m i = none := by
    induction m, hnm using Nat.le_induction with
    | base => exact hn
    | succ m _ ih =>
      by_contra hrevive
      exact hω m (holding_eq_zero_of_none_revives E dual _ _ i ih hrevive)
  intro i s t hs hst he
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simp only [process, DetStructures.Path.timeState, ite_eq_left hG] at he ⊢
    exact hZ i (DetStructures.Path.Clock.count_mono hG hs hst) he
  · simpa only [process, DetStructures.Path.timeState, ite_eq_right hG] using he

/-- An initially weakly ordered family stays weakly ordered for all real
observation times, with cemetery ordered below site zero. -/
theorem pathLaw_ae_weaklyOrdered (E : Environment) (dual : Bool)
    {N : ℕ} (x : Row N) (hx : WeaklyOrdered x) :
    ∀ᵐ ω ∂pathLaw E dual x, ∀ t : ℝ, WeaklyOrdered (process t ω) := by
  filter_upwards [pathLaw_ae_supported_updates E dual x,
    pathLaw_ae_start E dual x] with ω hω hstart
  have hZ : ∀ n : ℕ, WeaklyOrdered (ω.2 n) := by
    intro n
    induction n with
    | zero =>
      have h0 : WeaklyOrdered (process 0 ω) := by rw [hstart]; exact hx
      simpa [process_zero] using h0
    | succ n ih =>
      by_contra hbad
      exact hω n (holding_eq_zero_of_order_violation E dual _ _ ih hbad)
  intro t
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simpa only [process, DetStructures.Path.timeState, ite_eq_left hG] using
      hZ (DetStructures.Path.Clock.count t ω.1)
  · simpa only [process, DetStructures.Path.timeState, ite_eq_right hG] using hZ 0

/-- The zero-label coalescing family is the unique empty row.  Its actual
clock-and-skeleton law is the already constructed empty-row law. -/
abbrev EmptyRow := BoundedNoncolliding.EmptyRow
abbrev EmptySample := BoundedNoncolliding.EmptySample

def emptyPathLaw (E : Environment) (x : EmptyRow) : Measure EmptySample :=
  BoundedNoncolliding.emptyPathLaw E x

instance emptyPathLaw_probability (E : Environment) (x : EmptyRow) :
    IsProbabilityMeasure (emptyPathLaw E x) :=
  BoundedNoncolliding.emptyPathLaw_probability E x

theorem empty_survival_probability_one (E : Environment) (x : EmptyRow)
    (t : ℝ) :
    (emptyPathLaw E x).real
      (DetStructures.Path.JointEvent (fun _ : EmptyRow => True) t x) = 1 :=
  BoundedNoncolliding.empty_survival_probability_one E x t

end KM.BoundedCoalescing
