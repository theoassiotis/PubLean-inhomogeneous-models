module

public import DetStructures.Graph
public import DetStructures.Harmonic

/-! Finite integer-graph dimensions and their exact restriction to the natural
chambers (Definition 2.25 and equation (28), arXiv:1910.09500v3).
The Plancherel consistency assertion of Proposition 2.26 is separate: no
Plancherel probability or consistency claim is assumed or proved here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

def integerInterlacingRows {n : ℕ} (x : IntegerRow (n + 1)) : Finset (IntegerRow n) :=
  Fintype.piFinset (fun i => Finset.Ico (x i.castSucc) (x i.succ))

@[simp] theorem mem_integerInterlacingRows {n : ℕ} (x : IntegerRow (n + 1))
    (y : IntegerRow n) : y ∈ integerInterlacingRows x ↔ IntegerInterlaces y x := by
  simp only [integerInterlacingRows, Fintype.mem_piFinset, Finset.mem_Ico, IntegerInterlaces]

theorem integerInterlaces_strictMono {n : ℕ} {x : IntegerRow (n + 1)}
    (hx : StrictMono x) {y : IntegerRow n} (hy : IntegerInterlaces y x) : StrictMono y := by
  intro i j hij
  have hij' : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
  exact (hy i).2.trans_le ((hx.monotone hij').trans (hy j).1)

theorem integerDimension_eq_sum (rateExt : ℤ → ℝ) {n : ℕ}
    (x : IntegerRow (n + 1)) (hx : StrictMono x) :
    integerDimension rateExt (n + 1) x = ∑ y ∈ integerInterlacingRows x,
      (∏ i, (rateExt (y i))⁻¹) * integerDimension rateExt n y := by
  change (∑' y : IntegerRow n,
    if StrictMono y then integerLink rateExt x y * integerDimension rateExt n y else 0) = _
  rw [tsum_eq_sum (s := integerInterlacingRows x)]
  · apply Finset.sum_congr rfl
    intro y hy
    have hy' := (mem_integerInterlacingRows x y).mp hy
    simp [integerInterlaces_strictMono hx hy', integerLink, hy']
  · intro y hy
    have hy' := (mem_integerInterlacingRows x y).not.mp hy
    simp [integerLink, hy']

/-- Positive rates give positive dimensions throughout the full integer chamber. -/
theorem integerDimension_pos (rateExt : ℤ → ℝ) (hrate : ∀ z, 0 < rateExt z)
    {n : ℕ} (x : IntegerRow n) (hx : StrictMono x) : 0 < integerDimension rateExt n x := by
  induction n with
  | zero => simp [integerDimension]
  | succ n ih =>
    rw [integerDimension_eq_sum rateExt x hx]
    apply Finset.sum_pos
    · intro y hy
      exact mul_pos (Finset.prod_pos (fun i _ => inv_pos.mpr (hrate (y i))))
        (ih y (integerInterlaces_strictMono hx ((mem_integerInterlacingRows x y).mp hy)))
    · refine ⟨(fun i => x i.castSucc), ?_⟩
      rw [mem_integerInterlacingRows]
      intro i
      exact ⟨le_rfl, hx Fin.castSucc_lt_succ⟩

theorem integerDimension_eq_chamber_tsum (rateExt : ℤ → ℝ) {n : ℕ}
    (x : IntegerRow (n + 1)) :
    integerDimension rateExt (n + 1) x = ∑' y : IntegerW n,
      integerLink rateExt x y.val * integerDimension rateExt n y.val := by
  change (∑' y : IntegerRow n,
    if StrictMono y then integerLink rateExt x y * integerDimension rateExt n y else 0) = _
  simpa only [IntegerW, Set.coe_ofPred, Set.indicator_apply, Set.mem_ofPred_eq] using
    (tsum_subtype {y : IntegerRow n | StrictMono y}
      (fun y => integerLink rateExt x y * integerDimension rateExt n y)).symm

theorem integerLink_nonneg (rateExt : ℤ → ℝ) (hrate : ∀ z, 0 < rateExt z)
    {n : ℕ} (x : IntegerRow (n + 1)) (y : IntegerRow n) : 0 ≤ integerLink rateExt x y := by
  unfold integerLink
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (hrate (y i)).le)
  · exact le_rfl

theorem integerDoobLink_summable (rateExt : ℤ → ℝ) {n : ℕ}
    (x : IntegerRow (n + 1)) :
    Summable (fun y : IntegerW n => integerDoobLink rateExt x y.val) := by
  apply summable_of_ne_finset_zero (s := (integerInterlacingRows x).subtype StrictMono)
  intro y hy
  have hy' : ¬ IntegerInterlaces y.val x := by
    simpa only [Finset.mem_subtype, mem_integerInterlacingRows] using hy
  simp [integerDoobLink, integerLink, hy']

theorem integerDoobLink_tsum (rateExt : ℤ → ℝ) (hrate : ∀ z, 0 < rateExt z)
    {n : ℕ} (x : IntegerW (n + 1)) :
    (∑' y : IntegerW n, integerDoobLink rateExt x.val y.val) = 1 := by
  calc
    (∑' y : IntegerW n, integerDoobLink rateExt x.val y.val) =
        ∑' y : IntegerW n,
          (integerLink rateExt x.val y.val * integerDimension rateExt n y.val) /
            integerDimension rateExt (n + 1) x.val := by
      apply tsum_congr
      intro y
      rw [integerDoobLink, div_mul_eq_mul_div, mul_comm (integerDimension rateExt n y.val)]
    _ = (∑' y : IntegerW n,
        integerLink rateExt x.val y.val * integerDimension rateExt n y.val) /
          integerDimension rateExt (n + 1) x.val := by
      simp only [div_eq_mul_inv, tsum_mul_right]
    _ = 1 := by
      rw [← integerDimension_eq_chamber_tsum,
        div_self (integerDimension_pos rateExt hrate x.val x.property).ne']

/-- The normalized full-graph link is a genuine counting probability. -/
theorem integerDoobLink_countingProbability (rateExt : ℤ → ℝ)
    (hrate : ∀ z, 0 < rateExt z) {n : ℕ} (x : IntegerW (n + 1)) :
    CountingProbability (fun y : IntegerW n => integerDoobLink rateExt x.val y.val) := by
  refine ⟨?_, integerDoobLink_summable rateExt x.val, integerDoobLink_tsum rateExt hrate x⟩
  intro y
  exact mul_nonneg
    (div_nonneg (integerDimension_pos rateExt hrate y.val y.property).le
      (integerDimension_pos rateExt hrate x.val x.property).le)
    (integerLink_nonneg rateExt hrate x.val y.val)

@[simp] theorem natRow_embedRow {n : ℕ} (x : Row n) : natRow (embedRow x) = x := by
  funext i
  exact Int.toNat_natCast (x i)

@[simp] theorem embedRow_natRow {n : ℕ} (x : IntegerRow n) (hx : PositiveIntegerRow x) :
    embedRow (natRow x) = x := by
  funext i
  exact Int.toNat_of_nonneg (hx i)

@[simp] theorem embedRow_strictMono_iff {n : ℕ} (x : Row n) :
    StrictMono (embedRow x) ↔ StrictMono x := by
  simp only [StrictMono, embedRow, Int.ofNat_lt]

@[simp] theorem integerInterlaces_embedRow_iff {n : ℕ} (x : Row (n + 1)) (y : Row n) :
    IntegerInterlaces (embedRow y) (embedRow x) ↔ Interlaces y x := by
  simp only [IntegerInterlaces, Interlaces, embedRow, Int.ofNat_le, Int.ofNat_lt]

/-- Every predecessor of a nonnegative row is itself nonnegative. -/
theorem integerInterlaces_positive {n : ℕ} {x : IntegerRow (n + 1)}
    (hx : PositiveIntegerRow x) {y : IntegerRow n} (hy : IntegerInterlaces y x) :
    PositiveIntegerRow y := by
  intro i
  exact (hx i.castSucc).trans (hy i).1

theorem embedRow_positive {n : ℕ} (x : Row n) : PositiveIntegerRow (embedRow x) :=
  fun i => Int.natCast_nonneg (x i)

theorem integerLink_embedRow (E : Environment) (rateExt : ℤ → ℝ)
    (hagree : ∀ k : ℕ, rateExt (k : ℤ) = E.rate k) {n : ℕ}
    (x : Row (n + 1)) (y : Row n) :
    integerLink rateExt (embedRow x) (embedRow y) = link E x y := by
  simp only [integerLink, integerInterlaces_embedRow_iff, link, embedRow, hagree]

/-- Integer dimensions on the positive chamber are independent of all negative rates. -/
theorem integerDimension_embedRow (E : Environment) (rateExt : ℤ → ℝ)
    (hagree : ∀ k : ℕ, rateExt (k : ℤ) = E.rate k) {n : ℕ}
    (x : Row n) (hx : StrictMono x) :
    integerDimension rateExt n (embedRow x) = h E n x := by
  induction n with
  | zero => simp [integerDimension, h]
  | succ n ih =>
    rw [integerDimension_eq_sum rateExt (embedRow x) ((embedRow_strictMono_iff x).mpr hx),
      h_eq_sum_interlacing E x hx]
    apply Finset.sum_bij (fun y _ => natRow y)
    · intro y hy
      have hy' := (mem_integerInterlacingRows (embedRow x) y).mp hy
      have hypos := integerInterlaces_positive (embedRow_positive x) hy'
      rw [mem_interlacingRows, ← integerInterlaces_embedRow_iff,
        embedRow_natRow y hypos]
      exact hy'
    · intro y hy z hz heq
      have hypos := integerInterlaces_positive (embedRow_positive x)
        ((mem_integerInterlacingRows (embedRow x) y).mp hy)
      have hzpos := integerInterlaces_positive (embedRow_positive x)
        ((mem_integerInterlacingRows (embedRow x) z).mp hz)
      have hh := congrArg embedRow heq
      simpa only [embedRow_natRow y hypos, embedRow_natRow z hzpos] using hh
    · intro y hy
      refine ⟨embedRow y, ?_, natRow_embedRow y⟩
      rw [mem_integerInterlacingRows, integerInterlaces_embedRow_iff]
      exact (mem_interlacingRows x y).mp hy
    · intro y hy
      have hy' := (mem_integerInterlacingRows (embedRow x) y).mp hy
      have hypos := integerInterlaces_positive (embedRow_positive x) hy'
      have hymono : StrictMono (natRow y) := by
        apply (embedRow_strictMono_iff (natRow y)).mp
        rw [embedRow_natRow y hypos]
        exact integerInterlaces_strictMono ((embedRow_strictMono_iff x).mpr hx) hy'
      have hdim := ih (natRow y) hymono
      rw [embedRow_natRow y hypos] at hdim
      rw [hdim]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hh := congrArg rateExt (congrFun (embedRow_natRow y hypos) i)
      dsimp only [embedRow] at hh
      rw [← hh, hagree]

                                                                                  
                                                                
theorem integerDoobLink_embedRow (E : Environment) (rateExt : ℤ → ℝ)
    (hagree : ∀ k : ℕ, rateExt (k : ℤ) = E.rate k) {n : ℕ}
    (x : W (n + 1)) (y : IntegerW n) :
    integerDoobLink rateExt (embedRow x.val) y.val =
      if PositiveIntegerRow y.val then doobLink E x.val (natRow y.val) else 0 := by
  by_cases hypos : PositiveIntegerRow y.val
  · rw [ite_eq_left hypos]
    have hymono : StrictMono (natRow y.val) := by
      apply (embedRow_strictMono_iff (natRow y.val)).mp
      rw [embedRow_natRow y.val hypos]
      exact y.property
    have hydim := integerDimension_embedRow E rateExt hagree (natRow y.val) hymono
    rw [embedRow_natRow y.val hypos] at hydim
    have hylink := integerLink_embedRow E rateExt hagree x.val (natRow y.val)
    rw [embedRow_natRow y.val hypos] at hylink
    rw [integerDoobLink, hydim, integerDimension_embedRow E rateExt hagree x.val x.property,
      hylink, doobLink]
  · have hnot : ¬ IntegerInterlaces y.val (embedRow x.val) := by
      intro hy
      exact hypos (integerInterlaces_positive (embedRow_positive x.val) hy)
    simp [integerDoobLink, integerLink, hnot, hypos]

end DetStructures
