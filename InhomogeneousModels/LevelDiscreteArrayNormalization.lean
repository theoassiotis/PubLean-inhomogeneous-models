module

public import InhomogeneousModels.LevelDiscreteArray
public import DetStructures.Uniformization.Lumping

/-! Normalization and depth consistency for literal level-dependent updates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set
open scoped BigOperators
namespace InhomogeneousModels.LevelDiscreteArray

theorem rawMass_nonneg {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hs : Admissible b step) (x y : RawArray N) : 0 ≤ rawMass b step x y := by
  cases step with
  | bernoulli α =>
    exact Finset.prod_nonneg (fun q _ => bernoulliClippedMass_nonneg (b q.1.val) (hs q.1.val) _ _ _ _)
  | geometric β =>
    exact Finset.prod_nonneg (fun q _ => geometricClippedMass_nonneg (b q.1.val) hs _ _ _)

theorem rowFactor_nonneg {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hs : Admissible b step) (x : RawArray (N + 1)) (lower : RawArray N)
    (z : Fin (N + 1) → ℕ) : 0 ≤ rowFactor b step x lower z := by
  cases step with
  | bernoulli α =>
    simp only [rowFactor, DiscreteStep.rowFactor]
    exact Finset.prod_nonneg (fun _ _ => bernoulliClippedMass_nonneg (b N) (hs N) _ _ _ _)
  | geometric β =>
    simp only [rowFactor, DiscreteStep.rowFactor]
    exact Finset.prod_nonneg (fun _ _ => geometricClippedMass_nonneg (b N) hs _ _ _)

/-- Exact snoc factorization at the raw level. -/
theorem rawMass_snoc {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (x : RawArray (N + 1)) (lower : RawArray N) (z : Fin (N + 1) → ℕ) :
    rawMass b step x (rawArraySnoc lower z) =
      rawMass b step (rawArrayPrefix x) lower * rowFactor b step x lower z := by
  cases step with
  | bernoulli α =>
    simp only [rawMass, rowFactor, DiscreteStep.rowFactor]
    rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    congr 1
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro i _
    rw [bernoulliSlotMass_eq_clipped, bernoulliSlotMass_eq_clipped,
      ← lowerRight_rawPrefix (rawArraySnoc lower z) (⟨n, i⟩ : Slot N),
      ← lowerLeftFloor_rawPrefix (rawArraySnoc lower z) (⟨n, i⟩ : Slot N)]
    rw [rawArrayPrefix_snoc]
    simp only [rawArrayPrefix, rawArraySnoc_castSucc, Fin.val_castSucc]
  | geometric β =>
    simp only [rawMass, rowFactor, DiscreteStep.rowFactor]
    rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    congr 1
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro i _
    rw [geometricSlotMass_eq_clipped, geometricSlotMass_eq_clipped,
      ← lowerRight_rawPrefix x (⟨n, i⟩ : Slot N),
      ← lowerLeftFloor_rawPrefix (rawArraySnoc lower z) (⟨n, i⟩ : Slot N)]
    rw [rawArrayPrefix_snoc]
    simp only [rawArrayPrefix, rawArraySnoc_castSucc, Fin.val_castSucc]

private theorem nonnegative_pair_hasSum {A B : Type*} (f : A → ℝ) (g : A → B → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a b, 0 ≤ g a b)
    (hsum : HasSum f 1) (hrow : ∀ a, f a ≠ 0 → HasSum (g a) 1) :
    HasSum (fun p : A × B => f p.1 * g p.1 p.2) 1 := by
  have hfiber (a : A) : HasSum (fun b => f a * g a b) (f a) := by
    by_cases hz : f a = 0
    · simp [hz]
    · simpa only [mul_one] using (hrow a hz).mul_left (f a)
  have habs : Summable (fun p : A × B => f p.1 * g p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (hf p.1) (hg p.1 p.2))).mpr
      ⟨fun a => (hfiber a).summable, by simpa only [(hfiber _).tsum_eq] using hsum.summable⟩
  apply habs.hasSum_iff.mpr
  rw [habs.tsum_prod]
  simp_rw [(hfiber _).tsum_eq]
  exact hsum.tsum_eq

theorem rowFactor_hasSum {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hstep : Admissible b step) (x : Array (N + 1)) (lowerArray : RawArray N)
    (hsupport : rawMass b step (arrayPrefix x).val lowerArray ≠ 0) :
    HasSum (rowFactor b step x.val lowerArray) 1 := by
  unfold rowFactor
  cases N with
  | zero =>
    cases step with
    | bernoulli α =>
      have he : DiscreteStep.rowFactor (b 0) (.bernoulli α) x.val lowerArray =
          bernoulliRowMass (b 0) α (x.val (Fin.last 0)) (fun i : Fin 0 => Fin.elim0 i) := by
        funext z
        simp only [DiscreteStep.rowFactor, bernoulliRowMass]
        apply Finset.prod_congr rfl
        intro i _
        have hi : i = 0 := by apply Fin.ext; change i.val = 0; have hi : i.val < 1 := i.isLt; omega
        subst i
        rw [bernoulliSlotMass_eq_clipped]
        simp only [rowFloor_zero, lowerRight, lowerLeftFloor,
          Fin.val_zero, Nat.lt_irrefl, dite_false]
        change bernoulliClippedMass (b 0) α _ _ _ (rawArraySnoc lowerArray z (Fin.last 0) 0) = _
        rw [rawArraySnoc_last]
        simp [rowCap]
      rw [he]
      exact bernoulliRowMass_hasSum (b 0) (hstep 0) _ _
    | geometric β =>
      have he : DiscreteStep.rowFactor (b 0) (.geometric β) x.val lowerArray =
          geometricRowMass (b 0) β (x.val (Fin.last 0)) (fun i : Fin 0 => Fin.elim0 i)
            (fun i : Fin 0 => Fin.elim0 i) := by
        funext z
        simp only [DiscreteStep.rowFactor, geometricRowMass]
        apply Finset.prod_congr rfl
        intro i _
        have hi : i = 0 := by apply Fin.ext; change i.val = 0; have hi : i.val < 1 := i.isLt; omega
        subst i
        rw [geometricSlotMass_eq_clipped]
        simp only [rowFloor_zero, lowerRight, lowerLeftFloor,
          Fin.val_zero, Nat.lt_irrefl, dite_false]
        change geometricClippedMass (b 0) β _ _ (rawArraySnoc lowerArray z (Fin.last 0) 0) = _
        rw [rawArraySnoc_last]
        simp [rowCap]
      rw [he]
      exact geometricRowMass_hasSum (b 0) hstep
        ⟨x.val (Fin.last 0), x.property.1 _⟩ (packedRow 0) (packedRow 0)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ n =>
    cases step with
    | bernoulli α =>
      have hs := bernoulli_support b α (arrayPrefix x) lowerArray hsupport
      let old : W (n + 1 + 1) := ⟨x.val (Fin.last (n + 1)), x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val (Fin.last n).castSucc, x.property.1 _⟩
      let lo : W (n + 1) := ⟨lowerArray (Fin.last n), hs.1.1 _⟩
      have he : DiscreteStep.rowFactor (b (n + 1)) (.bernoulli α) x.val lowerArray =
          bernoulliRowMass (b (n + 1)) α old.val lo.val := funext (fun z => rowFactor_bernoulli_succ (b (n + 1)) α _ _ _)
      rw [he]
      exact bernoulliRowMass_hasSum (b (n + 1)) (hstep (n + 1)) _ _
    | geometric β =>
      have hs := geometric_support b β (arrayPrefix x) lowerArray hsupport
      let old : W (n + 1 + 1) := ⟨x.val (Fin.last (n + 1)), x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val (Fin.last n).castSucc, x.property.1 _⟩
      let lo : W (n + 1) := ⟨lowerArray (Fin.last n), hs.1.1 _⟩
      have he : DiscreteStep.rowFactor (b (n + 1)) (.geometric β) x.val lowerArray =
          geometricRowMass (b (n + 1)) β old.val ol.val lo.val := funext (fun z => rowFactor_geometric_succ (b (n + 1)) β _ _ _)
      rw [he]
      exact geometricRowMass_hasSum (b (n + 1)) hstep old ol lo
        (x.property.2 n (Nat.lt_succ_self _)) (hs.2.2 (Fin.last n))

theorem rawMass_hasSum {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hstep : Admissible b step) (x : Array N) :
    HasSum (rawMass b step x.val) 1 := by
  induction N with
  | zero =>
    let : Fintype (RawArray 0) := inferInstance
    have he : rawMass b step x.val = fun _ => (1 : ℝ) := by
      funext y
      cases step <;> simp [rawMass]
    rw [he]
    simp
  | succ N ih =>
    have h := nonnegative_pair_hasSum (rawMass b step (arrayPrefix x).val)
      (rowFactor b step x.val)
      (fun y => rawMass_nonneg b step hstep _ y)
      (fun y z => rowFactor_nonneg b step hstep _ y z)
      (ih (arrayPrefix x)) (fun y hy => rowFactor_hasSum b step hstep x y hy)
    have heq (p : RawArray N × (Fin (N + 1) → ℕ)) :
        rawMass b step x.val ((rawArraySplit N).symm p) =
          rawMass b step (arrayPrefix x).val p.1 * rowFactor b step x.val p.1 p.2 := by
      exact rawMass_snoc b step x.val p.1 p.2
    rw [show (fun p => rawMass b step (arrayPrefix x).val p.1 *
        rowFactor b step x.val p.1 p.2) =
      (rawMass b step x.val) ∘ (rawArraySplit N).symm from funext fun p => (heq p).symm] at h
    exact (rawArraySplit N).symm.hasSum_iff.mp h

theorem mass_hasSum {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hstep : Admissible b step) (x : Array N) :
    HasSum (mass b step x) 1 := by
  have hs : Function.support (rawMass b step x.val) ⊆ {y | Legal y} := by
    intro y hy
    cases step with
    | bernoulli α => exact (bernoulli_support b α x y hy).1
    | geometric β => exact (geometric_support b β x y hy).1
  exact (hasSum_subtype_iff_of_support_subset hs).2 (rawMass_hasSum b step hstep x)

theorem rawMass_last_hasSum {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hstep : Admissible b step) (x : Array (N + 1)) (lowerArray : RawArray N) :
    HasSum (fun z : Fin (N + 1) → ℕ => rawMass b step x.val (rawArraySnoc lowerArray z))
      (rawMass b step (arrayPrefix x).val lowerArray) := by
  simp_rw [rawMass_snoc b step x.val lowerArray]
  change HasSum (fun z => rawMass b step (rawArrayPrefix x.val) lowerArray *
    rowFactor b step x.val lowerArray z) (rawMass b step (rawArrayPrefix x.val) lowerArray)
  by_cases hz : rawMass b step (arrayPrefix x).val lowerArray = 0
  · change rawMass b step (rawArrayPrefix x.val) lowerArray = 0 at hz
    simp [hz]
  · simpa only [arrayPrefix, mul_one] using
      (rowFactor_hasSum b step hstep x lowerArray hz).mul_left
        (rawMass b step (arrayPrefix x).val lowerArray)

/-- One-step depth consistency before restricting to legal arrays. -/
theorem rawMass_prefix_tsum {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hstep : Admissible b step) (x : Array (N + 1)) (lowerArray : RawArray N) :
    (∑' y : RawArray (N + 1),
      if rawArrayPrefix y = lowerArray then rawMass b step x.val y else 0) =
        rawMass b step (arrayPrefix x).val lowerArray := by
  let f : RawArray (N + 1) → ℝ := fun y =>
    if rawArrayPrefix y = lowerArray then rawMass b step x.val y else 0
  have hs : Function.support f ⊆ Set.range (rawArraySnoc lowerArray) := by
    intro y hy
    have hpre : rawArrayPrefix y = lowerArray := by
      by_contra hne
      exact hy (by simp [f, hne])
    refine ⟨y (Fin.last N), ?_⟩
    rw [← hpre, rawArraySnoc_prefix_last]
  rw [← (rawArraySnoc_injective lowerArray).tsum_eq hs]
  simp only [f, rawArrayPrefix_snoc, ite_true]
  exact (rawMass_last_hasSum b step hstep x lowerArray).tsum_eq

/-- The literal legal-array transition satisfies one-step depth
projectivity, with no killing or lost mass at the new top row. -/
theorem mass_prefix_tsum {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hstep : Admissible b step) (x : Array (N + 1)) (lowerArray : Array N) :
    (∑' y : Array (N + 1),
      if arrayPrefix y = lowerArray then mass b step x y else 0) =
        mass b step (arrayPrefix x) lowerArray := by
  let f : RawArray (N + 1) → ℝ := fun y =>
    if rawArrayPrefix y = lowerArray.val then rawMass b step x.val y else 0
  have hs : Function.support f ⊆ {y | Legal y} := by
    intro y hy
    have hm : rawMass b step x.val y ≠ 0 := by
      intro hz
      exact hy (by simp [f, hz])
    cases step with
    | bernoulli α => exact (bernoulli_support b α x y hm).1
    | geometric β => exact (geometric_support b β x y hm).1
  have he : (fun y : Array (N + 1) =>
      if arrayPrefix y = lowerArray then mass b step x y else 0) =
      fun y : Array (N + 1) => f y.val := by
    funext y
    have hpre : arrayPrefix y = lowerArray ↔ rawArrayPrefix y.val = lowerArray.val :=
      Subtype.ext_iff
    cases step <;> simp only [f, ← hpre, mass, rawMass]
  rw [he]
  change (∑' y : {y : RawArray (N + 1) // Legal y}, f y.val) =
    rawMass b step (arrayPrefix x).val lowerArray.val
  exact (tsum_subtype_eq_of_support_subset hs).trans
    (rawMass_prefix_tsum b step hstep x lowerArray.val)

/-- The literal level-dependent elementary transition is a counting probability. -/
theorem countingProbability {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hs : Admissible b step) (x : Array N) :
    DetStructures.CountingProbability (mass b step x) :=
  ⟨fun y => rawMass_nonneg b step hs x.val y.val,
    (mass_hasSum b step hs x).summable, (mass_hasSum b step hs x).tsum_eq⟩

/-- Adjacent-prefix lumping of the actual elementary counting kernel. -/
theorem prefix_lumping {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (hs : Admissible b step) (x : Array (N + 1)) (lower : Array N) :
    DetStructures.countingPushforward arrayPrefix (mass b step x) lower =
      mass b step (arrayPrefix x) lower := by
  unfold DetStructures.countingPushforward
  refine Eq.trans ?_ (mass_prefix_tsum b step hs x lower)
  apply tsum_congr
  intro y
  by_cases h : arrayPrefix y = lower <;> simp [h]

/-- Exact factorization by the old/new top pair, at its own environment b(n+1). -/
theorem mass_snoc {n : ℕ} (b : ℕ → Rates) (step : DiscreteStep)
    (x y : Array (n + 1 + 1)) :
    mass b step x y = mass b step (arrayPrefix x) (arrayPrefix y) *
      discreteUpperMass (b (n + 1)) step (topRow (arrayPrefix x))
        (topRow (arrayPrefix y)) (topRow x) (topRow y) := by
  have h := rawMass_snoc b step x.val (rawArrayPrefix y.val) (y.val (Fin.last (n + 1)))
  rw [rawArraySnoc_prefix_last] at h
  change mass b step x y = mass b step (arrayPrefix x) (arrayPrefix y) *
    rowFactor b step x.val (arrayPrefix y).val (topRow y).val at h
  rw [h]
  congr 1
  cases step with
  | bernoulli α => exact rowFactor_bernoulli_succ (b (n + 1)) α _ _ _
  | geometric β => exact rowFactor_geometric_succ (b (n + 1)) β _ _ _

/-- At one row the update is the source's actual scalar Bernoulli/geometric mass. -/
theorem mass_one (b : ℕ → Rates) (step : DiscreteStep) (x y : Array 1) :
    mass b step x y = match step with
      | .bernoulli α => bernoulliMass (b 0) α (x.val 0 0) (y.val 0 0)
      | .geometric β => geometricMass (b 0) β (x.val 0 0) (y.val 0 0) := by
  cases step with
  | bernoulli α =>
    simp only [mass, rawMass, Fintype.prod_sigma, Fin.prod_univ_one, Fin.val_zero]
    rw [Fin.prod_univ_one]
    exact bernoulliSlotMass_bottom (b 0) α x.val y.val (by norm_num)
  | geometric β =>
    simp only [mass, rawMass, Fintype.prod_sigma, Fin.prod_univ_one, Fin.val_zero]
    rw [Fin.prod_univ_one]
    exact geometricSlotMass_bottom (b 0) β x.val y.val (by norm_num)

/-- Constant level rates recover the literal array update. -/
theorem mass_constant {N : ℕ} (a : Rates) (step : DiscreteStep) (x y : Array N) :
    mass (fun _ => a) step x y = step.arrayMass a x y := by
  cases step <;> rfl

end InhomogeneousModels.LevelDiscreteArray
