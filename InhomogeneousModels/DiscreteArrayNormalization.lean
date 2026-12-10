module

public import InhomogeneousModels.DiscreteArraySupport

@[expose] public section

open Set
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

def rawArrayPrefix {N : ℕ} (x : RawArray (N + 1)) : RawArray N :=
  fun n => x n.castSucc

def rawArraySnoc {N : ℕ} (x : RawArray N) (z : Fin (N + 1) → ℕ) : RawArray (N + 1) :=
  Fin.snoc x z

@[simp] theorem rawArrayPrefix_snoc {N : ℕ} (x : RawArray N) (z : Fin (N + 1) → ℕ) :
    rawArrayPrefix (rawArraySnoc x z) = x := by
  funext n i
  simp [rawArrayPrefix, rawArraySnoc]

@[simp] theorem rawArraySnoc_last {N : ℕ} (x : RawArray N) (z : Fin (N + 1) → ℕ) :
    rawArraySnoc x z (Fin.last N) = z := by simp [rawArraySnoc]

@[simp] theorem rawArraySnoc_castSucc {N : ℕ} (x : RawArray N) (z : Fin (N + 1) → ℕ) (n : Fin N) :
    rawArraySnoc x z n.castSucc = x n := by simp [rawArraySnoc]

def rawArraySplit (N : ℕ) : RawArray (N + 1) ≃ RawArray N × (Fin (N + 1) → ℕ) :=
  (Fin.snocEquiv (fun n : Fin (N + 1) => Fin (n.val + 1) → ℕ)).symm.trans (Equiv.prodComm _ _)

theorem rawArrayPrefix_legal {N : ℕ} {x : RawArray (N + 1)} (hx : Legal x) :
    Legal (rawArrayPrefix x) := by
  refine ⟨fun n => hx.1 n.castSucc, ?_⟩
  intro n hn
  exact hx.2 n (Nat.lt_trans hn (Nat.lt_succ_self N))

def arrayPrefix {N : ℕ} (x : Array (N + 1)) : Array N :=
  ⟨rawArrayPrefix x.val, rawArrayPrefix_legal x.property⟩

theorem lowerRight_rawPrefix {N : ℕ} (x : RawArray (N + 1)) (q : Slot N) :
    lowerRight (rawArrayPrefix x) q = lowerRight x ⟨q.1.castSucc, q.2⟩ := by
  unfold lowerRight
  dsimp only
  simp only [Fin.val_castSucc]
  split_ifs <;> rfl

theorem lowerLeftFloor_rawPrefix {N : ℕ} (x : RawArray (N + 1)) (q : Slot N) :
    lowerLeftFloor (rawArrayPrefix x) q = lowerLeftFloor x ⟨q.1.castSucc, q.2⟩ := by
  unfold lowerLeftFloor
  dsimp only
  simp only [Fin.val_castSucc]
  split_ifs <;> rfl

def DiscreteStep.rawArrayMass {N : ℕ} (a : Rates) (step : DiscreteStep)
    (x y : RawArray N) : ℝ :=
  match step with
  | .bernoulli α => bernoulliArrayRawMass a α x y
  | .geometric β => geometricArrayRawMass a β x y

def DiscreteStep.rowFactor {N : ℕ} (a : Rates) (step : DiscreteStep)
    (x : RawArray (N + 1)) (lowerArray : RawArray N) (z : Fin (N + 1) → ℕ) : ℝ :=
  match step with
  | .bernoulli α => ∏ i : Fin (N + 1),
      bernoulliSlotMass a α x (rawArraySnoc lowerArray z) ⟨Fin.last N, i⟩
  | .geometric β => ∏ i : Fin (N + 1),
      geometricSlotMass a β x (rawArraySnoc lowerArray z) ⟨Fin.last N, i⟩

theorem DiscreteStep.rawArrayMass_nonneg {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x y : RawArray N) :
    0 ≤ step.rawArrayMass a x y := by
  cases step with
  | bernoulli α => exact Finset.prod_nonneg fun _ _ => bernoulliClippedMass_nonneg a hstep _ _ _ _
  | geometric β => exact Finset.prod_nonneg fun _ _ => geometricClippedMass_nonneg a hstep.1 _ _ _

theorem DiscreteStep.rowFactor_nonneg {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : RawArray (N + 1))
    (lowerArray : RawArray N) (z : Fin (N + 1) → ℕ) :
    0 ≤ step.rowFactor a x lowerArray z := by
  cases step with
  | bernoulli α => exact Finset.prod_nonneg fun _ _ => bernoulliClippedMass_nonneg a hstep _ _ _ _
  | geometric β => exact Finset.prod_nonneg fun _ _ => geometricClippedMass_nonneg a hstep.1 _ _ _

theorem DiscreteStep.rawArrayMass_snoc {N : ℕ} (a : Rates) (step : DiscreteStep)
    (x : RawArray (N + 1)) (lowerArray : RawArray N) (z : Fin (N + 1) → ℕ) :
    step.rawArrayMass a x (rawArraySnoc lowerArray z) =
      step.rawArrayMass a (rawArrayPrefix x) lowerArray * step.rowFactor a x lowerArray z := by
  cases step with
  | bernoulli α =>
    simp only [DiscreteStep.rawArrayMass, bernoulliArrayRawMass, DiscreteStep.rowFactor]
    rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    congr 1
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro i _
    rw [bernoulliSlotMass_eq_clipped, bernoulliSlotMass_eq_clipped,
      ← lowerRight_rawPrefix (rawArraySnoc lowerArray z) (⟨n, i⟩ : Slot N),
      ← lowerLeftFloor_rawPrefix (rawArraySnoc lowerArray z) (⟨n, i⟩ : Slot N)]
    rw [rawArrayPrefix_snoc]
    simp only [rawArrayPrefix, rawArraySnoc_castSucc]
  | geometric β =>
    simp only [DiscreteStep.rawArrayMass, geometricArrayRawMass, DiscreteStep.rowFactor]
    rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    congr 1
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro i _
    rw [geometricSlotMass_eq_clipped, geometricSlotMass_eq_clipped,
      ← lowerRight_rawPrefix x (⟨n, i⟩ : Slot N),
      ← lowerLeftFloor_rawPrefix (rawArraySnoc lowerArray z) (⟨n, i⟩ : Slot N)]
    rw [rawArrayPrefix_snoc]
    simp only [rawArrayPrefix, rawArraySnoc_castSucc]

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

theorem rowFactor_bernoulli_succ (a : Rates) (α : ℝ) {n : ℕ}
    (x : RawArray (n + 1 + 1)) (lowerArray : RawArray (n + 1)) (z : Fin (n + 1 + 1) → ℕ) :
    DiscreteStep.rowFactor a (.bernoulli α) x lowerArray z =
      bernoulliRowMass a α (x (Fin.last (n + 1))) (lowerArray (Fin.last n)) z := by
  unfold DiscreteStep.rowFactor bernoulliRowMass
  dsimp only
  apply Finset.prod_congr rfl
  intro i _
  rw [bernoulliSlotMass_eq_clipped]
  have hR := lowerRight_eq_rowCap (rawArraySnoc lowerArray z) n (by omega) i
  have hL := lowerLeftFloor_eq_rowFloor (rawArraySnoc lowerArray z) n (by omega) i
  change lowerRight (rawArraySnoc lowerArray z) ⟨Fin.last (n + 1), i⟩ =
    rowCap (rawArraySnoc lowerArray z (Fin.last n).castSucc) i at hR
  change lowerLeftFloor (rawArraySnoc lowerArray z) ⟨Fin.last (n + 1), i⟩ =
    rowFloor (rawArraySnoc lowerArray z (Fin.last n).castSucc) i at hL
  rw [rawArraySnoc_castSucc] at hR hL
  change lowerRight (rawArraySnoc lowerArray z) ⟨Fin.last (n + 1), i⟩ =
    rowCap (lowerArray (Fin.last n)) i at hR
  change lowerLeftFloor (rawArraySnoc lowerArray z) ⟨Fin.last (n + 1), i⟩ =
    rowFloor (lowerArray (Fin.last n)) i at hL
  rw [hR, hL, rawArraySnoc_last]

theorem rowFactor_geometric_succ (a : Rates) (β : ℝ) {n : ℕ}
    (x : RawArray (n + 1 + 1)) (lowerArray : RawArray (n + 1)) (z : Fin (n + 1 + 1) → ℕ) :
    DiscreteStep.rowFactor a (.geometric β) x lowerArray z =
      geometricRowMass a β (x (Fin.last (n + 1)))
        (x (Fin.last n).castSucc) (lowerArray (Fin.last n)) z := by
  unfold DiscreteStep.rowFactor geometricRowMass
  dsimp only
  apply Finset.prod_congr rfl
  intro i _
  rw [geometricSlotMass_eq_clipped]
  have hR := lowerRight_eq_rowCap x n (by omega) i
  have hL := lowerLeftFloor_eq_rowFloor (rawArraySnoc lowerArray z) n (by omega) i
  change lowerLeftFloor (rawArraySnoc lowerArray z) ⟨Fin.last (n + 1), i⟩ =
    rowFloor (rawArraySnoc lowerArray z (Fin.last n).castSucc) i at hL
  rw [rawArraySnoc_castSucc] at hL
  change lowerRight x ⟨Fin.last (n + 1), i⟩ =
    rowCap (x (Fin.last n).castSucc) i at hR
  change lowerLeftFloor (rawArraySnoc lowerArray z) ⟨Fin.last (n + 1), i⟩ =
    rowFloor (lowerArray (Fin.last n)) i at hL
  rw [hR, hL, rawArraySnoc_last]

theorem DiscreteStep.rowFactor_hasSum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : Array (N + 1)) (lowerArray : RawArray N)
    (hsupport : step.rawArrayMass a (arrayPrefix x).val lowerArray ≠ 0) :
    HasSum (step.rowFactor a x.val lowerArray) 1 := by
  cases N with
  | zero =>
    cases step with
    | bernoulli α =>
      have he : DiscreteStep.rowFactor a (.bernoulli α) x.val lowerArray =
          bernoulliRowMass a α (x.val (Fin.last 0)) (fun i : Fin 0 => Fin.elim0 i) := by
        funext z
        simp only [DiscreteStep.rowFactor, bernoulliRowMass]
        apply Finset.prod_congr rfl
        intro i _
        have hi : i = 0 := by apply Fin.ext; change i.val = 0; have hi : i.val < 1 := i.isLt; omega
        subst i
        rw [bernoulliSlotMass_eq_clipped]
        simp only [rowFloor_zero, lowerRight, lowerLeftFloor,
          Fin.val_zero, Nat.lt_irrefl, dite_false]
        change bernoulliClippedMass a α _ _ _ (rawArraySnoc lowerArray z (Fin.last 0) 0) = _
        rw [rawArraySnoc_last]
        simp [rowCap]
      rw [he]
      exact bernoulliRowMass_hasSum a hstep _ _
    | geometric β =>
      have he : DiscreteStep.rowFactor a (.geometric β) x.val lowerArray =
          geometricRowMass a β (x.val (Fin.last 0)) (fun i : Fin 0 => Fin.elim0 i)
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
        change geometricClippedMass a β _ _ (rawArraySnoc lowerArray z (Fin.last 0) 0) = _
        rw [rawArraySnoc_last]
        simp [rowCap]
      rw [he]
      exact geometricRowMass_hasSum a hstep.1
        ⟨x.val (Fin.last 0), x.property.1 _⟩ (packedRow 0) (packedRow 0)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ n =>
    cases step with
    | bernoulli α =>
      have hs := bernoulliArrayRawMass_support a α (arrayPrefix x) lowerArray hsupport
      let old : W (n + 1 + 1) := ⟨x.val (Fin.last (n + 1)), x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val (Fin.last n).castSucc, x.property.1 _⟩
      let lo : W (n + 1) := ⟨lowerArray (Fin.last n), hs.1.1 _⟩
      have he : DiscreteStep.rowFactor a (.bernoulli α) x.val lowerArray =
          bernoulliRowMass a α old.val lo.val := funext (fun z => rowFactor_bernoulli_succ a α _ _ _)
      rw [he]
      exact bernoulliRowMass_hasSum a hstep _ _
    | geometric β =>
      have hs := geometricArrayRawMass_support a β (arrayPrefix x) lowerArray hsupport
      let old : W (n + 1 + 1) := ⟨x.val (Fin.last (n + 1)), x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val (Fin.last n).castSucc, x.property.1 _⟩
      let lo : W (n + 1) := ⟨lowerArray (Fin.last n), hs.1.1 _⟩
      have he : DiscreteStep.rowFactor a (.geometric β) x.val lowerArray =
          geometricRowMass a β old.val ol.val lo.val := funext (fun z => rowFactor_geometric_succ a β _ _ _)
      rw [he]
      exact geometricRowMass_hasSum a hstep.1 old ol lo
        (x.property.2 n (Nat.lt_succ_self _)) (hs.2.2 (Fin.last n))

theorem DiscreteStep.rawArrayMass_hasSum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : Array N) :
    HasSum (step.rawArrayMass a x.val) 1 := by
  induction N with
  | zero =>
    let : Fintype (RawArray 0) := inferInstance
    have he : step.rawArrayMass a x.val = fun _ => (1 : ℝ) := by
      funext y
      cases step <;> simp [DiscreteStep.rawArrayMass, bernoulliArrayRawMass, geometricArrayRawMass]
    rw [he]
    simp
  | succ N ih =>
    have h := nonnegative_pair_hasSum (step.rawArrayMass a (arrayPrefix x).val)
      (step.rowFactor a x.val)
      (fun y => step.rawArrayMass_nonneg a hstep _ y)
      (fun y z => step.rowFactor_nonneg a hstep _ y z)
      (ih (arrayPrefix x)) (fun y hy => step.rowFactor_hasSum a hstep x y hy)
    have heq (p : RawArray N × (Fin (N + 1) → ℕ)) :
        step.rawArrayMass a x.val ((rawArraySplit N).symm p) =
          step.rawArrayMass a (arrayPrefix x).val p.1 * step.rowFactor a x.val p.1 p.2 := by
      exact step.rawArrayMass_snoc a x.val p.1 p.2
    rw [show (fun p => step.rawArrayMass a (arrayPrefix x).val p.1 *
        step.rowFactor a x.val p.1 p.2) =
      (step.rawArrayMass a x.val) ∘ (rawArraySplit N).symm from funext fun p => (heq p).symm] at h
    exact (rawArraySplit N).symm.hasSum_iff.mp h

theorem DiscreteStep.arrayMass_hasSum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : Array N) :
    HasSum (step.arrayMass a x) 1 := by
  have hs : Function.support (step.rawArrayMass a x.val) ⊆ {y | Legal y} := by
    intro y hy
    cases step with
    | bernoulli α => exact (bernoulliArrayRawMass_support a α x y hy).1
    | geometric β => exact (geometricArrayRawMass_support a β x y hy).1
  exact (hasSum_subtype_iff_of_support_subset hs).2 (step.rawArrayMass_hasSum a hstep x)

@[simp] theorem rawArraySnoc_prefix_last {N : ℕ} (x : RawArray (N + 1)) :
    rawArraySnoc (rawArrayPrefix x) (x (Fin.last N)) = x := Fin.snoc_init_self x

theorem rawArraySnoc_injective {N : ℕ} (lowerArray : RawArray N) :
    Function.Injective (rawArraySnoc lowerArray) := by
  intro z w h
  have he := congrArg (fun y : RawArray (N + 1) => y (Fin.last N)) h
  simpa only [rawArraySnoc_last] using he

/-- Integrating out the last row leaves exactly the lower-depth transition. -/
theorem DiscreteStep.rawArrayMass_last_hasSum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : Array (N + 1)) (lowerArray : RawArray N) :
    HasSum (fun z : Fin (N + 1) → ℕ => step.rawArrayMass a x.val (rawArraySnoc lowerArray z))
      (step.rawArrayMass a (arrayPrefix x).val lowerArray) := by
  simp_rw [step.rawArrayMass_snoc a x.val lowerArray]
  change HasSum (fun z => step.rawArrayMass a (rawArrayPrefix x.val) lowerArray *
    step.rowFactor a x.val lowerArray z) (step.rawArrayMass a (rawArrayPrefix x.val) lowerArray)
  by_cases hz : step.rawArrayMass a (arrayPrefix x).val lowerArray = 0
  · change step.rawArrayMass a (rawArrayPrefix x.val) lowerArray = 0 at hz
    simp [hz]
  · simpa only [arrayPrefix, mul_one] using
      (step.rowFactor_hasSum a hstep x lowerArray hz).mul_left
        (step.rawArrayMass a (arrayPrefix x).val lowerArray)

/-- One-step depth consistency before restricting to legal arrays. -/
theorem DiscreteStep.rawArrayMass_prefix_tsum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : Array (N + 1)) (lowerArray : RawArray N) :
    (∑' y : RawArray (N + 1),
      if rawArrayPrefix y = lowerArray then step.rawArrayMass a x.val y else 0) =
        step.rawArrayMass a (arrayPrefix x).val lowerArray := by
  let f : RawArray (N + 1) → ℝ := fun y =>
    if rawArrayPrefix y = lowerArray then step.rawArrayMass a x.val y else 0
  have hs : Function.support f ⊆ Set.range (rawArraySnoc lowerArray) := by
    intro y hy
    have hpre : rawArrayPrefix y = lowerArray := by
      by_contra hne
      exact hy (by simp [f, hne])
    refine ⟨y (Fin.last N), ?_⟩
    rw [← hpre, rawArraySnoc_prefix_last]
  rw [← (rawArraySnoc_injective lowerArray).tsum_eq hs]
  simp only [f, rawArrayPrefix_snoc, ite_true]
  exact (step.rawArrayMass_last_hasSum a hstep x lowerArray).tsum_eq

/-- The literal legal-array transition satisfies one-step depth
projectivity, with no killing or lost mass at the new top row. -/
theorem DiscreteStep.arrayMass_prefix_tsum {N : ℕ} (a : Rates) (step : DiscreteStep)
    (hstep : step.admissible a) (x : Array (N + 1)) (lowerArray : Array N) :
    (∑' y : Array (N + 1),
      if arrayPrefix y = lowerArray then step.arrayMass a x y else 0) =
        step.arrayMass a (arrayPrefix x) lowerArray := by
  let f : RawArray (N + 1) → ℝ := fun y =>
    if rawArrayPrefix y = lowerArray.val then step.rawArrayMass a x.val y else 0
  have hs : Function.support f ⊆ {y | Legal y} := by
    intro y hy
    have hm : step.rawArrayMass a x.val y ≠ 0 := by
      intro hz
      exact hy (by simp [f, hz])
    cases step with
    | bernoulli α => exact (bernoulliArrayRawMass_support a α x y hm).1
    | geometric β => exact (geometricArrayRawMass_support a β x y hm).1
  have he : (fun y : Array (N + 1) =>
      if arrayPrefix y = lowerArray then step.arrayMass a x y else 0) =
      fun y : Array (N + 1) => f y.val := by
    funext y
    have hpre : arrayPrefix y = lowerArray ↔ rawArrayPrefix y.val = lowerArray.val :=
      Subtype.ext_iff
    cases step <;> simp only [f, ← hpre, DiscreteStep.arrayMass, DiscreteStep.rawArrayMass,
      bernoulliArrayRawMass, geometricArrayRawMass]
  rw [he]
  change (∑' y : {y : RawArray (N + 1) // Legal y}, f y.val) =
    step.rawArrayMass a (arrayPrefix x).val lowerArray.val
  exact (tsum_subtype_eq_of_support_subset hs).trans
    (step.rawArrayMass_prefix_tsum a hstep x lowerArray.val)

end InhomogeneousModels
