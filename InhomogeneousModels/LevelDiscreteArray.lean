module

public import InhomogeneousModels.DiscreteTwoLevel

/-! Literal bottom-to-top updates with a separate site-rate environment at
each level. The Bernoulli and geometric clipping order is inherited from
(4),(5). The support proof adapts DiscreteArraySupport row by row; geometry
does not identify the rate environments of different levels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels.LevelDiscreteArray

/-- The local probability bounds. A geometric row needs only nonnegative β;
no spread bound is required for its literal clipped transition. -/
def Admissible (b : ℕ → Rates) : DiscreteStep → Prop
  | .bernoulli α => ∀ n, BernoulliBound (b n) α
  | .geometric β => 0 ≤ β

/-- The literal product of the source slot masses, with environment b(n)
at the zero-based level n. -/
def rawMass (b : ℕ → Rates) (step : DiscreteStep) {N : ℕ} (x y : RawArray N) : ℝ :=
  match step with
  | .bernoulli α => ∏ q : Slot N, bernoulliSlotMass (b q.1.val) α x y q
  | .geometric β => ∏ q : Slot N, geometricSlotMass (b q.1.val) β x y q

def mass (b : ℕ → Rates) (step : DiscreteStep) {N : ℕ} (x y : Array N) : ℝ :=
  rawMass b step x.val y.val

/-- The conditional law of the new top row uses precisely its own rate environment. -/
def rowFactor (b : ℕ → Rates) (step : DiscreteStep) {N : ℕ}
    (x : RawArray (N + 1)) (lower : RawArray N) (z : Fin (N + 1) → ℕ) : ℝ :=
  step.rowFactor (b N) x lower z

theorem bernoulli_support {N : ℕ} (b : ℕ → Rates) (α : ℝ)
    (x : Array N) (y : RawArray N) (h : rawMass b (.bernoulli α) x.val y ≠ 0) :
    Legal y ∧ ∀ n, BernoulliRowMoves (x.val n) (y n) := by
  have hslot (q : Slot N) : bernoulliSlotMass (b q.1.val) α x.val y q ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp h) q (Finset.mem_univ q)
  have hrow : ∀ n (hn : n < N), StrictMono (y ⟨n, hn⟩) ∧
      BernoulliRowMoves (x.val ⟨n, hn⟩) (y ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        change i.val < j.val at hij
        omega
      · intro i
        have hi : i = 0 := by
          apply Fin.ext
          change i.val = 0
          have hi : i.val < 1 := i.isLt
          omega
        subst i
        have hs := hslot ⟨⟨0, hn⟩, 0⟩
        rw [bernoulliSlotMass_bottom] at hs
        exact KilledDiscrete.bernoulliMass_support (b 0) α _ _ hs
    | succ n ih =>
      intro hn
      have hp := ih (Nat.lt_of_succ_lt hn)
      let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
      let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
      have hm : bernoulliRowMass (b (n + 1)) α old.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
        rw [bernoulliRowMass_eq_slot_product]
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
      have hs := bernoulliRowMass_support (b (n + 1)) α old ol lo (x.property.2 n hn) hp.2 _ hm
      exact ⟨hs.2.2, hs.1⟩
  refine ⟨⟨fun n => (hrow n.val n.isLt).1, ?_⟩, fun n => (hrow n.val n.isLt).2⟩
  intro n hn
  have hp := hrow n (Nat.lt_of_succ_lt hn)
  let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
  let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
  let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
  have hm : bernoulliRowMass (b (n + 1)) α old.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
    rw [bernoulliRowMass_eq_slot_product]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
  exact (bernoulliRowMass_support (b (n + 1)) α old ol lo (x.property.2 n hn) hp.2 _ hm).2.1

theorem geometric_support {N : ℕ} (b : ℕ → Rates) (β : ℝ)
    (x : Array N) (y : RawArray N) (h : rawMass b (.geometric β) x.val y ≠ 0) :
    Legal y ∧ (∀ n i, x.val n i ≤ y n i) ∧
      ∀ n (i j : Fin (n.val + 1)), i < j → y n i < x.val n j := by
  have hslot (q : Slot N) : geometricSlotMass (b q.1.val) β x.val y q ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp h) q (Finset.mem_univ q)
  have hrow : ∀ n (hn : n < N), StrictMono (y ⟨n, hn⟩) ∧
      (∀ i, x.val ⟨n, hn⟩ i ≤ y ⟨n, hn⟩ i) ∧
      ∀ i j, i < j → y ⟨n, hn⟩ i < x.val ⟨n, hn⟩ j := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        change i.val < j.val at hij
        omega
      · intro i
        have hi : i = 0 := by
          apply Fin.ext
          change i.val = 0
          have hi : i.val < 1 := i.isLt
          omega
        subst i
        have hs := hslot ⟨⟨0, hn⟩, 0⟩
        rw [geometricSlotMass_bottom] at hs
        by_contra hlt
        exact hs (by simp [geometricMass, hlt])
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        change i.val < j.val at hij
        omega
    | succ n ih =>
      intro hn
      have hp := ih (Nat.lt_of_succ_lt hn)
      let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
      let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
      let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
      have hm : geometricRowMass (b (n + 1)) β old.val ol.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
        rw [geometricRowMass_eq_slot_product]
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
      have hs := geometricRowMass_support (b (n + 1)) β old ol lo (x.property.2 n hn) hp.2.1 hp.2.2 _ hm
      exact ⟨hs.2.1, hs.2.2.1, sameSizeInterlaces_allPairs old.property ⟨hs.2.2.1, hs.2.2.2⟩⟩
  refine ⟨⟨fun n => (hrow n.val n.isLt).1, ?_⟩, fun n => (hrow n.val n.isLt).2.1,
    fun n => (hrow n.val n.isLt).2.2⟩
  intro n hn
  have hp := hrow n (Nat.lt_of_succ_lt hn)
  let old : W (n + 1 + 1) := ⟨x.val ⟨n + 1, hn⟩, x.property.1 _⟩
  let ol : W (n + 1) := ⟨x.val ⟨n, by omega⟩, x.property.1 _⟩
  let lo : W (n + 1) := ⟨y ⟨n, by omega⟩, hp.1⟩
  have hm : geometricRowMass (b (n + 1)) β old.val ol.val lo.val (y ⟨n + 1, hn⟩) ≠ 0 := by
    rw [geometricRowMass_eq_slot_product]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hslot ⟨⟨n + 1, hn⟩, i⟩)
  exact (geometricRowMass_support (b (n + 1)) β old ol lo (x.property.2 n hn) hp.2.1 hp.2.2 _ hm).1

end InhomogeneousModels.LevelDiscreteArray
