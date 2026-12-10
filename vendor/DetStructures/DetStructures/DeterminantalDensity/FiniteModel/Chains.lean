module
public import DetStructures.DeterminantalDensity.FiniteModel.Core

/-! The actual finite strict-row chains and their square-array representation.
Interlacing is enforced by the actual transition determinants, rather than
built into the unrestricted chain carrier. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity.FiniteModel
open Multilevel

def chainTower (B : ℕ) : (n : ℕ) → EynardMehta.VirtualChain B n → ChamberTower n
  | 0, _ => PUnit.unit
  | n + 1, q => (chainTower B n q.1, KM.chamberEmbed q.2)

def chainState (B : ℕ) (n : ℕ) (q : EynardMehta.VirtualChain B n) : State n :=
  towerState n (chainTower B n q)

@[simp] theorem chainState_succ (B n : ℕ) (q : EynardMehta.VirtualChain B (n + 1)) :
    chainState B (n + 1) q = stack (chainState B n q.1) (KM.chamberEmbed q.2).val := rfl

theorem chainTower_injective (B n : ℕ) : Function.Injective (chainTower B n) := by
  induction n with
  | zero =>
    intro q r _
    exact @Subsingleton.elim Unit inferInstance q r
  | succ n ih =>
    intro q r he
    apply Prod.ext
    · exact ih (congrArg Prod.fst he)
    · exact KM.chamberEmbed_injective (n + 1) B (congrArg Prod.snd he)

theorem chainState_injective (B n : ℕ) : Function.Injective (chainState B n) :=
  fun _ _ he => chainTower_injective B n (towerState_injective n he)

@[simp] theorem top_chainState (B n : ℕ) (q : EynardMehta.VirtualChain B (n + 1)) :
    top (chainState B (n + 1) q) = (KM.chamberEmbed q.2).val := top_stack _ _

theorem chainTop_val (B n : ℕ) (q : EynardMehta.VirtualChain B n) :
    (KM.chamberEmbed (EynardMehta.chainTop B n q)).val = lastRow (chainState B n q) := by
  cases n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n => exact (top_chainState B n q).symm

theorem chainState_bounded (B n : ℕ) (q : EynardMehta.VirtualChain B n) :
    ∀ r i, chainState B n q r i < B := by
  induction n with
  | zero => intro r; exact Fin.elim0 r
  | succ n ih =>
    intro r i
    have hB : 0 < B := by have := (q.2.val 0).isLt; omega
    change stack (chainState B n q.1) (KM.chamberEmbed q.2).val r i < B
    by_cases hr : r.val < n
    · by_cases hi : i.val < n
      · simpa [stack, hr, hi] using ih q.1 ⟨r.val, hr⟩ ⟨i.val, hi⟩
      · simp [stack, hr, hi, hB]
    · simp [stack, hr, KM.chamberEmbed, KM.natConfig]

/-- Every actual admissible bounded array determines its literal strict-row chain. -/
def arrayChain (B : ℕ) : (n : ℕ) → ArrayBox n B → EynardMehta.VirtualChain B n
  | 0, _ => ()
  | n + 1, a => (arrayChain B n (arrayProject a), arrayTop a)

@[simp] theorem chainState_arrayChain (B n : ℕ) (a : ArrayBox n B) :
    chainState B n (arrayChain B n a) = a.val := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    change stack (chainState B n (arrayChain B n (arrayProject a))) (KM.chamberEmbed (arrayTop a)).val = a.val
    rw [ih]
    exact stack_project_top a.val a.property.1

theorem arrayChain_injective (B n : ℕ) : Function.Injective (arrayChain B n) := by
  intro a b he
  apply Subtype.ext
  rw [← chainState_arrayChain B n a, ← chainState_arrayChain B n b, he]

/-- A chain whose represented array is admissible gives the actual bounded array. -/
def chainAsArray {B n : ℕ} (q : EynardMehta.VirtualChain B n) (hq : Admissible (chainState B n q)) :
    ArrayBox n B := ⟨chainState B n q, hq, chainState_bounded B n q⟩

@[simp] theorem arrayChain_chainAsArray {B n : ℕ} (q : EynardMehta.VirtualChain B n)
    (hq : Admissible (chainState B n q)) : arrayChain B n (chainAsArray q hq) = q := by
  apply chainState_injective B n
  exact chainState_arrayChain B n _

/-- The literal finite virtual transition is the actual raw interlacing link. -/
theorem virtualTransition_eq_link (E : Environment) (B n : ℕ)
    (y : EynardMehta.FiniteConfiguration n B) (x : EynardMehta.FiniteConfiguration (n + 1) B) :
    EynardMehta.virtualTransition (phi E B n) (virtual E B n) y x =
      link E (KM.chamberEmbed x).val (KM.chamberEmbed y).val := by
  have hm : EynardMehta.borderRow ((phi E B n).submatrix y.val x.val)
      (fun j => virtual E B n (x.val j)) =
      linkMatrix E (KM.chamberEmbed y).val (KM.chamberEmbed x).val := by
    ext i j
    induction i using Fin.lastCases with
    | last => simp [EynardMehta.borderRow, linkMatrix, virtualPhi, virtual]
    | cast i => simp [EynardMehta.borderRow, linkMatrix, virtualPhi, phi, KM.chamberEmbed, KM.natConfig]
  rw [EynardMehta.virtualTransition, hm]
  exact linkMatrix_det E (KM.chamberEmbed y) (KM.chamberEmbed x)

/-- Nonzero actual transition products force genuine admissibility. -/
theorem chainWeight_admissible (E : Environment) (B n : ℕ) (q : EynardMehta.VirtualChain B n)
    (hq : EynardMehta.chainWeight (phi E B) (virtual E B) n q ≠ 0) :
    Admissible (chainState B n q) := by
  induction n with
  | zero => exact packed_admissible 0
  | succ n ih =>
    have hp := mul_ne_zero_iff.mp hq
    have hl := hp.2
    rw [virtualTransition_eq_link] at hl
    have hi : Interlaces (KM.chamberEmbed (EynardMehta.chainTop B n q.1)).val
        (KM.chamberEmbed q.2).val := by
      by_contra hn
      exact hl (by simp [link, hn])
    rw [chainTop_val] at hi
    exact stack_admissible _ _ (ih q.1 hp.1) (KM.chamberEmbed q.2).property hi

/-- The unadorned virtual-to-one-particle factor is exactly one. -/
theorem virtualTransition_zero (E : Environment) (B : ℕ)
    (y : EynardMehta.FiniteConfiguration 0 B) (x : EynardMehta.FiniteConfiguration 1 B) :
    EynardMehta.virtualTransition (phi E B 0) (virtual E B 0) y x = 1 := by
  rw [virtualTransition_eq_link]
  simp [link, Interlaces]

/-- The actual chain product in square-array row coordinates. -/
theorem chainWeight_product (E : Environment) (B n : ℕ) (q : EynardMehta.VirtualChain B (n + 1)) :
    EynardMehta.chainWeight (phi E B) (virtual E B) (n + 1) q =
      ∏ k ∈ Finset.range n,
        link E (row (chainState B (n + 1) q) (k + 1)) (row (chainState B (n + 1) q) k) := by
  induction n with
  | zero => simp [EynardMehta.chainWeight, virtualTransition_zero]
  | succ n ih =>
    change EynardMehta.chainWeight (phi E B) (virtual E B) (n + 1) q.1 *
      EynardMehta.virtualTransition (phi E B (n + 1)) (virtual E B (n + 1))
        (EynardMehta.chainTop B (n + 1) q.1) q.2 = _
    rw [ih, virtualTransition_eq_link, Finset.prod_range_succ]
    have hp : (∏ k ∈ Finset.range n,
        link E (row (chainState B (n + 2) q) (k + 1)) (row (chainState B (n + 2) q) k)) =
        ∏ k ∈ Finset.range n,
          link E (row (chainState B (n + 1) q.1) (k + 1)) (row (chainState B (n + 1) q.1) k) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [chainState_succ]
      rw [row_stack_of_lt _ _ (show k + 1 < n + 1 by omega),
        row_stack_of_lt _ _ (show k < n + 1 by omega)]
    rw [hp]
    change _ = _ * link E (top (stack (chainState B (n + 1) q.1) (KM.chamberEmbed q.2).val))
      (row (stack (chainState B (n + 1) q.1) (KM.chamberEmbed q.2).val) n)
    rw [top_stack, row_stack_of_lt _ _ n.lt_succ_self, chainTop_val, lastRow_eq_top]
    rfl

end DetStructures.DeterminantalDensity.FiniteModel
