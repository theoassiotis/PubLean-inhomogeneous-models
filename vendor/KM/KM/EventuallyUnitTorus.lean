module

public import KM.FactorizationExtremality

/-! The eventually-unit torus arguments in (115) and (116). -/

@[expose] public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace KM.FactorizationExtremality

open PrefixProbability TorusCharacteristic

/-- Infinite torus tuples with finitely many coordinates different from one. -/
def EventuallyUnit := {z : ℕ → Circle // {i | z i ≠ 1}.Finite}

def prefixIndex (n : ℕ) : (Finset.Iic n) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩

/-- A finite torus tuple followed by units, as in (115). -/
def insertPrefix (n : ℕ) (z : Prefix Circle n) : EventuallyUnit :=
  ⟨pad (prefixIndex n) z, (finite_range (prefixIndex n)).subset fun i hi => by
    by_contra h
    exact hi (pad_apply_of_not_mem _ _ h)⟩

private theorem pad_comp {ι κ ξ : Type*} (e : ι ↪ κ) (f : κ ↪ ξ) (z : ι → Circle) :
    pad f (pad e z) = pad (e.trans f) z := by
  funext i
  by_cases h : i ∈ range f
  · obtain ⟨j, rfl⟩ := h
    rw [pad_apply]
    by_cases hj : j ∈ range e
    · obtain ⟨k, rfl⟩ := hj
      rw [pad_apply]
      exact (pad_apply (e.trans f) z k).symm
    · rw [pad_apply_of_not_mem e z hj, pad_apply_of_not_mem]
      rintro ⟨j', h'⟩
      exact hj ⟨j', f.injective h'⟩
  · rw [pad_apply_of_not_mem f _ h, pad_apply_of_not_mem]
    rintro ⟨j, h'⟩
    exact h ⟨e j, h'⟩

theorem insertPrefix_succ (n : ℕ) (z : Prefix Circle n) :
    insertPrefix (n+1) (pad (nextIndex n) z) = insertPrefix n z := by
  apply Subtype.ext
  exact (pad_comp (nextIndex n) (prefixIndex (n+1)) z).trans
    (congrArg (fun e => pad e z) (Function.Embedding.ext fun _ => rfl))

theorem exists_insertPrefix (z : EventuallyUnit) :
    ∃ n t, insertPrefix n t = z := by
  let n := z.2.toFinset.sup id
  refine ⟨n, fun i => z.val i, Subtype.ext ?_⟩
  funext i
  change pad (prefixIndex n) (fun i => z.val i) i = z.val i
  by_cases hi : i ≤ n
  · exact pad_apply (prefixIndex n) (fun j => z.val j) ⟨i, mem_Iic.mpr hi⟩
  · rw [pad_apply_of_not_mem]
    · by_contra he
      exact hi (Finset.le_sup (f := id) (z.prop.mem_toFinset.2 (Ne.symm he)))
    · rintro ⟨j, rfl⟩
      exact hi (mem_Iic.mp j.prop)

def prefixFunction (F : EventuallyUnit → ℂ) : Family :=
  fun n z => F (insertPrefix n z)

theorem prefixFunction_injective : Function.Injective prefixFunction := by
  intro F G h
  funext z
  obtain ⟨n, t, rfl⟩ := exists_insertPrefix z
  exact congrFun (congrFun h n) t

/-- The source set of functions whose restrictions belong to the
finite-dimensional mixture classes. -/
def eventuallyUnitClass {Index : ℕ → Type*} (B : PositiveTorusBasis Index) :
    Set (EventuallyUnit → ℂ) :=
  {F | ∀ n, ∃ p : PMF (Index n), prefixFunction F n = mixture B n p}

theorem prefixFunction_mem {Index : ℕ → Type*} {B : PositiveTorusBasis Index}
    {F : EventuallyUnit → ℂ} (hF : F ∈ eventuallyUnitClass B) :
    prefixFunction F ∈ coherentFamily B := by
  refine ⟨hF, fun n z => ?_⟩
  exact congrArg F (insertPrefix_succ n z)

/-- Proposition 11.2 on the paper's literal space of eventually-unit
torus arguments. -/
theorem proposition112_eventuallyUnit {Index : ℕ → Type*}
    (B : PositiveTorusBasis Index) {F : EventuallyUnit → ℂ}
    (hF : F ∈ eventuallyUnitClass B) (p : PMF (Index 0))
    (hfactor : ∀ n z, F (insertPrefix n z) = ∏ i, mixture B 0 p (fun _ => z i)) :
    F ∈ (eventuallyUnitClass B).extremePoints ℝ := by
  have h := proposition112 B (prefixFunction_mem hF) p hfactor
  refine mem_extremePoints_iff_left.2 ⟨hF, ?_⟩
  intro G hG H hH hs
  apply prefixFunction_injective
  apply (mem_extremePoints_iff_left.mp h).2 _ (prefixFunction_mem hG) _ (prefixFunction_mem hH)
  obtain ⟨a,b,ha,hb,hab,he⟩ := hs
  exact ⟨a,b,ha,hb,hab,congrArg prefixFunction he⟩

end KM.FactorizationExtremality
