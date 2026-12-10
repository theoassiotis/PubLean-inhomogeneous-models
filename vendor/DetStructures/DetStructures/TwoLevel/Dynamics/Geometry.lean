module
public import DetStructures.KarlinMcGregor

/-! Literal clock geometry for Definition 2.7, arXiv:1910.09500v3.
The lower row evolves autonomously; upper clocks are blocked at equality,
and a lower birth pushes the upper particle immediately to its right when
necessary. Only lower-row collisions cause killing. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures.TwoDynamics

abbrev Raw (n : ℕ) := Row n × Row (n + 1)

def Legal {n : ℕ} (q : Raw n) : Prop :=
  StrictMono q.1 ∧ StrictMono q.2 ∧ Interlaces q.1 q.2

def rawState {n : ℕ} (q : TwoLevel n) : Raw n := (lowerRow q, upperRow q)

theorem rawState_legal {n : ℕ} (q : TwoLevel n) : Legal (rawState q) :=
  ⟨q.val.1.property, q.val.2.property, q.property⟩

theorem rawState_injective (n : ℕ) : Function.Injective (@rawState n) := by
  intro q r hqr
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst hqr
  · apply Subtype.ext
    exact congrArg Prod.snd hqr

def upperBlocked {n : ℕ} (q : Raw n) (j : Fin (n + 1)) : Prop :=
  ∃ i : Fin n, i.castSucc = j ∧ q.2 j = q.1 i

def upperBirth {n : ℕ} (q : Raw n) (j : Fin (n + 1)) : Raw n :=
  if upperBlocked q j then q else (q.1, KM.rowJump q.2 j)

def lowerBirth {n : ℕ} (q : Raw n) (i : Fin n) : Raw n :=
  (KM.rowJump q.1 i,
    if q.2 i.succ = q.1 i + 1 then KM.rowJump q.2 i.succ else q.2)

/-- Interlacing with an ordered lower row forces the upper row to be ordered. -/
theorem strictMono_upper_of_interlaces {n : ℕ} {y : Row n} {x : Row (n + 1)}
    (hy : StrictMono y) (hi : Interlaces y x) : StrictMono x := by
  intro i j hij
  have hiN : i.val < n := by omega
  have hjN : j.val - 1 < n := by omega
  let a : Fin n := ⟨i.val, hiN⟩
  let b : Fin n := ⟨j.val - 1, hjN⟩
  have hab : a ≤ b := by change i.val ≤ j.val - 1; omega
  have ha : a.castSucc = i := Fin.ext rfl
  have hb : b.succ = j := Fin.ext (by dsimp [b]; omega)
  have hleft := (hi a).1
  have hright := (hi b).2
  rw [ha] at hleft
  rw [hb] at hright
  exact (hleft.trans (hy.monotone hab)).trans_lt hright

/-- Upper clocks either hold or make a legal upper birth; they never kill. -/
theorem upperBirth_legal {n : ℕ} (q : Raw n) (hq : Legal q) (j : Fin (n + 1)) :
    Legal (upperBirth q j) := by
  by_cases hb : upperBlocked q j
  · simpa only [upperBirth, ite_eq_left hb] using hq
  · have hi : Interlaces q.1 (KM.rowJump q.2 j) := by
      intro k
      have hk := hq.2.2 k
      constructor
      · by_cases he : k.castSucc = j
        · have hne : q.2 j ≠ q.1 k := fun hh => hb ⟨k, he, hh⟩
          simp only [KM.rowJump, Function.update_apply, he, ite_true]
          rw [he] at hk
          omega
        · simpa only [KM.rowJump, Function.update_apply, he, ite_false] using hk.1
      · by_cases he : k.succ = j
        · simp only [KM.rowJump, Function.update_apply, he, ite_true]
          rw [he] at hk
          omega
        · simpa only [KM.rowJump, Function.update_apply, he, ite_false] using hk.2
    simpa only [upperBirth, ite_eq_right hb, Legal] using
      And.intro hq.1 (And.intro (strictMono_upper_of_interlaces hq.1 hi) hi)

/-- A lower birth preserves interlacing whenever its lower row has not collided. -/
theorem lowerBirth_interlaces {n : ℕ} (q : Raw n) (hq : Legal q) (i : Fin n)
    (hy : StrictMono (KM.rowJump q.1 i)) : Interlaces (lowerBirth q i).1 (lowerBirth q i).2 := by
  intro k
  have hk := hq.2.2 k
  by_cases hp : q.2 i.succ = q.1 i + 1
  · simp only [lowerBirth, ite_eq_left hp, KM.rowJump, Function.update_apply]
    constructor
    · by_cases he : k.castSucc = i.succ
      · have hki : k ≠ i := by
          intro hh
          subst k
          have hh' := congrArg Fin.val he
          simp only [Fin.val_castSucc, Fin.val_succ] at hh'
          omega
        have hik : i < k := by
          have hh := congrArg Fin.val he
          simp only [Fin.val_castSucc, Fin.val_succ] at hh
          omega
        have hnew := hy hik
        simp only [KM.rowJump, Function.update_self, Function.update_of_ne hki] at hnew
        simp only [he, ite_true, hki, ite_false]
        omega
      · by_cases hki : k = i
        · subst k
          simp only [he, ite_false, ite_true]
          omega
        · simp only [he, ite_false, hki]
          exact hk.1
    · by_cases hki : k = i
      · subst k
        simp only [ite_true]
        omega
      · have he : k.succ ≠ i.succ := fun hh => hki (Fin.succ_injective _ hh)
        simp only [hki, he, ite_false]
        exact hk.2
  · simp only [lowerBirth, ite_eq_right hp, KM.rowJump, Function.update_apply]
    constructor
    · by_cases hki : k = i
      · subst k
        simp only [ite_true]
        omega
      · simp only [hki, ite_false]
        exact hk.1
    · by_cases hki : k = i
      · subst k
        simp only [ite_true]
        omega
      · simp only [hki, ite_false]
        exact hk.2

/-- The only killing event of a lower clock is exactly a lower collision. -/
theorem lowerBirth_legal_iff {n : ℕ} (q : Raw n) (hq : Legal q) (i : Fin n) :
    Legal (lowerBirth q i) ↔ StrictMono (KM.rowJump q.1 i) := by
  constructor
  · exact fun h => h.1
  · intro hy
    have hi := lowerBirth_interlaces q hq i hy
    exact ⟨hy, strictMono_upper_of_interlaces hy hi, hi⟩

/-- Failure of the lower clock action is precisely a collision, as stipulated
by the stopping time in Definition 2.7. -/
theorem lowerBirth_illegal_iff_collision {n : ℕ} (q : Raw n) (hq : Legal q) (i : Fin n) :
    ¬ Legal (lowerBirth q i) ↔
      ∃ j k : Fin n, j ≠ k ∧ KM.rowJump q.1 i j = KM.rowJump q.1 i k := by
  rw [lowerBirth_legal_iff q hq i]
  constructor
  · intro hn
    have hni : ¬ Function.Injective (KM.rowJump q.1 i) :=
      fun hi => hn ((KM.rowJump_monotone q.1 hq.1 i).strictMono_of_injective hi)
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨j, k, he, hne⟩ := hni
    exact ⟨j, k, hne, he⟩
  · rintro ⟨j, k, hne, he⟩ hs
    exact hne (hs.injective he)

end DetStructures.TwoDynamics
