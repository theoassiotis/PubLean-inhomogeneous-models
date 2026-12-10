module

public import InhomogeneousModels.HeightDualityBirthWindowStable
public import InhomogeneousModels.HeightDualityBirthHistories
public import InhomogeneousModels.HeightDualityEnvironment

/-! The source corner transposition on bounded first-column diagrams,
including the rate of exits from the window. -/
@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDualityBirthWindow.Window

open HeightDuality

variable {K L D : ℕ}

/-- The finite reachable clocks, including the outer row at r=L whose
first successful move exits the observed rectangle. -/
abbrev ActiveClock (w : Window K L D) :=
  {q : Fin K × Fin (L+1) // (w.cols q.1).Available q.2.val}

/-- The finite version of availableClockEquiv, with both rectangular
bounds tracked and interchanged. -/
def activeClockEquiv (w : Window K L D) : ActiveClock w ≃ ActiveClock w.transpose where
  toFun q := ⟨(q.val.1,⟨(w.cols q.val.1).value q.val.2.val,
    Nat.lt_succ_of_le (w.value_le _ _)⟩),FiniteColumn.available_transpose q.property⟩
  invFun q := ⟨(q.val.1,⟨(w.transpose.cols q.val.1).value q.val.2.val,
    Nat.lt_succ_of_le (w.transpose.value_le _ _)⟩),by
      have hr := FiniteColumn.available_transpose q.property
      change (w.cols q.val.1).Available _
      simpa only [Window.transpose,FiniteColumn.transpose_transpose] using hr⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact FiniteColumn.available_cutoff_at q.property
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      let c := (w.transpose.cols q.val.1).value q.val.2.val
      have he : (w.transpose.cols q.val.1).cutoff c = (w.cols q.val.1).value c := by
        change (w.transpose.transpose.cols q.val.1).value c = _
        rw [Window.transpose_transpose]
      change (w.cols q.val.1).value c = q.val.2.val
      rw [← he]
      exact FiniteColumn.available_cutoff_at q.property

private theorem ring_eq_some_of_blocked (w : Window K L D) (i : Fin K) (r : ℕ)
    (ha : ¬ (w.cols i).Available r) : w.ring i r = some w := by
  have hblock : ¬ (column w.extend i.val).Available r := by
    rwa [column_extend_of_lt w i.isLt]
  have he : HeightDuality.ring w.extend i.val r = w.extend := by
    apply Subtype.ext
    apply infiniteArray_ext
    funext n j
    change ringData w.extend i.val r n j = _
    simp only [ringData,hblock,false_and,ite_false,Nat.add_zero]
  rw [Window.ring,he,observeStable_extend]

/-- The signed contribution of a single literal site and level clock. -/
def clockContribution (θ : ℕ → ℕ → ℝ) (w : Window K L D)
    (v : Option (Window K L D)) (q : Fin K × Fin (L+1)) : ℝ :=
  θ (q.1.val + (w.cols q.1).value q.2.val) (q.1.val + q.2.val) *
    (DetStructures.delta (w.ring q.1 q.2.val) v - DetStructures.delta (some w) v)

/-- The generator restricted to the bounded first-column diagrams,
with an accumulating cemetery state. -/
def sourceGenerator (θ : ℕ → ℕ → ℝ) :
    Option (Window K L D) → Option (Window K L D) → ℝ
  | none, _ => 0
  | some w, v => ∑ q : Fin K × Fin (L+1), clockContribution θ w v q

private theorem sourceGenerator_eq_sum_active (θ : ℕ → ℕ → ℝ)
    (w : Window K L D) (v : Option (Window K L D)) :
    sourceGenerator θ (some w) v =
      ∑ q : ActiveClock w, clockContribution θ w v q.val := by
  let p (q : Fin K × Fin (L+1)) := (w.cols q.1).Available q.2.val
  let S := (Finset.univ : Finset (Fin K × Fin (L+1))).filter p
  change (∑ q, clockContribution θ w v q) = _
  calc
    _ = ∑ q ∈ S, clockContribution θ w v q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q _ hq
      have hb : ¬ (w.cols q.1).Available q.2.val :=
        fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [clockContribution,ring_eq_some_of_blocked w q.1 q.2.val hb]
    _ = _ := Finset.sum_subtype S (by simp [S,p]) _

private theorem delta_transpose (u v : Option (Window K L D)) :
    (DetStructures.delta (u.map transpose) (v.map transpose) : ℝ) =
      DetStructures.delta u v := by
  have h : u.map transpose = v.map transpose ↔ u = v :=
    (transposeEquiv (K := K) (L := L) (D := D)).optionCongr.injective.eq_iff
  by_cases he : u = v
  · subst v
    simp [DetStructures.delta]
  · have he' := not_congr h |>.2 he
    simp [DetStructures.delta,he,he']

/-- The exact finite signed generators are conjugate, before solving
the forward equations. Exit rates at the two outer bounds are included. -/
theorem sourceGenerator_transpose (θ : ℕ → ℕ → ℝ) (u v : Option (Window K L D)) :
    sourceGenerator (fun x n => θ n x) (u.map transpose) (v.map transpose) =
      sourceGenerator θ u v := by
  cases u with
  | none => rfl
  | some w =>
    simp only [Option.map_some]
    rw [sourceGenerator_eq_sum_active,sourceGenerator_eq_sum_active]
    symm
    apply Fintype.sum_equiv (activeClockEquiv w)
    intro q
    symm
    have he := FiniteColumn.available_cutoff_at q.property
    have hout := ring_transpose w q.val.1 q.val.2.val q.property
    unfold clockContribution
    change θ (q.val.1.val + (w.cols q.val.1).value q.val.2.val)
      (q.val.1.val + (w.cols q.val.1).cutoff ((w.cols q.val.1).value q.val.2.val)) *
        (DetStructures.delta (w.transpose.ring q.val.1 ((w.cols q.val.1).value q.val.2.val))
          (v.map transpose) - DetStructures.delta (some w.transpose) (v.map transpose)) = _
    have hd1 : (DetStructures.delta (w.transpose.ring q.val.1 ((w.cols q.val.1).value q.val.2.val))
        (v.map transpose) : ℝ) = DetStructures.delta (w.ring q.val.1 q.val.2.val) v :=
      (congrArg (fun s => DetStructures.delta s (v.map transpose)) hout.symm).trans
        (delta_transpose _ _)
    have hd2 : (DetStructures.delta (some w.transpose) (v.map transpose) : ℝ) =
        DetStructures.delta (some w) v := by
      simpa only [Option.map_some] using delta_transpose (some w) v
    rw [he, hd1, hd2]

end InhomogeneousModels.HeightDualityBirthWindow.Window
