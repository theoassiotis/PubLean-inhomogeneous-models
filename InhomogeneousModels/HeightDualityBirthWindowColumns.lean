module

public import InhomogeneousModels.HeightDualityBirthWindowLocal

/-! Complete first-column content of the finite live-window observation. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels.HeightDualityBirthWindow
open HeightDuality

theorem finiteValue_antitone {N : ℕ} (z : Array N) (i r s : ℕ) (hrs : r ≤ s)
    (hs : i+s < N) : finiteValue z i s  ≤  finiteValue z i r := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hrs ih =>
    exact (finiteValue_succ_le z i s (by omega)).trans (ih (by omega))

/-- A live observation determines every finite-depth column entry, including
all entries below the observed zero boundary. -/
theorem observe_some_values {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N)
    (w : Window K L D) (hw : observe hN z = some w) (i : Fin K) (r : ℕ) (hr : i.val+r < N) :
    finiteValue z i.val r = (w.cols i).value r := by
  have hv := (observe_eq_some_iff hN z w).1 hw
  by_cases hL : r ≤ L
  · exact hv i r hL
  · have hz := finiteValue_antitone z i.val L r (by omega) hr
    rw [hv i L le_rfl,w.tail i L le_rfl] at hz
    rw [Nat.eq_zero_of_le_zero hz,w.tail i r (by omega)]

/-- Exact raw-particle adapter for consumers using first-column agreement. -/
theorem observe_some_particle {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N)
    (w : Window K L D) (hw : observe hN z = some w)
    (n : Fin N) (i : Fin (n.val+1)) (hi : i.val < K) :
    z.val n i = (w.extend.val.truncate N).val n i := by
  have hv := observe_some_values hN z w hw ⟨i.val,hi⟩ (n.val-i.val)
    (by change i.val+(n.val-i.val) < N; have := i.isLt; have := n.isLt; omega)
  have hp := finite_particle_eq z ⟨n,i⟩
  rw [hv] at hp
  change z.val n i = i.val+(w.extendColumn i.val).value (n.val-i.val)
  rw [Window.extendColumn_of_lt w hi]
  exact hp

/-- Conversely, the full first-column agreement implies the same observation;
the proof only needs its finite boundary subtable. -/
theorem observe_eq_of_firstColumns {K L D N : ℕ} (hN : K+L ≤ N) (z y : Array N)
    (h : ∀ (n : Fin N) (i : Fin (n.val+1)), i.val < K → z.val n i=y.val n i) :
    observe (D:=D) hN z = observe (D:=D) hN y := by
  have hv (i : Fin K) (r : ℕ) (hr : r ≤ L) : finiteValue z i.val r=finiteValue y i.val r := by
    rw [finiteValue_eq _ _ _ (by have := i.isLt; omega),
      finiteValue_eq _ _ _ (by have := i.isLt; omega)]
    rw [h _ _ i.isLt]
  cases hz : observe (D:=D) hN z with
  | some w =>
    symm
    exact (observe_eq_some_iff hN y w).2 (fun i r hr =>
      (hv i r hr).symm.trans ((observe_eq_some_iff hN z w).1 hz i r hr))
  | none =>
    cases hy : observe (D:=D) hN y with
    | none => rfl
    | some w =>
      have he := (observe_eq_some_iff hN z w).2 (fun i r hr =>
        (hv i r hr).trans ((observe_eq_some_iff hN y w).1 hy i r hr))
      rw [hz] at he
      cases he

end InhomogeneousModels.HeightDualityBirthWindow
