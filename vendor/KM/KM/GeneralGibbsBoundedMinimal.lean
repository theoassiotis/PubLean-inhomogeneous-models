module

public import KM.GeneralGibbsKilledBoxes

/-! The killed-box exhaustion gives the actual array law's transition
kernel wherever the row rates already have a global bound. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

theorem exists_box_bound {ι : Type*} [Fintype ι] (a : ι → LegalState L A d) :
    ∃ B : ℕ, ∀ j, boxSafe B (a j) := by
  classical
  let f (u : ι × Fin d × Fin d) := ((a u.1).val u.2.1 u.2.2).natAbs
  let B := Finset.univ.sup f
  refine ⟨B, fun j l i => ?_⟩
  let x := (a j).val l i
  have h : x.natAbs ≤ B := Finset.le_sup (f := f) (Finset.mem_univ (j,l,i))
  have hup : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
  have hneg : -x ≤ (x.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -x))
  have hB : (x.natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast h
  change -(B : ℤ) ≤ x ∧ x ≤ (B : ℤ)
  exact ⟨by omega, hup.trans hB⟩

private theorem sample_stays_in_some_box (ω : Sample (L := L) (A := A) (d := d)) (t : ℝ) :
    ∃ B : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ t → boxSafe B (DetStructures.Path.timeState s ω) := by
  classical
  let n := DetStructures.Path.Clock.count t ω.1
  obtain ⟨B, hB⟩ := exists_box_bound (fun i : Fin (n+1) => ω.2 i.val)
  refine ⟨B, fun s hs hst => ?_⟩
  unfold DetStructures.Path.timeState
  split_ifs with h
  · have hcount : DetStructures.Path.Clock.count s ω.1 ≤ n :=
      DetStructures.Path.Clock.count_mono h hs hst
    exact hB ⟨_, Nat.lt_succ_of_le hcount⟩
  · exact hB 0

private theorem sampleLaw_at (E : BoundedArrayRates L A d)
    (t : ℝ) (ht : 0 ≤ t) (a b : LegalState L A d) :
    sampleLaw E a {ω | DetStructures.Path.timeState t ω = b} =
      ENNReal.ofReal (kernel E t a b) := by
  let u : Fin 1 → ℝ≥0 := fun _ => ⟨t,ht⟩
  have hs := DetStructures.Path.pathMeasure_fdd E.clock_pos (hold E) (hold_probability E) a
    u monotone_const (fun _ => b)
  have he : ({ω : Sample (L := L) (A := A) (d := d) |
      (fun j => DetStructures.Path.timeState (u j) ω) = fun _ => b}) =
      {ω | DetStructures.Path.timeState t ω = b} := by
    ext ω
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [he] at hs
  simp only [DetStructures.Path.fdd_delta, u, Fin.prod_univ_zero, mul_one] at hs
  exact hs

/-- The independent finite-box limit agrees with the actual probability
kernel obtained by uniformization whenever a global bound is available. -/
theorem minimalMass_eq_boundedKernel (E : BoundedArrayRates L A d)
    (t : ℝ) (ht : 0 ≤ t) (a b : LegalState L A d) :
    minimalMass E.rates t a b = ENNReal.ofReal (kernel E t a b) := by
  classical
  let μ := sampleLaw E a
  let S (B : ℕ) := DetStructures.Path.JointEvent (boxSafe B) t b
  let atom := {ω : Sample (L := L) (A := A) (d := d) | DetStructures.Path.timeState t ω = b}
  have hbox {B : ℕ} (ha : boxSafe B a) (hb : boxSafe B b) :
      finiteKilledMass E.rates B t a b = μ (S B) :=
    finiteKilledMass_eq_jointEvent_of_local_rates E.rates E B (fun _ _ _ => ⟨rfl,rfl⟩)
      t ht ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨B₀,hB₀⟩ := exists_box_bound (fun x : Bool => if x then a else b)
  have ha : boxSafe B₀ a := hB₀ true
  have hb : boxSafe B₀ b := hB₀ false
  have hmono : Monotone (fun B => S (max B₀ B)) := by
    intro B C hBC ω hω
    exact ⟨hω.1, fun s hs ht => boxSafe_mono (max_le_max_left B₀ hBC) (hω.2 s hs ht)⟩
  have hUnion : (⋃ B : ℕ, S (max B₀ B)) = atom := by
    ext ω
    constructor
    · intro hω
      obtain ⟨B,hB⟩ := mem_iUnion.1 hω
      exact hB.1
    · intro hω
      obtain ⟨B,hB⟩ := sample_stays_in_some_box ω t
      exact mem_iUnion.2 ⟨B, hω, fun s hs ht => boxSafe_mono (le_max_right _ _) (hB s hs ht)⟩
  have hAtom : μ atom = ENNReal.ofReal (kernel E t a b) := sampleLaw_at E t ht a b
  rw [← hAtom]
  apply le_antisymm
  · apply iSup_le
    intro B
    by_cases haB : boxSafe B a
    · by_cases hbB : boxSafe B b
      · rw [hbox haB hbB]
        exact measure_mono (fun _ h => h.1)
      · simp [finiteKilledMass, haB, hbB]
    · simp [finiteKilledMass, haB]
  · rw [← hUnion, Monotone.measure_iUnion hmono]
    apply iSup_le
    intro B
    rw [← hbox (boxSafe_mono (le_max_left _ _) ha) (boxSafe_mono (le_max_left _ _) hb)]
    exact le_iSup (fun C => finiteKilledMass E.rates C t a b) (max B₀ B)

end KM.GeneralGibbs
