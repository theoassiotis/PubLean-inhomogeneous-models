module
public import DetStructures.TwoLevel.UpperMarginal

/-! A finite upper interlacing fibre is a product of adjacent boundary intervals. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TL.LowerMarginal

def boundary {n : ℕ} (v : Row n) (B : ℕ) : Row (n + 2) :=
  Fin.cases 0 (fun i => Fin.lastCases B (fun j => v j + 1) i)

@[simp] theorem boundary_zero {n : ℕ} (v : Row n) (B : ℕ) : boundary v B 0 = 0 := rfl

@[simp] theorem boundary_last {n : ℕ} (v : Row n) (B : ℕ) :
    boundary v B (Fin.last (n + 1)) = B := by
  simp [boundary, ← Fin.succ_last]

@[simp] theorem boundary_middle {n : ℕ} (v : Row n) (B : ℕ) (i : Fin n) :
    boundary v B i.castSucc.succ = v i + 1 := by
  simp [boundary]

@[simp] theorem boundary_middle' {n : ℕ} (v : Row n) (B : ℕ) (i : Fin n) :
    boundary v B i.succ.castSucc = v i + 1 := by
  simpa only [Fin.succ_castSucc] using boundary_middle v B i

theorem interlaces_boundary_iff {n : ℕ} (v : Row n) (B : ℕ) (z : Row (n + 1)) :
    Interlaces z (boundary v B) ↔ Interlaces v z ∧ z (Fin.last n) < B := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      have h₁ := (h i.castSucc).2
      have h₂ := (h i.succ).1
      simp only [boundary_middle, boundary_middle'] at h₁ h₂
      exact ⟨by omega, by omega⟩
    · have hh := (h (Fin.last n)).2
      simpa only [Fin.succ_last, boundary_last] using hh
  · rintro ⟨h, hB⟩ j
    constructor
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simpa only [boundary_middle', Nat.succ_le_iff] using (h i).2
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.succ_last, boundary_last] using hB
      · simpa only [boundary_middle, Nat.lt_succ_iff] using (h i).1

theorem upper_strictMono_of_interlaces {n : ℕ} {v : Row n} {z : Row (n + 1)}
    (hz : Interlaces v z) : StrictMono z := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (hz i).1.trans_lt (hz i).2

theorem boundary_adjacent_le {n : ℕ} (v : W n) (B : ℕ)
    (hB : ∀ i, v.val i + 1 ≤ B) (i : Fin (n + 1)) :
    boundary v.val B i.castSucc ≤ boundary v.val B i.succ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.castSucc_zero, boundary_zero]
    exact Nat.zero_le _
  · rw [boundary_middle']
    by_cases hl : j.succ = Fin.last n
    · rw [hl, Fin.succ_last, boundary_last]
      exact hB j
    · have hj : j.val + 1 < n := by
        have hj := j.isLt
        have hn : j.val + 1 ≠ n := fun he => hl (Fin.ext he)
        omega
      let k : Fin n := ⟨j.val + 1, hj⟩
      have he : j.succ = k.castSucc := Fin.ext rfl
      rw [he, boundary_middle]
      exact Nat.add_le_add_right (v.property.monotone (show j ≤ k by exact Nat.le_succ j.val)) 1

theorem finite_upper_box_sum (E : Environment) (n : ℕ) (t : ℝ)
    (y v : Row n) (x : Row (n + 1)) (B : ℕ) :
    (∑ z ∈ KM.CountableCauchyBinet.box (n + 1) B,
      if Interlaces v z.val then twoKernel E n t y v x z.val else 0) =
      ∑ z ∈ interlacingRows (boundary v B), twoKernel E n t y v x z := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hz
    rw [mem_interlacingRows, interlaces_boundary_iff]
    exact ⟨hi, (KM.CountableCauchyBinet.mem_box z).mp hb (Fin.last n)⟩
  · intro z hz w hw heq
    exact Subtype.ext heq
  · intro z hz
    obtain ⟨hi, hb⟩ := (interlaces_boundary_iff v B z).mp ((mem_interlacingRows _ _).mp hz)
    let zw : W (n + 1) := ⟨z, upper_strictMono_of_interlaces hi⟩
    refine ⟨zw, Finset.mem_filter.mpr ⟨?_, hi⟩, rfl⟩
    apply (KM.CountableCauchyBinet.mem_box zw).mpr
    intro i
    exact (zw.property.monotone (Fin.le_last i)).trans_lt hb
  · intro z hz
    rfl

end DetStructures.TL.LowerMarginal
