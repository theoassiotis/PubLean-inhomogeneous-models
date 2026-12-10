module

public import DetStructures.Patterns

/-! Exact raw-array compatibility of lower-level projection and the literal
clock rule in Section 1.2, arXiv:1910.09500v3. No admissibility premise is
needed for clock compatibility. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace DetStructures

/-- Projection preserves every entry lying inside its square. -/
theorem entry_project {M N : ℕ} (a : State N) {m j : ℕ} (hm : m < M) (hj : j < M) :
    entry (project M a) m j = entry a m j := by
  simp [entry, project, hm, hj]

theorem project_project {K M N : ℕ} (hKM : K ≤ M) (a : State N) :
    project K (project M a) = project K a := by
  funext m j
  exact entry_project a (m.isLt.trans_le hKM) (j.isLt.trans_le hKM)

theorem packed_project {M N : ℕ} (hMN : M ≤ N) : project M (packed N) = packed M := by
  funext m j
  have hm : m.val < N := m.isLt.trans_le hMN
  have hj : j.val < N := j.isLt.trans_le hMN
  simp [project, entry, hm, hj, packed]

theorem project_admissible {M N : ℕ} (hMN : M ≤ N) (a : State N) (ha : Admissible a) :
    Admissible (project M a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m j hmj
    have hm : m.val < N := m.isLt.trans_le hMN
    have hj : j.val < N := j.isLt.trans_le hMN
    simpa only [project, entry, hm, hj, dite_true] using
      ha.1 ⟨m.val, hm⟩ ⟨j.val, hj⟩ hmj
  · intro m j k hjk hkm
    have hm : m.val < N := m.isLt.trans_le hMN
    have hj : j.val < N := j.isLt.trans_le hMN
    have hk : k.val < N := k.isLt.trans_le hMN
    simpa only [project, entry, hm, hj, hk, dite_true] using
      ha.2.1 ⟨m.val, hm⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hjk hkm
  · intro m j hm hj
    have hm' : m < M := by omega
    have hj' : j < M := by omega
    have hj1 : j + 1 < M := by omega
    rw [entry_project a hm hj', entry_project a hm' hj', entry_project a hm hj1]
    exact ha.2.2 m j (hm.trans_le hMN) hj

theorem blocked_project_iff {M N : ℕ} (a : State N) {n i : ℕ}
    (hn : n < M) (hi : i < M) :
    Blocked (project M a) n i ↔ Blocked a n i := by
  have hn' : n - 1 < M := by omega
  unfold Blocked
  rw [entry_project a hn' hi, entry_project a hn hi]

/-- Every entry used along an active lower push diagonal remains in the lower square. -/
theorem pushes_project_iff {M N : ℕ} (a : State N) {n i m j : ℕ}
    (hin : i ≤ n) (hm : m < M) :
    Pushes (project M a) n i m j ↔ Pushes a n i m j := by
  constructor
  · rintro ⟨hnm, hj, hp⟩
    refine ⟨hnm, hj, ?_⟩
    intro l hl
    have hl' := Finset.mem_Ico.mp hl
    have hlM : l < M := by omega
    have hl1M : l + 1 < M := by omega
    have hiM : i + (l - n) < M := by omega
    have hi1M : i + (l + 1 - n) < M := by omega
    have hh := hp l hl
    rwa [entry_project a hl1M hi1M, entry_project a hlM hiM] at hh
  · rintro ⟨hnm, hj, hp⟩
    refine ⟨hnm, hj, ?_⟩
    intro l hl
    have hl' := Finset.mem_Ico.mp hl
    have hlM : l < M := by omega
    have hl1M : l + 1 < M := by omega
    have hiM : i + (l - n) < M := by omega
    have hi1M : i + (l + 1 - n) < M := by omega
    rw [entry_project a hl1M hi1M, entry_project a hlM hiM]
    exact hp l hl

/-- A lower clock has exactly the same projected action on every raw array. -/
theorem project_jump_of_lt {M N : ℕ} (hMN : M ≤ N) (a : State N) (n i : Fin N)
    (hn : n.val < M) (hi : i.val < M) :
    project M (jump a n i) = jump (project M a) ⟨n.val, hn⟩ ⟨i.val, hi⟩ := by
  have hb := blocked_project_iff a hn hi
  by_cases hactive : i ≤ n ∧ ¬ Blocked a n i
  · have hactive' : (⟨i.val, hi⟩ : Fin M) ≤ ⟨n.val, hn⟩ ∧
        ¬ Blocked (project M a) n i :=
      ⟨hactive.1, fun h => hactive.2 (hb.mp h)⟩
    funext m j
    change entry (jump a n i) m.val j.val = _
    rw [entry_jump_of_active a n i hactive (m.isLt.trans_le hMN) (j.isLt.trans_le hMN)]
    rw [jump, ite_eq_left hactive']
    rw [pushes_project_iff a (show i.val ≤ n.val from hactive.1) m.isLt]
    rfl
  · have hactive' : ¬ ((⟨i.val, hi⟩ : Fin M) ≤ ⟨n.val, hn⟩ ∧
        ¬ Blocked (project M a) n i) := by
      rintro ⟨hin, hnb⟩
      exact hactive ⟨hin, fun h => hnb (hb.mpr h)⟩
    rw [jump, ite_eq_right hactive, jump, ite_eq_right hactive']

/-- A clock at or above the projection cutoff cannot change any lower entry. -/
theorem project_jump_of_le {M N : ℕ} (hMN : M ≤ N) (a : State N) (n i : Fin N)
    (hn : M ≤ n.val) : project M (jump a n i) = project M a := by
  funext m j
  have hm : m.val < N := m.isLt.trans_le hMN
  have hj : j.val < N := j.isLt.trans_le hMN
  have hp : ¬ Pushes a n i m j := by
    intro hp
    have hh := hp.1
    omega
  unfold project jump
  split_ifs <;> simp [entry, hm, hj, hp]

/-- A square cell to the right of its triangular row is not an active clock. -/
theorem jump_eq_self_of_index_gt {N : ℕ} (a : State N) (n i : Fin N) (hni : n < i) :
    jump a n i = a := by
  simp [jump, not_le_of_gt hni]

end DetStructures
