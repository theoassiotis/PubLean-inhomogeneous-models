module

public import InhomogeneousModels.HeightDualityCorners

/-! The site trials in §11 under the height transpose. A geometric
move scans horizontal sites in one shifted column row. Each relevant
trial becomes exactly one Bernoulli decision on the dual column. -/
@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality.FiniteColumn

/-- A geometric column must advance from the pushed lower bound and
stop at or before the old row above. At row zero there is no cap. -/
structure GeometricSupport (old lower next : FiniteColumn) : Prop where
  floor : ∀ r, max (old.value r) (lower.value r) ≤ next.value r
  cap : ∀ r, next.value (r+1) ≤ old.value r

/-- The support after the Bernoulli push and the updated cap. The cap
itself follows from antitonicity of the new column. -/
structure BernoulliSupport (old lower next : FiniteColumn) : Prop where
  floor : ∀ c, max (old.value c) (lower.value c) ≤ next.value c
  unit : ∀ c, next.value c ≤ old.value c + 1

theorem GeometricSupport.transpose {f l g : FiniteColumn} (h : GeometricSupport f l g) :
    BernoulliSupport f.transpose l.transpose g.transpose := by
  constructor
  · intro c
    exact max_le (cutoff_mono (fun r => (le_max_left _ _).trans (h.floor r)) c)
      (cutoff_mono (fun r => (le_max_right _ _).trans (h.floor r)) c)
  · intro c
    change g.cutoff c ≤ f.cutoff c + 1
    have hf := f.cutoff_spec c
    have hg := (g.lt_cutoff_iff c (f.cutoff c+1))
    have hc := (h.cap (f.cutoff c)).trans hf
    omega

theorem BernoulliSupport.transpose {f l g : FiniteColumn} (h : BernoulliSupport f l g) :
    GeometricSupport f.transpose l.transpose g.transpose := by
  constructor
  · intro c
    exact max_le (cutoff_mono (fun r => (le_max_left _ _).trans (h.floor r)) c)
      (cutoff_mono (fun r => (le_max_right _ _).trans (h.floor r)) c)
  · intro c
    change g.cutoff (c+1) ≤ f.cutoff c
    have hf := f.cutoff_spec c
    have hg := (g.lt_cutoff_iff (c+1) (f.cutoff c))
    have hc := (h.unit (f.cutoff c)).trans (Nat.succ_le_succ hf)
    omega

theorem geometricSupport_iff_bernoulliSupport_transpose (f l g : FiniteColumn) :
    GeometricSupport f l g ↔ BernoulliSupport f.transpose l.transpose g.transpose :=
  ⟨fun h => h.transpose, fun h => by simpa only [transpose_transpose] using h.transpose⟩

/-- Successful geometric trials occur at all visited free sites;
a push to the floor consumes no trial. -/
def GeometricYes (f l g : FiniteColumn) (r c : ℕ) : Prop :=
  max (f.value r) (l.value r) ≤ c ∧ c < g.value r

/-- At the forced upper cap the geometric walk uses no stopping trial. -/
def GeometricNo (f g : FiniteColumn) (r c : ℕ) : Prop :=
  c = g.value r ∧ (r = 0 ∨ c < f.value (r-1))

/-- A Bernoulli trial can affect the result precisely when the updated
floor does not push and the updated cap does not block. -/
def BernoulliFree (f l g : FiniteColumn) (c : ℕ) : Prop :=
  l.value c ≤ f.value c ∧ (c = 0 ∨ f.value c < g.value (c-1))

private theorem cutoff_eq_iff_bound (f : FiniteColumn) (r c : ℕ) :
    f.cutoff c = r ↔ f.value r ≤ c ∧ (r = 0 ∨ c < f.value (r-1)) := by
  constructor
  · intro he
    have hh := f.cutoff_spec c
    rw [he] at hh
    refine ⟨hh,?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    · exact Or.inr ((f.lt_cutoff_iff c (r-1)).mp (by omega))
  · rintro ⟨hfc,hr⟩
    have hh := f.lt_cutoff_iff c r
    rcases hr with hr | hr
    · omega
    · have hlt := (f.lt_cutoff_iff c (r-1)).mpr hr
      omega

private theorem cutoff_le_iff_value_le (f : FiniteColumn) (c r : ℕ) :
    f.cutoff c ≤ r ↔ f.value r ≤ c := by
  simpa only [not_lt] using not_congr (f.lt_cutoff_iff c r)

/-- Exact index matching for successes. The single Bernoulli trial at
dual shifted level c takes place at old dual shifted site r. -/
theorem geometricYes_iff_dualBernoulliYes {f l g : FiniteColumn}
    (h : GeometricSupport f l g) (r c : ℕ) :
    GeometricYes f l g r c ↔
      r = f.cutoff c ∧ BernoulliFree f.transpose l.transpose g.transpose c ∧
        f.cutoff c < g.cutoff c := by
  change (max (f.value r) (l.value r) ≤ c ∧ c < g.value r) ↔
    r = f.cutoff c ∧ (l.cutoff c ≤ f.cutoff c ∧
      (c = 0 ∨ f.cutoff c < g.cutoff (c-1))) ∧ f.cutoff c < g.cutoff c
  constructor
  · rintro ⟨hfloor,hg⟩
    obtain ⟨hf,hl⟩ := max_le_iff.mp hfloor
    have he : f.cutoff c = r := (cutoff_eq_iff_bound f r c).mpr ⟨hf,by
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have hc := h.cap (r-1)
        rw [show r-1+1 = r by omega] at hc
        exact hg.trans_le hc
        ⟩
    have hl' := (cutoff_le_iff_value_le l c r).mpr hl
    have hg' := (g.lt_cutoff_iff c r).mpr hg
    rw [he]
    refine ⟨rfl, ⟨hl',?_⟩, hg'⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · exact Or.inr ((g.lt_cutoff_iff (c-1) r).mpr (by omega))
  · rintro ⟨rfl,⟨hl,_⟩,hg⟩
    exact ⟨max_le (f.cutoff_spec c) ((cutoff_le_iff_value_le l c (f.cutoff c)).mp hl),
      (g.lt_cutoff_iff c (f.cutoff c)).mp hg⟩

/-- Exact index matching for failures. A blocked Bernoulli update and
a geometric walk stopped by its old cap both contribute factor one. -/
theorem geometricNo_iff_dualBernoulliNo {f l g : FiniteColumn}
    (h : GeometricSupport f l g) (r c : ℕ) :
    GeometricNo f g r c ↔
      r = f.cutoff c ∧ BernoulliFree f.transpose l.transpose g.transpose c ∧
        g.cutoff c = f.cutoff c := by
  change (c = g.value r ∧ (r = 0 ∨ c < f.value (r-1))) ↔
    r = f.cutoff c ∧ (l.cutoff c ≤ f.cutoff c ∧
      (c = 0 ∨ f.cutoff c < g.cutoff (c-1))) ∧ g.cutoff c = f.cutoff c
  constructor
  · rintro ⟨hc,hr⟩
    obtain ⟨hf,hl⟩ := max_le_iff.mp (h.floor r)
    rw [← hc] at hf hl
    have he : f.cutoff c = r := (cutoff_eq_iff_bound f r c).mpr ⟨hf,hr⟩
    have hle := cutoff_mono (fun r => (le_max_left _ _).trans (h.floor r)) c
    have hg : g.cutoff c = r := by
      have hs := (cutoff_le_iff_value_le g c r).mpr hc.ge
      omega
    rw [he]
    refine ⟨rfl,⟨(cutoff_le_iff_value_le l c r).mpr hl,?_⟩,hg⟩
    by_cases hz : c = 0
    · exact Or.inl hz
    · exact Or.inr ((g.lt_cutoff_iff (c-1) r).mpr (by omega))
  · rintro ⟨he,⟨_,hfree⟩,hg⟩
    have hup := g.cutoff_spec c
    rw [hg, ← he] at hup
    have hlo : c ≤ g.value r := by
      rcases hfree with hzero | hpos
      · omega
      · have hlt := (g.lt_cutoff_iff (c-1) (f.cutoff c)).mp hpos
        rw [← he] at hlt
        omega
    exact ⟨le_antisymm hlo hup, ((cutoff_eq_iff_bound f r c).mp he.symm).2⟩

end InhomogeneousModels.HeightDuality.FiniteColumn
