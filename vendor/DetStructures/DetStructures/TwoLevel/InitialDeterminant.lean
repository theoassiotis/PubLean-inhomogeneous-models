module
public import DetStructures.TwoLevel.InitialDeterminant.Peeling

/-! Proposition 2.8's zero-time identity for the actual block determinant
of Definition 2.5, arXiv:1910.09500v3. The proof uses finite endpoint
peeling and the independently proved one-particle initial condition. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DetStructures.InitialDeterminant

/-- Prefix equality and the two deleted endpoints recover the original state. -/
theorem eq_of_shorten_eq {n : ℕ} (q r : TwoLevel (n+1))
    (hu : upperRow q (Fin.last (n+1)) = upperRow r (Fin.last (n+1)))
    (hl : lowerRow q (Fin.last n) = lowerRow r (Fin.last n))
    (hs : shorten q = shorten r) : q = r := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last => exact hl
    | cast i => exact congrArg (fun z => lowerRow z i) hs
  · apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last => exact hu
    | cast i => exact congrArg (fun z => upperRow z i) hs

theorem zero_level_eq_iff (q r : TwoLevel 0) :
    upperRow q 0 = upperRow r 0 ↔ q = r := by
  constructor
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Fin.elim0 i
    · apply Subtype.ext
      funext i
      change upperRow q i = upperRow r i
      simpa only [Fin.fin_one_eq_zero i] using h
  · intro h
    exact congrArg (fun z => upperRow z 0) h

end InitialDeterminant

/-- The exact two-level determinant has the Kronecker initial condition.
No positivity, semigroup law, or determinant-to-clock identity is assumed. -/
theorem twoKernel_zero (E : Environment) (n : ℕ) (q r : TwoLevel n) :
    twoKernel E n 0 (lowerRow q) (lowerRow r) (upperRow q) (upperRow r) = delta q r := by
  classical
  induction n with
  | zero =>
    rw [twoKernel_zero_level, birth_zero]
    simp only [delta, InitialDeterminant.zero_level_eq_iff]
    by_cases h : q = r <;> simp [h]
  | succ n ih =>
    change (InitialDeterminant.initialMatrix E q r).det = delta q r
    rcases lt_trichotomy (upperRow q (Fin.last (n+1)))
        (upperRow r (Fin.last (n+1))) with hu | hu | hu
    · rw [InitialDeterminant.initial_upper_lt E q r hu]
      have hne : q ≠ r := by intro h; subst r; exact (lt_irrefl _ hu)
      simp [delta, hne]
    · rw [InitialDeterminant.initial_upper_eq E q r hu]
      rcases lt_trichotomy (lowerRow q (Fin.last n))
          (lowerRow r (Fin.last n)) with hl | hl | hl
      · rw [InitialDeterminant.reduced_lower_lt E q r hl]
        have hne : q ≠ r := by intro h; subst r; exact (lt_irrefl _ hl)
        simp [delta, hne]
      · rw [InitialDeterminant.reduced_lower_eq E q r hl]
        have hi := ih (InitialDeterminant.shorten q) (InitialDeterminant.shorten r)
        change (InitialDeterminant.initialMatrix E (InitialDeterminant.shorten q)
          (InitialDeterminant.shorten r)).det = _ at hi
        rw [hi]
        have heq : InitialDeterminant.shorten q = InitialDeterminant.shorten r ↔ q = r :=
          ⟨InitialDeterminant.eq_of_shorten_eq q r hu hl,
            fun h => congrArg InitialDeterminant.shorten h⟩
        simp only [delta, heq]
        by_cases h : q = r <;> simp [h]
      · rw [InitialDeterminant.reduced_lower_gt E q r hl]
        have hne : q ≠ r := by intro h; subst r; exact (lt_irrefl _ hl)
        simp [delta, hne]
    · rw [InitialDeterminant.initial_upper_gt E q r hu]
      have hne : q ≠ r := by intro h; subst r; exact (lt_irrefl _ hu)
      simp [delta, hne]

end DetStructures
