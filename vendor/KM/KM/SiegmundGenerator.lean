module

public import KM.Statements

/-! The local generator calculation underlying Lemma 2.1 of
arXiv:1709.10444v2. This is not yet a lift to the semigroups. -/
@[expose] public section
namespace KM

theorem generatorSiegmund (R : Rates) : GeneratorSiegmund R := by
  intro x y
  by_cases he : x = y
  · subst x
    simp [show ¬ y + 1 ≤ y by omega, show y - 1 ≤ y by omega,
      show y ≤ y + 1 by omega, show ¬ y ≤ y - 1 by omega]
  by_cases hs : x = y + 1
  · subst x
    simp [show ¬ y + 1 + 1 ≤ y by omega, show ¬ y + 1 ≤ y by omega,
      show ¬ y + 1 ≤ y - 1 by omega]
  by_cases hlt : x < y
  · simp [show x + 1 ≤ y by omega, show x ≤ y by omega,
      show x - 1 ≤ y by omega, show x ≤ y + 1 by omega,
      show x ≤ y - 1 by omega]
  · simp [show ¬ x + 1 ≤ y by omega, show ¬ x ≤ y by omega,
      show ¬ x - 1 ≤ y by omega, show ¬ x ≤ y + 1 by omega,
      show ¬ x ≤ y - 1 by omega]

#print axioms generatorSiegmund
end KM
