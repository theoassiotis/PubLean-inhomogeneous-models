module

public import KM.GeneralGibbsConservativity
public import KM.Graphical.FiniteGraphicalLaw

/-! The one-row array process has the literal original birth–death
semigroup. On the half-line the original zero death rate makes the blocked
wall attempt agree with the source diagonal. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open DetStructures (delta)
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace KM.GeneralGibbs

attribute [local instance] Classical.propDecidable

variable {L : Lattice} {A : Layout}

theorem Layout.size_zero (A : Layout) : A.size 0 = 1 := by cases A <;> rfl

/-- The sole site of a legal one-row array. -/
def bottomSite (a : LegalState L A 1) : Site L :=
  ⟨a.val 0 0, by
    have hs : 0 < A.size (0 : Fin 1).val := by simp [Layout.size_zero]
    have h := a.prop.2.1 0 0 hs
    have he : atCoord a.val 0 0 = a.val 0 0 := atCoord_fin a.val (0 : Fin 1) (0 : Fin 1)
    simpa only [Fin.val_zero, he] using h⟩

/-- Put a site on the one-row clock carrier. -/
def bottomState (A : Layout) (x : Site L) : LegalState L A 1 := by
  refine ⟨fun _ _ => x.val, ?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro l i h
    have hl : l = 0 := Subsingleton.elim _ _
    have hi : i = 0 := Subsingleton.elim _ _
    subst l
    subst i
    simp [Layout.size_zero] at h
  · intro l i hi
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    have h0 : i = 0 := by simpa only [Fin.val_zero, Layout.size_zero, Nat.lt_one_iff] using hi
    subst i
    exact x.prop
  · intro l i j hij hj
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    simp only [Fin.val_zero, Layout.size_zero] at hj
    omega
  · intro l hp hl
    omega

def bottomEquiv (L : Lattice) (A : Layout) : LegalState L A 1 ≃ Site L where
  toFun := bottomSite
  invFun := bottomState A
  left_inv a := Subtype.ext (funext fun i => funext fun j => by
    rw [show i = 0 from Subsingleton.elim _ _, show j = 0 from Subsingleton.elim _ _]
    rfl)
  right_inv x := Subtype.ext rfl

private theorem bottom_state_wall (R : BaseRates L) (x : Site L)
    (h : ¬ InLattice L (x.val - 1)) : R.death x.val = 0 := by
  have hL : L = .halfLine := by
    cases L
    · rfl
    · exact False.elim (h (Or.inl rfl))
  have hx := x.prop.resolve_left (by rw [hL]; decide)
  have hneg : ¬ 0 ≤ x.val - 1 := fun hn => h (Or.inr hn)
  have hz : x.val = 0 := by omega
  rw [hz]
  exact R.admissible.1.2.2 hL

private def shifted (x : ℤ) : Direction → ℤ
  | .right => x+1
  | .left => x-1

private theorem bottom_enabled (a : LegalState L A 1) (δ : Direction) :
    Enabled L A a.val 0 0 δ ↔ InLattice L (shifted (a.val 0 0) δ) := by
  have hpart : ∀ j k, j < k → k < 1 →
      attempted a.val 0 0 δ j < attempted a.val 0 0 δ k := by
    intro j k hj hk
    omega
  have he : atCoord a.val 0 0 = a.val 0 0 := atCoord_fin a.val (0 : Fin 1) (0 : Fin 1)
  simp only [Enabled, Fin.val_zero, Layout.size_zero, Nat.zero_lt_one, true_and, lt_self_iff_false,
    false_implies, and_true]
  rw [show (∀ j k, j < k → k < 1 →
      attempted a.val 0 0 δ j < attempted a.val 0 0 δ k) ↔ True from iff_true_intro hpart,
    and_true]
  simp only [attempted, Function.update_self, he]
  cases δ <;> rfl

private theorem clockMove_bottom_val (a : LegalState L A 1) (δ : Direction) :
    clockMove L A a.val (0,0,δ) 0 0 =
      if InLattice L (shifted (a.val 0 0) δ) then shifted (a.val 0 0) δ else a.val 0 0 := by
  classical
  by_cases h : InLattice L (shifted (a.val 0 0) δ)
  · rw [clockMove, ite_eq_left ((bottom_enabled a δ).2 h), ite_eq_left h]
    simp only [Fin.val_zero, Layout.size_zero, Nat.zero_lt_one, ite_true, propagated, attempted,
      Function.update_self]
    have hh := atCoord_fin a.val (0 : Fin 1) (0 : Fin 1)
    simp only [Fin.val_zero] at hh
    cases δ <;> simp [shifted, hh]
  · rw [clockMove, ite_eq_right (fun he => h ((bottom_enabled a δ).1 he)), ite_eq_right h]

private theorem delta_bottom (a b : Grid 1) : delta a b = delta (a 0 0) (b 0 0) := by
  classical
  have hh : a = b ↔ a 0 0 = b 0 0 :=
    ⟨fun h => h ▸ rfl, fun h => funext fun i => funext fun j => by
      rw [show i = 0 from Subsingleton.elim _ _, show j = 0 from Subsingleton.elim _ _]
      exact h⟩
  simp [delta, hh]

private theorem direction_sum (f : Direction → ℝ) :
    (∑ δ, f δ) = f .left + f .right := by
  simp [Finset.univ, Fintype.elems, add_comm]

private theorem array_clock_one (R : BaseRates L) (a b : LegalState L A 1) :
    clockGenerator L A (fun _ => R.rates) a.val b.val =
      ∑ δ : Direction, (match δ with | .right => R.birth (a.val 0 0) | .left => R.death (a.val 0 0)) *
        (delta (if InLattice L (shifted (a.val 0 0) δ) then shifted (a.val 0 0) δ else a.val 0 0)
          (b.val 0 0) - delta (a.val 0 0) (b.val 0 0)) := by
  simp only [clockGenerator, Fintype.sum_prod_type, Fin.sum_univ_one, clockRate, Fin.val_zero,
    Layout.size_zero, Nat.zero_lt_one, ite_true, delta_bottom, clockMove_bottom_val, BaseRates.rates]
  rfl

/-- Equality of the literal one-row and original-site generators. -/
theorem clockGenerator_bottom (R : BaseRates L) (a b : LegalState L A 1) :
    clockGenerator L A (fun _ => R.rates) a.val b.val =
      KM.generator R.rates false (bottomSite a).val (bottomSite b).val := by
  rw [array_clock_one, direction_sum]
  let x := (bottomSite a).val
  let y := (bottomSite b).val
  have hx : InLattice L x := (bottomSite a).prop
  have hy : InLattice L y := (bottomSite b).prop
  have hright : InLattice L (x+1) := by
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hleft :
      R.death x * (delta (if InLattice L (x-1) then x-1 else x) y - delta x y) =
        R.death x * (delta (x-1) y - delta x y) := by
    by_cases h : InLattice L (x-1)
    · rw [ite_eq_left h]
    · rw [bottom_state_wall R (bottomSite a) h, zero_mul, zero_mul]
  change R.death x * (delta (if InLattice L (x-1) then x-1 else x) y - delta x y) +
      R.birth x * (delta (if InLattice L (x+1) then x+1 else x) y - delta x y) = _
  rw [hleft, ite_eq_left hright, KM.generator]
  have hxy : InLattice R.rates.lattice x ∧ InLattice R.rates.lattice y := ⟨hx,hy⟩
  rw [ite_eq_left hxy]
  simp only [activeRates, Bool.false_eq_true, ite_false, BaseRates.rates]
  have he (u v : ℤ) (birth death : ℝ) :
      death * (delta (u-1) v - delta u v) + birth * (delta (u+1) v - delta u v) =
        if v = u then -(birth+death) else if v = u+1 then birth else if v = u-1 then death else 0 := by
    by_cases hv : v = u
    · subst v
      simp [delta, show u-1 ≠ u by omega, show u+1 ≠ u by omega]
    · by_cases hplus : v = u+1
      · subst v
        simp [delta, show u+1 ≠ u by omega, show u ≠ u+1 by omega,
          show u-1 ≠ u+1 by omega]
      · by_cases hminus : v = u-1
        · subst v
          simp [delta, show u-1 ≠ u by omega, show u-1 ≠ u+1 by omega,
            show u ≠ u-1 by omega, show u+1 ≠ u-1 by omega]
        · simp [delta, hv, Ne.symm hv, hplus, Ne.symm hplus, hminus, Ne.symm hminus]
  exact he x y (R.birth x) (R.death x)

private theorem boxSafe_bottom_iff (B : ℕ) (a : LegalState L A 1) :
    boxSafe B a ↔ (bottomSite a).val ∈ Icc (-(B : ℤ)) (B : ℤ) := by
  constructor
  · exact fun h => h 0 0
  · intro h l i
    rw [show l = 0 from Subsingleton.elim _ _, show i = 0 from Subsingleton.elim _ _]
    exact h

private def bottomBoxIndex (B : ℕ) (a : BoxState L A 1 B) : Fin (2*B+1) :=
  Classical.choose (Graphical.FiniteGraphicalLaw.boxSite_surjective B
    (show (bottomSite a.val).val ∈ Graphical.FiniteGraphicalLaw.signedSites B from
      Finset.mem_Icc.mpr ((boxSafe_bottom_iff B a.val).1 a.prop)))

private theorem boxSite_bottomBoxIndex (B : ℕ) (a : BoxState L A 1 B) :
    boxSite B (bottomBoxIndex B a) = (bottomSite a.val).val :=
  Classical.choose_spec (Graphical.FiniteGraphicalLaw.boxSite_surjective B
    (Finset.mem_Icc.mpr ((boxSafe_bottom_iff B a.val).1 a.prop)))

private theorem bottomBoxIndex_injective (B : ℕ) :
    Function.Injective (bottomBoxIndex (L := L) (A := A) B) := by
  intro a b h
  have hh := congrArg (boxSite B) h
  rw [boxSite_bottomBoxIndex, boxSite_bottomBoxIndex] at hh
  exact Subtype.ext ((bottomEquiv L A).injective (Subtype.ext hh))

private theorem boxSite_outside_bottomBoxIndex (B : ℕ) {i : Fin (2*B+1)}
    (hi : i ∉ range (bottomBoxIndex (L := L) (A := A) B)) : ¬ InLattice L (boxSite B i) := by
  intro h
  let x : Site L := ⟨boxSite B i,h⟩
  let a := (bottomEquiv L A).symm x
  have hx : bottomSite a = x := (bottomEquiv L A).apply_symm_apply x
  have hbox : boxSafe B a := (boxSafe_bottom_iff B a).2 (by
    rw [hx]
    exact Finset.mem_Icc.mp (Graphical.FiniteGraphicalLaw.boxSite_mem B i))
  apply hi
  refine ⟨⟨a,hbox⟩, Graphical.FiniteGraphicalLaw.boxSite_injective B ?_⟩
  rw [boxSite_bottomBoxIndex, hx]

private theorem bottomBoxExp_eq (R : BaseRates L) (B : ℕ) (t : ℝ)
    (a b : BoxState L A 1 B) :
    NormedSpace.exp (t • boxGenerator R.rates false B)
      (bottomBoxIndex B a) (bottomBoxIndex B b) =
    NormedSpace.exp (t • finiteBoxGenerator L A (fun _ : Fin 1 => R.rates) B) a b := by
  classical
  let G := boxGenerator R.rates false B
  let Q := finiteBoxGenerator L A (fun _ : Fin 1 => R.rates) B
  let p := G + 1
  let q := Q + 1
  have hp := FiniteBoxComparison.poissonEvolution_finite 1 p t (bottomBoxIndex B a) (bottomBoxIndex B b)
  have hq := FiniteBoxComparison.poissonEvolution_finite 1 q t a b
  simp only [p, q, add_sub_cancel_right, one_smul] at hp hq
  change NormedSpace.exp (t • G) _ _ = NormedSpace.exp (t • Q) _ _
  rw [← hp, ← hq]
  unfold DetStructures.poissonEvolution
  congr 1
  apply tsum_congr
  intro n
  congr 1
  rw [FiniteBoxComparison.matrixPower_finite q]
  apply FiniteBoxComparison.matrixPower_restrict p q (bottomBoxIndex B) (bottomBoxIndex_injective B)
  · intro u v
    have hm : G (bottomBoxIndex B u) (bottomBoxIndex B v) = Q u v := by
      simp only [G, Q, boxGenerator, finiteBoxGenerator, boxSite_bottomBoxIndex]
      exact (clockGenerator_bottom R u.val v.val).symm
    simp only [p, q, Matrix.add_apply, Matrix.one_apply, hm, (bottomBoxIndex_injective B).eq_iff]
  · intro u k hk
    have hbad : ¬ InLattice R.rates.lattice (boxSite B k) := boxSite_outside_bottomBoxIndex B hk
    have hne : bottomBoxIndex B u ≠ k := fun h => hk ⟨u,h⟩
    simp only [p, G, Matrix.add_apply, Matrix.one_apply, boxGenerator, hne, ite_false, add_zero]
    simp [KM.generator, hbad]

/-- At every spatial cutoff, the one-row killed mass equals the source
one-particle killed transition. Inactive negative labels in the signed
half-line box have no effect on the exponential. -/
theorem finiteKilledMass_bottom (R : BaseRates L) (B : ℕ) (t : ℝ)
    (a b : LegalState L A 1) :
    finiteKilledMass (fun _ => R.rates) B t a b =
      ENNReal.ofReal (finiteTransition R.rates false B t (bottomSite a).val (bottomSite b).val) := by
  classical
  by_cases ha : boxSafe B a
  · by_cases hb : boxSafe B b
    · let a' : BoxState L A 1 B := ⟨a,ha⟩
      let b' : BoxState L A 1 B := ⟨b,hb⟩
      have hsa (i : Fin (2*B+1)) : boxSite B i = (bottomSite a).val ↔ i = bottomBoxIndex B a' := by
        rw [← show boxSite B (bottomBoxIndex B a') = (bottomSite a).val from boxSite_bottomBoxIndex B a']
        exact (Graphical.FiniteGraphicalLaw.boxSite_injective B).eq_iff
      have hsb (i : Fin (2*B+1)) : boxSite B i = (bottomSite b).val ↔ i = bottomBoxIndex B b' := by
        rw [← show boxSite B (bottomBoxIndex B b') = (bottomSite b).val from boxSite_bottomBoxIndex B b']
        exact (Graphical.FiniteGraphicalLaw.boxSite_injective B).eq_iff
      rw [finiteKilledMass, dite_eq_left ha, dite_eq_left hb, finiteTransition]
      simp only [hsa, hsb, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact congrArg ENNReal.ofReal (bottomBoxExp_eq R B t a' b').symm
    · rw [finiteKilledMass, dite_eq_left ha, dite_eq_right hb]
      have hz : finiteTransition R.rates false B t (bottomSite a).val (bottomSite b).val = 0 := by
        unfold finiteTransition
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        apply ite_eq_right
        rintro ⟨_,hj⟩
        apply hb
        exact (boxSafe_bottom_iff B b).2 (hj ▸ Finset.mem_Icc.mp
          (Graphical.FiniteGraphicalLaw.boxSite_mem B j))
      rw [hz, ENNReal.ofReal_zero]
  · rw [finiteKilledMass, dite_eq_right ha]
    have hz : finiteTransition R.rates false B t (bottomSite a).val (bottomSite b).val = 0 := by
      unfold finiteTransition
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      apply ite_eq_right
      rintro ⟨hi,_⟩
      apply ha
      exact (boxSafe_bottom_iff B a).2 (hi ▸ Finset.mem_Icc.mp
        (Graphical.FiniteGraphicalLaw.boxSite_mem B i))
    rw [hz, ENNReal.ofReal_zero]

theorem minimalMass_bottom (R : BaseRates L) (t : ℝ) (a b : LegalState L A 1) :
    minimalMass (fun _ => R.rates) t a b = transitionMass R.rates false t (bottomSite a) (bottomSite b) := by
  simp only [minimalMass, transitionMass, finiteKilledMass_bottom]

theorem minimalKernel_bottom (R : BaseRates L) (t : ℝ) (a b : LegalState L A 1) :
    minimalKernel (fun _ => R.rates) t a b =
      bottomKernel R t (LinkIntertwining.oneChamber (bottomSite a))
        (LinkIntertwining.oneChamber (bottomSite b)) := by
  rw [minimalKernel, minimalMass_bottom]
  exact (LinkIntertwining.kmDet_one R.rates false t
    (LinkIntertwining.oneChamber (bottomSite (L := L) a))
    (LinkIntertwining.oneChamber (bottomSite (L := L) b))).symm

end KM.GeneralGibbs
