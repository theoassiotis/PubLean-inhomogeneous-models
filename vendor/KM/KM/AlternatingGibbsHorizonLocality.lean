module

public import KM.AlternatingGibbsHorizonPrefix

/-! The canonical normalizations and fixed-top Gibbs atom weights are local
in the largest live site. These identities concern the actual recursive
finite interlacing sums and literal products of normalized link masses. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal

namespace KM.AlternatingGibbsHorizonLocality
open RecursiveHarmonic

theorem weights_eq_local (R S : Rates) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → R.birth j = S.birth j)
    (hd : ∀ j : ℕ, j ≤ B → R.death j = S.death j)
    (z : ℤ) (hz₀ : 0 ≤ z) (hzB : z ≤ B) :
    weight R z = weight S z ∧ dualWeight R z = dualWeight S z := by
  have hnat : ∀ k : ℕ, k ≤ B →
      weight R k = weight S k ∧ dualWeight R k = dualWeight S k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hkB
      obtain ⟨ho,hu⟩ := ih (Nat.le_of_succ_le hkB)
      simp only [Nat.cast_succ, weight_nat_succ, dualWeight_nat_succ, ho, hu,
        hb k (Nat.le_of_succ_le hkB)]
      have hdk : R.death ((k : ℤ)+1) = S.death ((k : ℤ)+1) := by
        simpa only [Nat.cast_succ] using hd (k+1) hkB
      have hbk : R.birth ((k : ℤ)+1) = S.birth ((k : ℤ)+1) := by
        simpa only [Nat.cast_succ] using hb (k+1) hkB
      rw [hdk, hbk]
      exact ⟨rfl,rfl⟩
  have hz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz₀
  have hk : z.toNat ≤ B := by exact_mod_cast hz ▸ hzB
  simpa only [hz] using hnat z.toNat hk

private theorem linkSame_eq_local {L : Lattice} (hL : L = .halfLine)
    (b d b' d' : ℤ → ℝ) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → b j = b' j) (hd : ∀ j : ℕ, j ≤ B → d j = d' j)
    {n : ℕ} (x y : Chamber L n)
    (hy : ∀ i, (y.val i).val ≤ (B : ℤ)) :
    linkSame ⟨L,b,d⟩ x y = linkSame ⟨L,b',d'⟩ x y := by
  classical
  unfold linkSame
  split_ifs with h
  · apply Finset.prod_congr rfl
    intro i _
    exact (weights_eq_local _ _ B hb hd (y.val i).val (HalfLineChambers.site_nonneg ⟨L,b,d⟩ hL (y.val i)) (hy i)).1
  · rfl

private theorem linkUp_eq_local {L : Lattice} (hL : L = .halfLine)
    (b d b' d' : ℤ → ℝ) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → b j = b' j) (hd : ∀ j : ℕ, j ≤ B → d j = d' j)
    {n : ℕ} (x : Chamber L (n+1)) (y : Chamber L n)
    (hy : ∀ i, (y.val i).val ≤ (B : ℤ)) :
    linkUp ⟨L,b,d⟩ x y = linkUp ⟨L,b',d'⟩ x y := by
  classical
  unfold linkUp
  split_ifs with h
  · apply Finset.prod_congr rfl
    intro i _
    exact (weights_eq_local _ _ B hb hd (y.val i).val (HalfLineChambers.site_nonneg ⟨L,b,d⟩ hL (y.val i)) (hy i)).2
  · rfl

private theorem same_lower_bound {L : Lattice} {n B : ℕ} {x y : Chamber L n}
    (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) (h : InterlacesSame y x) :
    ∀ i, (y.val i).val ≤ (B : ℤ) :=
  fun i => (show (y.val i).val ≤ (x.val i).val from h.1 i).trans (hx i)

private theorem up_lower_bound {L : Lattice} {n B : ℕ}
    {x : Chamber L (n+1)} {y : Chamber L n}
    (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) (h : InterlacesUp y x) :
    ∀ i, (y.val i).val ≤ (B : ℤ) :=
  fun i => (show (y.val i).val < (x.val i.succ).val from (h i).2).le.trans (hx i.succ)

private theorem normalizations_same_carrier {L : Lattice} (hL : L = .halfLine)
    (b d b' d' : ℤ → ℝ) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → b j = b' j) (hd : ∀ j : ℕ, j ≤ B → d j = d' j)
    (n : ℕ) :
    (∀ x : Chamber L (n+1), (∀ i, (x.val i).val ≤ (B : ℤ)) →
      original ⟨L,b,d⟩ hL n x = original ⟨L,b',d'⟩ hL n x) ∧
    (∀ x : Chamber L (n+1), (∀ i, (x.val i).val ≤ (B : ℤ)) →
      dual ⟨L,b,d⟩ hL n x = dual ⟨L,b',d'⟩ hL n x) := by
  have hd_iff (n : ℕ)
      (ho : ∀ x : Chamber L (n+1), (∀ i, (x.val i).val ≤ (B : ℤ)) →
        original ⟨L,b,d⟩ hL n x = original ⟨L,b',d'⟩ hL n x)
      (x : Chamber L (n+1)) (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) :
      dual ⟨L,b,d⟩ hL n x = dual ⟨L,b',d'⟩ hL n x := by
    rw [dual_eq, dual_eq]
    apply tsum_congr
    intro y
    by_cases h : InterlacesSame y x
    · have hy := same_lower_bound hx h
      rw [linkSame_eq_local hL b d b' d' B hb hd x y hy, ho y hy]
    · simp [linkSame, h]
  induction n with
  | zero =>
    have ho (x : Chamber L 1) (_ : ∀ i, (x.val i).val ≤ (B : ℤ)) :
        original ⟨L,b,d⟩ hL 0 x = original ⟨L,b',d'⟩ hL 0 x := rfl
    exact ⟨ho, hd_iff 0 ho⟩
  | succ n ih =>
    have ho (x : Chamber L (n+2)) (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) :
        original ⟨L,b,d⟩ hL (n+1) x = original ⟨L,b',d'⟩ hL (n+1) x := by
      rw [original_succ, original_succ]
      apply tsum_congr
      intro y
      by_cases h : InterlacesUp y x
      · have hy := up_lower_bound hx h
        rw [linkUp_eq_local hL b d b' d' B hb hd x y hy, ih.2 y hy]
      · simp [linkUp, h]
    exact ⟨ho, hd_iff (n+1) ho⟩

/-- Equality of the original canonical harmonic on bounded live rows,
transporting only the common half-line lattice. -/
theorem original_eq_local (R S : Rates) (hR : R.lattice = .halfLine)
    (hS : S.lattice = .halfLine) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → R.birth j = S.birth j)
    (hd : ∀ j : ℕ, j ≤ B → R.death j = S.death j)
    (n : ℕ) (x : Chamber R.lattice (n+1)) (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) :
    original R hR n x =
      original S hS n (cast (congrArg (fun L => Chamber L (n+1)) (hR.trans hS.symm)) x) := by
  cases R with
  | mk L b d =>
    cases S with
    | mk L' b' d' =>
      cases hR
      cases hS
      exact (normalizations_same_carrier rfl b d b' d' B hb hd n).1 x hx

/-- Equality of the dual canonical harmonic on bounded live rows. -/
theorem dual_eq_local (R S : Rates) (hR : R.lattice = .halfLine)
    (hS : S.lattice = .halfLine) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → R.birth j = S.birth j)
    (hd : ∀ j : ℕ, j ≤ B → R.death j = S.death j)
    (n : ℕ) (x : Chamber R.lattice (n+1)) (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) :
    dual R hR n x =
      dual S hS n (cast (congrArg (fun L => Chamber L (n+1)) (hR.trans hS.symm)) x) := by
  cases R with
  | mk L b d =>
    cases S with
    | mk L' b' d' =>
      cases hR
      cases hS
      exact (normalizations_same_carrier rfl b d b' d' B hb hd n).2 x hx

open GibbsTower (OriginalTower OriginalAdmissible originalTop originalWeight)
open GibbsState

private theorem same_eq_local {L : Lattice} (hL : L = .halfLine)
    (b d b' d' : ℤ → ℝ) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → b j = b' j) (hd : ∀ j : ℕ, j ≤ B → d j = d' j)
    {n : ℕ} (x y : Chamber L (n+1))
    (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) (hxy : InterlacesSame y x) :
    NormalizedLinks.same ⟨L,b,d⟩ hL x y = NormalizedLinks.same ⟨L,b',d'⟩ hL x y := by
  have hy := same_lower_bound hx hxy
  have h := normalizations_same_carrier hL b d b' d' B hb hd n
  simp only [NormalizedLinks.same, linkSame_eq_local hL b d b' d' B hb hd x y hy,
    h.1 y hy,h.2 x hx]

private theorem up_eq_local {L : Lattice} (hL : L = .halfLine)
    (b d b' d' : ℤ → ℝ) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → b j = b' j) (hd : ∀ j : ℕ, j ≤ B → d j = d' j)
    {n : ℕ} (x : Chamber L (n+2)) (y : Chamber L (n+1))
    (hx : ∀ i, (x.val i).val ≤ (B : ℤ)) (hxy : InterlacesUp y x) :
    NormalizedLinks.up ⟨L,b,d⟩ hL x y = NormalizedLinks.up ⟨L,b',d'⟩ hL x y := by
  have hy := up_lower_bound hx hxy
  simp only [NormalizedLinks.up, NormalizedLinks.lower,
    linkUp_eq_local hL b d b' d' B hb hd x y hy,
    (normalizations_same_carrier hL b d b' d' B hb hd n).2 y hy,
    (normalizations_same_carrier hL b d b' d' B hb hd (n+1)).1 x hx]

private def rebaseOriginal {L : Lattice} (b d b' d' : ℤ → ℝ) :
    (n : ℕ) → OriginalTower ⟨L,b,d⟩ n → OriginalTower ⟨L,b',d'⟩ n
  | 0, p => p
  | n+1, ((p,y),x) => ((rebaseOriginal b d b' d' n p,y),x)

private theorem originalTop_rebase {L : Lattice} (b d b' d' : ℤ → ℝ)
    (n : ℕ) (p : OriginalTower ⟨L,b,d⟩ n) :
    originalTop ⟨L,b',d'⟩ n (rebaseOriginal b d b' d' n p) = originalTop ⟨L,b,d⟩ n p := by
  cases n <;> rfl

private theorem originalWeight_eq_local {L : Lattice} (hL : L = .halfLine)
    (b d b' d' : ℤ → ℝ) (B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → b j = b' j) (hd : ∀ j : ℕ, j ≤ B → d j = d' j)
    (n : ℕ) (p : OriginalTower ⟨L,b,d⟩ n) (hp : OriginalAdmissible ⟨L,b,d⟩ n p)
    (hB : ∀ i, ((originalTop ⟨L,b,d⟩ n p).val i).val ≤ (B : ℤ)) :
    originalWeight ⟨L,b,d⟩ hL n p = originalWeight ⟨L,b',d'⟩ hL n (rebaseOriginal b d b' d' n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨q,y⟩,x⟩ := p
    obtain ⟨hq, hsame, hup⟩ := hp
    change ∀ i, (x.val i).val ≤ (B : ℤ) at hB
    have hy := up_lower_bound hB hup
    have hqB := same_lower_bound hy hsame
    simp only [originalWeight, rebaseOriginal, originalTop_rebase, up_eq_local hL b d b' d' B hb hd x y hB hup,
      same_eq_local hL b d b' d' B hb hd y _ hy hsame, ih q hq hqB]

private theorem originalState_eq_same_carrier {L : Lattice} (hL : L = .halfLine)
    (b d b' d' : ℤ → ℝ) (n : ℕ) (p : OriginalTower ⟨L,b,d⟩ n) :
    originalState ⟨L,b,d⟩ hL n p = originalState ⟨L,b',d'⟩ hL n (rebaseOriginal b d b' d' n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨q,y⟩,x⟩ := p
    simp only [originalState, rebaseOriginal, ih q]
    rfl

open GibbsMarkovProjection

/-- The exact positive Gibbs atom at the same deterministic square array
is common to any two bounded environments whose rates agree through its
box bound. The selected top row is the actual top of that array. -/
theorem original_fixedTop_atom_eq_local (E F : BoundedPaths.Environment) (n B : ℕ)
    (hb : ∀ j : ℕ, j ≤ B → E.rates.birth j = F.rates.birth j)
    (hd : ∀ j : ℕ, j ≤ B → E.rates.death j = F.rates.death j)
    (a : State (2*n+1)) (ha : Admissible a) (hB : AlternatingBoxComparison.boxSafe B a) :
    originalStateLaw E.positive E.halfLine n (PMF.pure (originalProjection E n a)) a =
      originalStateLaw F.positive F.halfLine n (PMF.pure (originalProjection F n a)) a := by
  cases E with
  | mk R hR hr c hc hbR hdR =>
    cases F with
    | mk S hS hs c' hc' hbS hdS =>
      cases R with
      | mk L b d =>
        cases S with
        | mk L' b' d' =>
          cases hR
          cases hS
          let R : Rates := ⟨.halfLine,b,d⟩
          let S : Rates := ⟨.halfLine,b',d'⟩
          let E : BoundedPaths.Environment := ⟨R,rfl,hr,c,hc,hbR,hdR⟩
          let F : BoundedPaths.Environment := ⟨S,rfl,hs,c',hc',hbS,hdS⟩
          let p := originalOfAdmissible R rfl n a ha
          let p' : OriginalTower S n := rebaseOriginal b d b' d' n p
          have haR : originalState R rfl n p = a := originalState_originalOfAdmissible R rfl n a ha
          have haS : originalState S rfl n p' = a :=
            (originalState_eq_same_carrier rfl b d b' d' n p).symm.trans haR
          have htR : originalProjection E n (originalState R rfl n p) = originalTop R n p :=
            originalProjection_encoded E n p (haR ▸ ha)
          have htS : originalProjection F n (originalState S rfl n p') = originalTop S n p' :=
            originalProjection_encoded F n p' (haS ▸ ha)
          have hp : OriginalAdmissible R n p := originalOfAdmissible_admissible R rfl n a ha
          have hpB (i : Fin (n+1)) : ((originalTop R n p).val i).val ≤ (B : ℤ) := by
            have hcoord := congrFun (originalState_top R rfl n p) i.val
            rw [haR, chamberEntry_apply] at hcoord
            have hi : i.val < 2*n+1 := by have := i.isLt; omega
            have he : entry a (2*n) i.val = a ⟨2*n, by omega⟩ ⟨i.val,hi⟩ := by
              simp [entry, show 2*n < 2*n+1 by omega, hi]
            have hn := HalfLineChambers.site_nonneg R rfl ((originalTop R n p).val i)
            have hv := hB ⟨2*n, by omega⟩ ⟨i.val,hi⟩
            omega
          change originalStateLaw hr rfl n (PMF.pure (originalProjection E n a)) a =
            originalStateLaw hs rfl n (PMF.pure (originalProjection F n a)) a
          calc
            _ = originalWeight R rfl n p := by
              rw [← haR, htR, originalStateLaw_apply, PMF.pure_apply_self, one_mul]
            _ = originalWeight S rfl n p' := originalWeight_eq_local rfl b d b' d' B hb hd n p hp hpB
            _ = _ := by
              rw [← haS, htS, originalStateLaw_apply, PMF.pure_apply_self, one_mul]

end KM.AlternatingGibbsHorizonLocality
