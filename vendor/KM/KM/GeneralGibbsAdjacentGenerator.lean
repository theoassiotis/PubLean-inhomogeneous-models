module

public import KM.GeneralGibbsAdjacentGeometry
public import KM.GeneralGibbsAdjacentRates
public import KM.Graphical.ChamberFirstJump

/-! Local generator identities at an adjacent interface of the general array. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace KM.GeneralGibbs.AdjacentGenerator

open Graphical Graphical.FiniteArrows Graphical.FiniteGraphicalExpansion
  Graphical.InfiniteFlow Graphical.LocalJumpLaw Graphical.BlockFirstJump
  Graphical.BlockFlowProbability Graphical.ChamberFirstJump
open BlockKernels AdjacentGeometry AdjacentRates AppendCarrier AppendLift

variable {A : Layout} {d : ℕ}

theorem upRawGenerator_eq_arrow_sum (R : Rates) {n : ℕ} (a b : UpState R n) :
    upRawGenerator R a b = (upWeight R b / upWeight R a) *
      ∑ c ∈ channels (box (profileBox (upProfileStarts a))),
        channelRate R c.1 c.2 * ((if upArrowTest a b ⟨c.1,c.2⟩ then 1 else 0) -
          DetStructures.delta a b) := by
  rw [upRawGenerator, profileGenerator_eq_channel_sum]
  congr 1
  have hzero : upProfileTest b (upProfileStarts a) ↔ a = b := by
    constructor
    · intro h
      apply upState_ext_int h.1
      intro j
      have hj := h.2 j
      change rowInt a.y j ≤ rowInt b.y j ∧ rowInt b.y j < rowInt a.y j+1 at hj
      omega
    · rintro rfl
      refine ⟨fun _ => rfl, fun j => ⟨le_rfl, ?_⟩⟩
      change rowInt a.y j < rowInt a.y j + 1
      omega
  rw [← Finset.sum_coe_sort _ (fun c : Channel =>
    channelRate R c.1 c.2 * ((if upArrowTest a b ⟨c.1,c.2⟩ then 1 else 0) -
      DetStructures.delta a b))]
  apply Finset.sum_congr rfl
  intro c _
  have hstep : upProfileTest b (fun j => update ⟨c.val.1,c.val.2⟩ (upProfileStarts a j)) ↔
      upArrowTest a b ⟨c.val.1,c.val.2⟩ := Iff.rfl
  simp only [hzero, hstep, DetStructures.delta]

theorem sameRawGenerator_eq_arrow_sum (R : Rates) {n : ℕ} (a b : SameState R n) :
    sameRawGenerator R a b = (sameWeight R b / sameWeight R a) *
      ∑ c ∈ channels (box (profileBox (sameProfileStarts a))),
        channelRate (dualRates R) c.1 c.2 * ((if sameArrowTest a b ⟨c.1,c.2⟩ then 1 else 0) -
          DetStructures.delta a b) := by
  rw [sameRawGenerator, profileGenerator_eq_channel_sum]
  congr 1
  have hzero : sameProfileTest b (sameProfileStarts a) ↔ a = b := by
    constructor
    · intro h
      apply sameState_ext_int h.1
      intro j
      have hj := h.2 j
      change rowInt b.y j ≤ rowInt a.y j ∧ rowInt a.y j-1 < rowInt b.y j at hj
      omega
    · rintro rfl
      refine ⟨fun _ => rfl, fun j => ⟨le_rfl, ?_⟩⟩
      change rowInt a.y j - 1 < rowInt a.y j
      omega
  rw [← Finset.sum_coe_sort _ (fun c : Channel =>
    channelRate (dualRates R) c.1 c.2 * ((if sameArrowTest a b ⟨c.1,c.2⟩ then 1 else 0) -
      DetStructures.delta a b))]
  apply Finset.sum_congr rfl
  intro c _
  have hstep : sameProfileTest b (fun j => update ⟨c.val.1,c.val.2⟩ (sameProfileStarts a j)) ↔
      sameArrowTest a b ⟨c.val.1,c.val.2⟩ := Iff.rfl
  simp only [hzero, hstep, DetStructures.delta]

private theorem sum_row_support {n : ℕ} (s : Finset ℤ) (x : Fin n → ℤ)
    (hx : Function.Injective x) (hm : ∀ i, x i ∈ s) (g : ℤ → ℝ) :
    ∑ z ∈ s, (if z ∈ Set.range x then g z else 0) = ∑ i, g (x i) := by
  classical
  have hi : Finset.univ.image x ⊆ s := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hm i
  rw [← Finset.sum_image (f := fun z => g z) (fun _ _ _ _ h => hx h)]
  rw [← Finset.sum_filter]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hz).2
    simp
  · intro hz
    refine Finset.mem_filter.mpr ⟨hi hz, ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i, rfl⟩

/-- Reindex a nonnegative one-arrow contribution by the unique active row
coordinate at its triggering site. The target test can still be false there. -/
private theorem channel_sum_of_sites {n : ℕ} (R : Rates) (s : Finset ℤ)
    (x : Direction → Fin n → ℤ) (hx : ∀ dir, Function.Injective (x dir))
    (hm : ∀ dir i, x dir i ∈ s) (P : Direction → Fin n → Prop) (T : Arrow → Prop)
    (ht : ∀ z dir, T ⟨z,dir⟩ ↔ ∃ i, z = x dir i ∧ P dir i) :
    (∑ c ∈ channels s, if T ⟨c.1,c.2⟩ then channelRate R c.1 c.2 else 0) =
      ∑ dir : Direction, ∑ i, if P dir i then channelRate R (x dir i) dir else 0 := by
  classical
  rw [channels, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro dir _
  have hsub : Finset.univ.image (x dir) ⊆ s := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hm dir i
  calc
    _ = ∑ z ∈ Finset.univ.image (x dir), if T ⟨z,dir⟩ then channelRate R z dir else 0 := by
      symm
      apply Finset.sum_subset hsub
      intro z _ hz
      refine ite_eq_right ?_
      intro htrue
      obtain ⟨i, he, _⟩ := (ht z dir).mp htrue
      exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he.symm⟩)
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => hx dir h)]
      apply Finset.sum_congr rfl
      intro i _
      have he : T ⟨x dir i,dir⟩ ↔ P dir i := by
        rw [ht]
        exact ⟨fun ⟨j, hij, hp⟩ => hx dir hij ▸ hp, fun hp => ⟨i,rfl,hp⟩⟩
      rw [he]

private theorem rowEquiv_shift_iff {L : Lattice} {k n : ℕ} (hk : k = n)
    (a b : CanonicalRow L k) (i : Fin n) (dir : Direction) :
    shiftRow (rowInt (rowEquiv hk a)) i dir = rowInt (rowEquiv hk b) ↔
      b.val = Function.update a.val i.val (a.val i.val + arrowStep dir) := by
  subst n
  have ht (j : Fin k) :
      shiftRow (rowInt (rowEquiv rfl a)) i dir j =
        Function.update a.val i.val (a.val i.val + arrowStep dir) j.val := by
    by_cases hji : j = i
    · subst j
      rw [shiftRow.eq_def, Function.update_self, Function.update_self]
      cases dir <;> simp [rowEquiv_apply_int, arrowStep, sub_eq_add_neg]
    · have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rw [shiftRow.eq_def, Function.update_of_ne hji, Function.update_of_ne hval, rowEquiv_apply_int]
  constructor
  · intro h
    funext j
    by_cases hj : j < k
    · have he := congrFun h (⟨j,hj⟩ : Fin k)
      rw [ht, rowEquiv_apply_int] at he
      exact he.symm
    · have hj' : j ≠ i.val := fun he => hj (he ▸ i.isLt)
      rw [Function.update_of_ne hj', a.prop.2 j (Nat.le_of_not_lt hj),
        b.prop.2 j (Nat.le_of_not_lt hj)]
  · intro h
    funext j
    rw [ht, rowEquiv_apply_int]
    exact (congrFun h j.val).symm

/-- When a lower inverse interval contracts the diagonal loses the channel
once. An upper clock contributes an additional loss when its lower interval
does not contract. -/
private theorem diagonal_channel_sum {m n : ℕ} (R : Rates) (s : Finset ℤ)
    (x : Fin m → ℤ) (C : Direction → Fin n → ℤ) (T : Arrow → Prop)
    (hx : Function.Injective x) (hC : ∀ dir, Function.Injective (C dir))
    (mx : ∀ i, x i ∈ s) (mC : ∀ dir j, C dir j ∈ s)
    (ht : ∀ z dir, T ⟨z,dir⟩ ↔ z ∉ Set.range x ∧ z ∉ Set.range (C dir)) :
    (∑ c ∈ channels s, channelRate R c.1 c.2 * ((if T ⟨c.1,c.2⟩ then 1 else 0) - 1)) =
      -(∑ dir : Direction, ∑ j, channelRate R (C dir j) dir) -
        ∑ dir : Direction, ∑ i,
          if x i ∈ Set.range (C dir) then 0 else channelRate R (x i) dir := by
  rw [channels, Finset.sum_product_right]
  have hdir (dir : Direction) :
      (∑ z ∈ s, channelRate R z dir * ((if T ⟨z,dir⟩ then 1 else 0) - 1)) =
        -(∑ j, channelRate R (C dir j) dir) -
          ∑ i, if x i ∈ Set.range (C dir) then 0 else channelRate R (x i) dir := by
    rw [← sum_row_support s (C dir) (hC dir) (mC dir) (fun z => channelRate R z dir),
      ← sum_row_support s x hx mx (fun z =>
        if z ∈ Set.range (C dir) then 0 else channelRate R z dir),
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [ht]
    by_cases hy : z ∈ Set.range (C dir) <;> by_cases hxz : z ∈ Set.range x <;>
      simp [hy, hxz]
  simp_rw [hdir]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

private theorem profile_mem_box {I : Type*} [Fintype I] (f : I → ℤ) (i : I) :
    f i ∈ box (profileBox f) :=
  Finset.mem_Icc.mpr ⟨(mem_profileBox f i).1.le, (mem_profileBox f i).2.le⟩

/-- The lower contraction sites for the upward and equal-size inverse cuts. -/
def upContraction {R : Rates} {n : ℕ} (a : UpState R n) (dir : Direction) (j : Fin n) : ℤ :=
  match dir with
  | .right => rowInt a.y j
  | .left => rowInt a.y j+1

def sameContraction {R : Rates} {n : ℕ} (a : SameState R n) (dir : Direction) (j : Fin n) : ℤ :=
  match dir with
  | .right => rowInt a.y j-1
  | .left => rowInt a.y j

theorem upRawGenerator_diagonal (R : Rates) (hR : PositiveRates R) {n : ℕ} (a : UpState R n) :
    upRawGenerator R a a =
      -(∑ dir : Direction, ∑ j, channelRate R (upContraction a dir j) dir) -
        ∑ dir : Direction, ∑ i, if rowInt a.x i ∈ Set.range (upContraction a dir)
          then 0 else channelRate R (rowInt a.x i) dir := by
  rw [upRawGenerator_eq_arrow_sum, div_self (upWeight_pos R hR a).ne', one_mul]
  simp only [DetStructures.delta, ite_true]
  apply diagonal_channel_sum R _ (rowInt a.x) (upContraction a) _
    (fun _ _ h => a.x.prop.injective (Subtype.ext h))
  · intro dir i j he
    apply a.y.prop.injective
    apply Subtype.ext
    cases dir
    · exact he
    · change rowInt a.y i + 1 = rowInt a.y j + 1 at he
      change rowInt a.y i = rowInt a.y j
      omega
  · intro i
    exact profile_mem_box (upProfileStarts a) (.inl i)
  · intro dir j
    cases dir
    · exact profile_mem_box (upProfileStarts a) (.inr (j, false))
    · exact profile_mem_box (upProfileStarts a) (.inr (j, true))
  · intro z dir
    cases dir
    · rw [upArrowTest_diag_right]
      simp [upContraction, Set.mem_range, eq_comm]
    · rw [upArrowTest_diag_left]
      simp [upContraction, Set.mem_range, eq_comm]

theorem sameRawGenerator_diagonal (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (a : SameState R n) :
    sameRawGenerator R a a =
      -(∑ dir : Direction, ∑ j, channelRate (dualRates R) (sameContraction a dir j) dir) -
        ∑ dir : Direction, ∑ i, if rowInt a.x i ∈ Set.range (sameContraction a dir)
          then 0 else channelRate (dualRates R) (rowInt a.x i) dir := by
  rw [sameRawGenerator_eq_arrow_sum, div_self (sameWeight_pos R hR a).ne', one_mul]
  simp only [DetStructures.delta, ite_true]
  apply diagonal_channel_sum (dualRates R) _ (rowInt a.x) (sameContraction a) _
    (fun _ _ h => a.x.prop.injective (Subtype.ext h))
  · intro dir i j he
    apply a.y.prop.injective
    apply Subtype.ext
    cases dir
    · change rowInt a.y i - 1 = rowInt a.y j - 1 at he
      change rowInt a.y i = rowInt a.y j
      omega
    · exact he
  · intro i
    exact profile_mem_box (sameProfileStarts a) (.inl i)
  · intro dir j
    cases dir
    · exact profile_mem_box (sameProfileStarts a) (.inr (j, true))
    · exact profile_mem_box (sameProfileStarts a) (.inr (j, false))
  · intro z dir
    cases dir
    · rw [sameArrowTest_diag_right]
      simp [sameContraction, Set.mem_range, eq_comm]
    · rw [sameArrowTest_diag_left]
      simp [sameContraction, Set.mem_range, eq_comm]

private theorem lower_move_sum (R D : Rates) (dual : Bool) {k n : ℕ} (hk : k = n)
    (y y' : CanonicalRow R.lattice k) (hne : y' ≠ y)
    (s : Finset ℤ) (offset : Direction → ℤ) (ratio : ℝ) (T : Arrow → Prop)
    (transport : Prop)
    (hm : ∀ dir (i : Fin n),
      rowInt (rowEquiv hk y) i + offset dir + arrowStep dir ∈ s)
    (ht : ∀ z dir, T ⟨z,dir⟩ ↔ transport ∧ ∃ j < k,
      z = y.val j + offset dir + arrowStep dir ∧ y'.val =
        Function.update y.val j (y.val j + arrowStep dir))
    (hr : ∀ dir (i : Fin n), shiftRow (rowInt (rowEquiv hk y)) i dir =
        rowInt (rowEquiv hk y') →
      ratio * channelRate D (rowInt (rowEquiv hk y) i + offset dir + arrowStep dir) dir =
        channelRate (activeRates R dual) (rowInt (rowEquiv hk y) i) dir) :
    ratio * (∑ c ∈ channels s, if T ⟨c.1,c.2⟩ then channelRate D c.1 c.2 else 0) =
      chamberRawGenerator R dual (rowEquiv hk y) (rowEquiv hk y') *
        (if transport then 1 else 0) := by
  let site (dir : Direction) (i : Fin n) := rowInt (rowEquiv hk y) i + offset dir + arrowStep dir
  let step (dir : Direction) (i : Fin n) :=
    shiftRow (rowInt (rowEquiv hk y)) i dir = rowInt (rowEquiv hk y')
  by_cases H : transport
  · rw [ite_eq_left H, mul_one, chamberRawGenerator_offdiag _ _ _ _
      (fun h => hne ((rowEquiv hk).injective h.symm))]
    have hi (dir : Direction) : Function.Injective (site dir) := by
      intro i j he
      apply (rowEquiv hk y).prop.injective
      apply Subtype.ext
      change rowInt (rowEquiv hk y) i = rowInt (rowEquiv hk y) j
      dsimp only [site] at he
      omega
    have htest (z : ℤ) (dir : Direction) :
        T ⟨z,dir⟩ ↔ ∃ i : Fin n, z = site dir i ∧ step dir i := by
      rw [ht, and_iff_right H]
      constructor
      · rintro ⟨j, hj, hz, hrow⟩
        let i : Fin n := ⟨j,hk ▸ hj⟩
        exact ⟨i, by simpa [site, i, rowEquiv_apply_int] using hz,
          (rowEquiv_shift_iff hk y y' i dir).2 hrow⟩
      · rintro ⟨i, hz, hrow⟩
        exact ⟨i.val, hk.symm ▸ i.isLt, by simpa [site, rowEquiv_apply_int] using hz,
          (rowEquiv_shift_iff hk y y' i dir).1 hrow⟩
    rw [channel_sum_of_sites D s site hi hm step T htest, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro dir _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases Hs : step dir i
    · rw [ite_eq_left Hs, ite_eq_left (show shiftRow (rowInt (rowEquiv hk y)) i dir =
          rowInt (rowEquiv hk y') from Hs)]
      exact hr dir i Hs
    · rw [ite_eq_right Hs, ite_eq_right (show shiftRow (rowInt (rowEquiv hk y)) i dir ≠
          rowInt (rowEquiv hk y') from Hs), mul_zero]
  · rw [ite_eq_right H, mul_zero]
    have hfalse (c : Channel) : ¬ T ⟨c.1,c.2⟩ := fun hc => H ((ht c.1 c.2).1 hc).1
    simp [hfalse]

theorem upRawGenerator_projected_lower (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (hne : b.val.1 ≠ a.val.1) :
    upRawGenerator R (upEquiv R hup hy hx a) (upEquiv R hup hy hx b) =
      chamberRawGenerator R true (rowEquiv hy a.val.1) (rowEquiv hy b.val.1) *
        appendTransport A (d+1) b.val.1.val a.val.2.val b.val.2.val := by
  let ea := upEquiv R hup hy hx a
  let eb := upEquiv R hup hy hx b
  have hab : ea ≠ eb := fun h => hne (congrArg (fun p => p.val.1)
    ((upEquiv R hup hy hx).injective h)).symm
  have hs (c : Channel) :
      channelRate R c.1 c.2 * ((if upArrowTest ea eb ⟨c.1,c.2⟩ then 1 else 0) -
        DetStructures.delta ea eb) =
        if upArrowTest ea eb ⟨c.1,c.2⟩ then channelRate R c.1 c.2 else 0 := by
    simp only [DetStructures.delta, hab, ite_false, sub_zero]
    split_ifs <;> simp
  change upRawGenerator R ea eb = _
  rw [upRawGenerator_eq_arrow_sum]
  simp_rw [hs]
  have ht := lower_move_sum R R true hy a.val.1 b.val.1 hne
    (box (profileBox (upProfileStarts ea))) upContractionOffset (upWeight R eb / upWeight R ea)
    (upArrowTest ea eb) (b.val.2.val = repair A (d+1) b.val.1.val a.val.2.val)
  have hh := ht (by
    intro dir i
    cases dir
    · simp only [upContractionOffset, arrowStep, add_zero]
      exact profile_mem_box (upProfileStarts ea) (.inr (i, true))
    · have he : rowInt (rowEquiv hy a.val.1) i + upContractionOffset .left + arrowStep .left =
          rowInt ea.y i := by
        change _ = rowInt (rowEquiv hy a.val.1) i
        simp [upContractionOffset, arrowStep]
      rw [he]
      exact profile_mem_box (upProfileStarts ea) (.inr (i, false)))
    (fun z dir => upArrowTest_projected_lower_move R hup hy hx a b ⟨z,dir⟩ hne)
    (by
      intro dir i hi
      cases dir
      · have hi' := hi.symm
        change rowInt eb.y = Function.update (rowInt ea.y) i (rowInt ea.y i+1) at hi'
        simp only [upContractionOffset, arrowStep, add_zero]
        exact up_lower_right_rate R hR ea eb i hi'
      · have hi' := hi.symm
        change rowInt eb.y = Function.update (rowInt ea.y) i (rowInt ea.y i-1) at hi'
        have he : rowInt (rowEquiv hy a.val.1) i + upContractionOffset .left + arrowStep .left =
            rowInt ea.y i := by
          change _ = rowInt (rowEquiv hy a.val.1) i
          simp [upContractionOffset, arrowStep]
        rw [he]
        exact up_lower_left_rate R hR ea eb i hi')
  exact hh.trans (by
    unfold appendTransport DetStructures.delta
    rw [show (repair A (d+1) b.val.1.val a.val.2.val = b.val.2.val) ↔
      b.val.2.val = repair A (d+1) b.val.1.val a.val.2.val from eq_comm])

theorem sameRawGenerator_projected_lower (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) (hne : b.val.1 ≠ a.val.1) :
    sameRawGenerator R (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b) =
      chamberRawGenerator R false (rowEquiv hy a.val.1) (rowEquiv hy b.val.1) *
        appendTransport A (d+1) b.val.1.val a.val.2.val b.val.2.val := by
  let ea := sameEquiv R hsame hy hx a
  let eb := sameEquiv R hsame hy hx b
  have hab : ea ≠ eb := fun h => hne (congrArg (fun p => p.val.1)
    ((sameEquiv R hsame hy hx).injective h)).symm
  have hs (c : Channel) :
      channelRate (dualRates R) c.1 c.2 *
        ((if sameArrowTest ea eb ⟨c.1,c.2⟩ then 1 else 0) - DetStructures.delta ea eb) =
        if sameArrowTest ea eb ⟨c.1,c.2⟩ then channelRate (dualRates R) c.1 c.2 else 0 := by
    simp only [DetStructures.delta, hab, ite_false, sub_zero]
    split_ifs <;> simp
  change sameRawGenerator R ea eb = _
  rw [sameRawGenerator_eq_arrow_sum]
  simp_rw [hs]
  have ht := lower_move_sum R (dualRates R) false hy a.val.1 b.val.1 hne
    (box (profileBox (sameProfileStarts ea))) sameContractionOffset
    (sameWeight R eb / sameWeight R ea) (sameArrowTest ea eb)
    (b.val.2.val = repair A (d+1) b.val.1.val a.val.2.val)
  have hh := ht (by
    intro dir i
    cases dir
    · have he : rowInt (rowEquiv hy a.val.1) i + sameContractionOffset .right + arrowStep .right =
          rowInt ea.y i := by
        change _ = rowInt (rowEquiv hy a.val.1) i
        simp [sameContractionOffset, arrowStep]
      rw [he]
      exact profile_mem_box (sameProfileStarts ea) (.inr (i, false))
    · simp only [sameContractionOffset, arrowStep, add_zero, ← sub_eq_add_neg]
      exact profile_mem_box (sameProfileStarts ea) (.inr (i, true)))
    (fun z dir => sameArrowTest_projected_lower_move R hsame hy hx a b ⟨z,dir⟩ hne)
    (by
      intro dir i hi
      cases dir
      · have hi' := hi.symm
        change rowInt eb.y = Function.update (rowInt ea.y) i (rowInt ea.y i+1) at hi'
        have he : rowInt (rowEquiv hy a.val.1) i + sameContractionOffset .right + arrowStep .right =
            rowInt ea.y i := by
          change _ = rowInt (rowEquiv hy a.val.1) i
          simp [sameContractionOffset, arrowStep]
        rw [he]
        exact same_lower_right_rate R hR ea eb i hi'
      · have hi' := hi.symm
        change rowInt eb.y = Function.update (rowInt ea.y) i (rowInt ea.y i-1) at hi'
        simp only [sameContractionOffset, arrowStep, add_zero, ← sub_eq_add_neg]
        exact same_lower_left_rate R hR ea eb i hi')
  exact hh.trans (by
    unfold appendTransport DetStructures.delta
    rw [show (repair A (d+1) b.val.1.val a.val.2.val = b.val.2.val) ↔
      b.val.2.val = repair A (d+1) b.val.1.val a.val.2.val from eq_comm])

private theorem own_move_sum (R : Rates) (y : CanonicalRow R.lattice (A.size d))
    (x x' : CanonicalRow R.lattice (A.size (d+1))) (hne : x' ≠ x)
    (s : Finset ℤ) (hm : ∀ i : Fin (A.size (d+1)), x.val i.val ∈ s)
    (T : Arrow → Prop)
    (ht : ∀ z dir, T ⟨z,dir⟩ ↔
      ∃ i < A.size (d+1), z = x.val i ∧
        x'.val = appendOwnMove R.lattice A (d+1) y.val x.val i dir) :
    (∑ c ∈ channels s, if T ⟨c.1,c.2⟩ then channelRate R c.1 c.2 else 0) =
      appendOwnGenerator R.lattice A d R y.val x.val x'.val := by
  let site (_ : Direction) (i : Fin (A.size (d+1))) := x.val i.val
  let step (dir : Direction) (i : Fin (A.size (d+1))) :=
    x'.val = appendOwnMove R.lattice A (d+1) y.val x.val i.val dir
  have hinj (dir : Direction) : Function.Injective (site dir) := by
    have hlt : StrictMono (site dir) := fun i j hij =>
      x.prop.1.2 i.val j.val hij j.isLt
    exact hlt.injective
  have htest (z : ℤ) (dir : Direction) : T ⟨z,dir⟩ ↔ ∃ i, z = site dir i ∧ step dir i := by
    rw [ht]
    exact ⟨fun ⟨i,hi,hz,hx⟩ => ⟨⟨i,hi⟩,hz,hx⟩,
      fun ⟨i,hz,hx⟩ => ⟨i.val,i.isLt,hz,hx⟩⟩
  rw [channel_sum_of_sites R s site hinj (fun _ => hm) step T htest,
    appendOwnGenerator_offdiag_eq_active_sum R _ _ _
      (fun h => hne (Subtype.ext h.symm)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro dir _
  have hl : InLattice R.lattice (x.val i.val) := x.prop.1.1 i.val i.isLt
  unfold site step
  cases dir
  · rw [channel_right R hl]
    by_cases h : x'.val = appendOwnMove R.lattice A (d+1) y.val x.val i.val .right
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
  · rw [channel_left R hl]
    by_cases h : x'.val = appendOwnMove R.lattice A (d+1) y.val x.val i.val .left
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

theorem upRawGenerator_projected_own (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d))
    (hlo : b.val.1 = a.val.1) (hne : b.val.2 ≠ a.val.2) :
    upRawGenerator R (upEquiv R hup hy hx a) (upEquiv R hup hy hx b) =
      appendOwnGenerator R.lattice A d R a.val.1.val a.val.2.val b.val.2.val := by
  let ea := upEquiv R hup hy hx a
  let eb := upEquiv R hup hy hx b
  have hab : ea ≠ eb := fun h => hne (congrArg (fun p => p.val.2)
    ((upEquiv R hup hy hx).injective h)).symm
  have hy' : eb.y = ea.y := congrArg (rowEquiv hy) hlo
  have hw : upWeight R eb = upWeight R ea := by unfold upWeight; rw [hy']
  have hs (c : Channel) :
      channelRate R c.1 c.2 * ((if upArrowTest ea eb ⟨c.1,c.2⟩ then 1 else 0) -
        DetStructures.delta ea eb) =
        if upArrowTest ea eb ⟨c.1,c.2⟩ then channelRate R c.1 c.2 else 0 := by
    simp only [DetStructures.delta, hab, ite_false, sub_zero]
    split_ifs <;> simp
  change upRawGenerator R ea eb = _
  rw [upRawGenerator_eq_arrow_sum, hw, div_self (upWeight_pos R hR ea).ne', one_mul]
  simp_rw [hs]
  refine own_move_sum R a.val.1 a.val.2 b.val.2 hne _ ?_ (upArrowTest ea eb) ?_
  · intro i
    have hi := profile_mem_box (upProfileStarts ea) (.inl (Fin.cast hx i))
    change rowInt (rowEquiv hx a.val.2) (Fin.cast hx i) ∈ _ at hi
    simpa only [rowEquiv_apply_int, Fin.val_cast] using hi
  · intro z dir
    exact upArrowTest_projected_own_move R hup hy hx a b ⟨z,dir⟩ hlo hne

theorem sameRawGenerator_projected_own (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d))
    (hlo : b.val.1 = a.val.1) (hne : b.val.2 ≠ a.val.2) :
    sameRawGenerator R (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b) =
      appendOwnGenerator R.lattice A d (dualRates R) a.val.1.val a.val.2.val b.val.2.val := by
  let ea := sameEquiv R hsame hy hx a
  let eb := sameEquiv R hsame hy hx b
  have hab : ea ≠ eb := fun h => hne (congrArg (fun p => p.val.2)
    ((sameEquiv R hsame hy hx).injective h)).symm
  have hy' : eb.y = ea.y := congrArg (rowEquiv hy) hlo
  have hw : sameWeight R eb = sameWeight R ea := by unfold sameWeight; rw [hy']
  have hs (c : Channel) :
      channelRate (dualRates R) c.1 c.2 * ((if sameArrowTest ea eb ⟨c.1,c.2⟩ then 1 else 0) -
        DetStructures.delta ea eb) =
        if sameArrowTest ea eb ⟨c.1,c.2⟩ then channelRate (dualRates R) c.1 c.2 else 0 := by
    simp only [DetStructures.delta, hab, ite_false, sub_zero]
    split_ifs <;> simp
  change sameRawGenerator R ea eb = _
  rw [sameRawGenerator_eq_arrow_sum, hw, div_self (sameWeight_pos R hR ea).ne', one_mul]
  simp_rw [hs]
  refine own_move_sum (dualRates R) a.val.1 a.val.2 b.val.2 hne _ ?_ (sameArrowTest ea eb) ?_
  · intro i
    have hi := profile_mem_box (sameProfileStarts ea) (.inl (Fin.cast hx i))
    change rowInt (rowEquiv hx a.val.2) (Fin.cast hx i) ∈ _ at hi
    simpa only [rowEquiv_apply_int, Fin.val_cast] using hi
  · intro z dir
    exact sameArrowTest_projected_own_move R hsame hy hx a b ⟨z,dir⟩ hlo hne

private theorem sum_direction (f : Direction → ℝ) :
    (∑ dir : Direction, f dir) = f .right + f .left := by
  have h : (Finset.univ : Finset Direction) = {.right,.left} := by decide
  simp [h]

private theorem up_contraction_rate_sum (R : Rates) {n : ℕ} (a : UpState R n) :
    (∑ dir : Direction, ∑ j, channelRate R (upContraction a dir j) dir) =
      ∑ dir : Direction, ∑ j, channelRate (activeRates R true) (rowInt a.y j) dir := by
  rw [sum_direction, sum_direction]
  have hl : (∑ j, channelRate R (upContraction a .left j) .left) =
      ∑ j, channelRate (activeRates R true) (rowInt a.y j) .right := by
    apply Finset.sum_congr rfl
    intro j _
    have h : InLattice R.lattice (rowInt a.y j) := (a.y.val j).prop
    have h' : InLattice R.lattice (rowInt a.y j+1) := by
      rcases h with hb | hb
      · exact Or.inl hb
      · exact Or.inr (by omega)
    change channelRate R (rowInt a.y j+1) .left = channelRate (dualRates R) (rowInt a.y j) .right
    rw [channel_left R h', channel_right (dualRates R) h]
    rfl
  have hr : (∑ j, channelRate R (upContraction a .right j) .right) =
      ∑ j, channelRate (activeRates R true) (rowInt a.y j) .left := rfl
  rw [hl, hr, add_comm]

private theorem same_contraction_rate_sum (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (a : SameState R n) :
    (∑ dir : Direction, ∑ j, channelRate (dualRates R) (sameContraction a dir j) dir) =
      ∑ dir : Direction, ∑ j, channelRate (activeRates R false) (rowInt a.y j) dir := by
  rw [sum_direction, sum_direction]
  have hl : (∑ j, channelRate (dualRates R) (sameContraction a .left j) .left) =
      ∑ j, channelRate (activeRates R false) (rowInt a.y j) .right := rfl
  have hr : (∑ j, channelRate (dualRates R) (sameContraction a .right j) .right) =
      ∑ j, channelRate (activeRates R false) (rowInt a.y j) .left := by
    apply Finset.sum_congr rfl
    intro j _
    let z := rowInt a.y j
    have h : InLattice R.lattice z := (a.y.val j).prop
    change channelRate (dualRates R) (z-1) .right = channelRate R z .left
    by_cases hz : InLattice R.lattice (z-1)
    · rw [channel_right (dualRates R) hz, channel_left R h]
      change R.death (z - 1 + 1) = R.death z
      rw [Int.sub_add_cancel]
    · have hz' : ¬ InLattice (dualRates R).lattice (z-1) := hz
      have hzero : channelRate (dualRates R) (z-1) .right = 0 := by
        unfold channelRate
        exact ite_eq_right hz'
      rw [hzero, original_left_channel_zero_at_wall hR h hz]
  rw [hl, hr, add_comm]

private theorem upper_uncontracted_sum {L : Lattice} {k m n l : ℕ} (R : Rates)
    (hy : k = n) (hx : m = l) (y : CanonicalRow L k) (x : CanonicalRow L m)
    (offset : Direction → ℤ) :
    (∑ dir : Direction, ∑ i : Fin l,
      if rowInt (rowEquiv hx x) i ∈
        Set.range (fun j : Fin n => rowInt (rowEquiv hy y) j + offset dir)
      then 0 else channelRate R (rowInt (rowEquiv hx x) i) dir) =
      ∑ i : Fin m, ∑ dir : Direction,
        if ∀ j < k, x.val i.val ≠ y.val j + offset dir then
          channelRate R (x.val i.val) dir else 0 := by
  subst l
  subst n
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro dir _
  simp only [rowEquiv_apply_int]
  have hnot : x.val i.val ∉ Set.range (fun j : Fin k => y.val j.val + offset dir) ↔
      ∀ j < k, x.val i.val ≠ y.val j + offset dir := by
    constructor
    · intro h j hj he
      exact h ⟨⟨j,hj⟩,he.symm⟩
    · intro h he
      obtain ⟨j,hj⟩ := he
      exact h j.val j.isLt hj.symm
  by_cases H : x.val i.val ∈ Set.range (fun j : Fin k => y.val j.val + offset dir)
  · rw [ite_eq_left H, ite_eq_right (fun h => (hnot.mpr h) H)]
  · rw [ite_eq_right H, ite_eq_left (hnot.mp H)]

theorem upRawGenerator_projected_diag (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    upRawGenerator R (upEquiv R hup hy hx a) (upEquiv R hup hy hx a) =
      chamberRawGenerator R true (rowEquiv hy a.val.1) (rowEquiv hy a.val.1) +
        appendOwnGenerator R.lattice A d R a.val.1.val a.val.2.val a.val.2.val := by
  let ea := upEquiv R hup hy hx a
  change upRawGenerator R ea ea = _
  have hC (dir : Direction) : upContraction ea dir =
      fun j => rowInt (rowEquiv hy a.val.1) j + upContractionOffset dir := by
    funext j
    cases dir <;> simp [upContraction, ea, upContractionOffset]
  rw [upRawGenerator_diagonal R hR ea, up_contraction_rate_sum, chamberRawGenerator_diag,
    appendOwnGenerator_diag_up R hR hup, ← sub_eq_add_neg]
  simp_rw [hC]
  exact congrArg (fun z => _ - z) (upper_uncontracted_sum R hy hx a.val.1 a.val.2 upContractionOffset)

theorem sameRawGenerator_projected_diag (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    sameRawGenerator R (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx a) =
      chamberRawGenerator R false (rowEquiv hy a.val.1) (rowEquiv hy a.val.1) +
        appendOwnGenerator R.lattice A d (dualRates R) a.val.1.val a.val.2.val a.val.2.val := by
  let ea := sameEquiv R hsame hy hx a
  change sameRawGenerator R ea ea = _
  have hC (dir : Direction) : sameContraction ea dir =
      fun j => rowInt (rowEquiv hy a.val.1) j + sameContractionOffset dir := by
    funext j
    cases dir <;> simp [sameContraction, ea, sameContractionOffset, sub_eq_add_neg]
  rw [sameRawGenerator_diagonal R hR ea, same_contraction_rate_sum R hR, chamberRawGenerator_diag,
    appendOwnGenerator_diag_same R hsame, ← sub_eq_add_neg]
  simp_rw [hC]
  exact congrArg (fun z => _ - z)
    (upper_uncontracted_sum (dualRates R) hy hx a.val.1 a.val.2 sameContractionOffset)

private theorem transport_same {L : Lattice}
    (a b : ProjectedState (L := L) (A := A) (d := d)) (h : a.val.1 = b.val.1) :
    appendTransport A (d+1) b.val.1.val a.val.2.val b.val.2.val =
      DetStructures.delta a.val.2.val b.val.2.val := by
  unfold appendTransport
  rw [← h, repair_eq_of_adjacent A (Nat.zero_lt_succ d) a.prop a.val.2.prop.2]

theorem upRawGenerator_eq_projected (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hup : A.sameAbove (d+1) = false)
    (hy : A.size d = n) (hx : A.size (d+1) = n+1)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    upRawGenerator R (upEquiv R hup hy hx a) (upEquiv R hup hy hx b) =
      projectedGenerator (fun _ => R)
        (fun y y' => chamberRawGenerator R true (rowEquiv hy y) (rowEquiv hy y')) a b := by
  change _ = (chamberRawGenerator R true (rowEquiv hy a.val.1) (rowEquiv hy b.val.1)) *
    appendTransport A (d+1) b.val.1.val a.val.2.val b.val.2.val +
      if a.val.1 = b.val.1 then appendOwnGenerator R.lattice A d R
        a.val.1.val a.val.2.val b.val.2.val else 0
  by_cases hl : b.val.1 = a.val.1
  · rw [ite_eq_left hl.symm, transport_same a b hl.symm]
    by_cases hu : b.val.2 = a.val.2
    · have hab : b = a := Subtype.ext (Prod.ext hl hu)
      subst b
      simpa [DetStructures.delta] using upRawGenerator_projected_diag R hR hup hy hx a
    · have hne : a.val.2.val ≠ b.val.2.val := fun h => hu (Subtype.ext h.symm)
      simp only [DetStructures.delta, hne, ite_false, mul_zero, zero_add]
      exact upRawGenerator_projected_own R hR hup hy hx a b hl hu
  · rw [ite_eq_right (Ne.symm hl), add_zero]
    exact upRawGenerator_projected_lower R hR hup hy hx a b hl

theorem sameRawGenerator_eq_projected (R : Rates) (hR : PositiveRates R)
    {n : ℕ} (hsame : A.sameAbove (d+1) = true)
    (hy : A.size d = n) (hx : A.size (d+1) = n)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    sameRawGenerator R (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b) =
      projectedGenerator (fun _ => dualRates R)
        (fun y y' => chamberRawGenerator R false (rowEquiv hy y) (rowEquiv hy y')) a b := by
  change _ = (chamberRawGenerator R false (rowEquiv hy a.val.1) (rowEquiv hy b.val.1)) *
    appendTransport A (d+1) b.val.1.val a.val.2.val b.val.2.val +
      if a.val.1 = b.val.1 then appendOwnGenerator R.lattice A d (dualRates R)
        a.val.1.val a.val.2.val b.val.2.val else 0
  by_cases hl : b.val.1 = a.val.1
  · rw [ite_eq_left hl.symm, transport_same a b hl.symm]
    by_cases hu : b.val.2 = a.val.2
    · have hab : b = a := Subtype.ext (Prod.ext hl hu)
      subst b
      simpa [DetStructures.delta] using sameRawGenerator_projected_diag R hR hsame hy hx a
    · have hne : a.val.2.val ≠ b.val.2.val := fun h => hu (Subtype.ext h.symm)
      simp only [DetStructures.delta, hne, ite_false, mul_zero, zero_add]
      exact sameRawGenerator_projected_own R hR hsame hy hx a b hl hu
  · rw [ite_eq_right (Ne.symm hl), add_zero]
    exact sameRawGenerator_projected_lower R hR hsame hy hx a b hl

private theorem delta_transport {L : Lattice} {α β : Type*}
    (e : ProjectedState (L := L) (A := A) (d := d) ≃ α)
    (y : CanonicalRow L (A.size d) ≃ β)
    (a b : ProjectedState (L := L) (A := A) (d := d)) :
    DetStructures.delta (e a) (e b) = DetStructures.delta (y a.val.1) (y b.val.1) *
      appendTransport A (d+1) b.val.1.val a.val.2.val b.val.2.val := by
  by_cases hl : a.val.1 = b.val.1
  · rw [transport_same a b hl]
    by_cases hu : a.val.2.val = b.val.2.val
    · have hab : a = b := Subtype.ext (Prod.ext hl (Subtype.ext hu))
      subst b
      simp [DetStructures.delta]
    · have hab : e a ≠ e b := fun h => hu (congrArg (fun p => p.val.2.val) (e.injective h))
      simp [DetStructures.delta, hl, hab, hu]
  · have hab : e a ≠ e b := fun h => hl (congrArg (fun p => p.val.1) (e.injective h))
    have hy : y a.val.1 ≠ y b.val.1 := fun h => hl (y.injective h)
    simp [DetStructures.delta, hab, hy]

private theorem tilt_projected {L : Lattice} {α β : Type*}
    (e : ProjectedState (L := L) (A := A) (d := d) ≃ α)
    (y : CanonicalRow L (A.size d) ≃ β)
    (D : Fin (d+2) → Rates) (Q : β → β → ℝ) (F : α → α → ℝ)
    (h : β → ℝ) (H : α → ℝ) (hH : ∀ a, H (e a) = h (y a.val.1))
    (hh : ∀ u, h u ≠ 0) (c : ℝ)
    (a b : ProjectedState (L := L) (A := A) (d := d))
    (hF : F (e a) (e b) = projectedGenerator D (fun y₁ y₂ => Q (y y₁) (y y₂)) a b) :
    tiltGenerator F H c (e a) (e b) =
      projectedGenerator D (fun y₁ y₂ => tiltGenerator Q h c (y y₁) (y y₂)) a b := by
  unfold tiltGenerator
  rw [hH, hH, hF, delta_transport e y a b]
  unfold projectedGenerator DetStructures.GeneratorLift.projectedExtendedGenerator
  by_cases he : a.val.1 = b.val.1
  · simp only [ite_eq_left he]
    have hr : h (y b.val.1) / h (y a.val.1) = 1 := by rw [he, div_self (hh _)]
    rw [hr]
    ring
  · simp only [ite_eq_right he]
    ring

theorem upKernelH_projected_derivative (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (hup : A.sameAbove (d+1) = false) (hy : A.size d = n)
    (hx : A.size (d+1) = n+1) (D : Fin (d+2) → Rates)
    (hD : D (Fin.last (d+1)) = R) (h : Chamber R.lattice n → ℝ)
    (hh : ∀ y, 0 < h y) (c : ℝ)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    HasDerivWithinAt (fun t => Graphical.BlockDoobProjection.upKernelH R h c t
      (upEquiv R hup hy hx a) (upEquiv R hup hy hx b))
      (projectedGenerator D (fun y y' => tiltGenerator (chamberRawGenerator R true) h c
        (rowEquiv hy y) (rowEquiv hy y')) a b) (Set.Ici 0) 0 := by
  have H := upKernelH_hasDerivWithinAt_zero R hA h hh c (upEquiv R hup hy hx a) (upEquiv R hup hy hx b)
  have hg := tilt_projected (upEquiv R hup hy hx) (rowEquiv hy) D
    (chamberRawGenerator R true) (upRawGenerator R) h (h ∘ UpState.y)
    (fun _ => rfl) (fun u => (hh u).ne') c a b (by
      rw [upRawGenerator_eq_projected R hA.1 hup hy hx a b]
      simp only [projectedGenerator, hD])
  rwa [hg] at H

theorem sameKernelH_projected_derivative (R : Rates) (hA : AdmissibleRates R)
    {n : ℕ} (hsame : A.sameAbove (d+1) = true) (hy : A.size d = n)
    (hx : A.size (d+1) = n) (D : Fin (d+2) → Rates)
    (hD : D (Fin.last (d+1)) = dualRates R) (h : Chamber R.lattice n → ℝ)
    (hh : ∀ y, 0 < h y) (c : ℝ)
    (a b : ProjectedState (L := R.lattice) (A := A) (d := d)) :
    HasDerivWithinAt (fun t => Graphical.BlockDoobProjection.sameKernelH R h c t
      (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b))
      (projectedGenerator D (fun y y' => tiltGenerator (chamberRawGenerator R false) h c
        (rowEquiv hy y) (rowEquiv hy y')) a b) (Set.Ici 0) 0 := by
  have H := sameKernelH_hasDerivWithinAt_zero R hA h hh c
    (sameEquiv R hsame hy hx a) (sameEquiv R hsame hy hx b)
  have hg := tilt_projected (sameEquiv R hsame hy hx) (rowEquiv hy) D
    (chamberRawGenerator R false) (sameRawGenerator R) h (h ∘ SameState.y)
    (fun _ => rfl) (fun u => (hh u).ne') c a b (by
      rw [sameRawGenerator_eq_projected R hA.1 hsame hy hx a b]
      simp only [projectedGenerator, hD])
  rwa [hg] at H

end KM.GeneralGibbs.AdjacentGenerator
