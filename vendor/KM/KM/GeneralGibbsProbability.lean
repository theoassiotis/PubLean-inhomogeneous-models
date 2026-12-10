module

public import KM.GeneralGibbsInputs
public import DetStructures.Gibbs.Tower

/-! Normalization and support of the source Gibbs products, for arbitrary
top-row laws. The induction uses the actual adjacent stochastic links. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open DetStructures (CountingProbability countingProbability_joint)

namespace KM.GeneralGibbs

open Graphical.BlockDoobProjection Graphical.BlockDoobProjectionAlgebra

variable {L : Lattice}

private theorem countingProbability_of_equiv {α β : Type*} (e : α ≃ β)
    (f : β → ℝ) (h : CountingProbability (f ∘ e)) : CountingProbability f :=
  ⟨fun x => by simpa using h.1 (e.symm x), e.summable_iff.mp h.2.1,
    (e.tsum_eq f).symm.trans h.2.2⟩

private theorem countingProbability_subtype {α : Type*} (p : α → Prop)
    (f : α → ℝ) (hf : CountingProbability f) (hs : ∀ x, ¬p x → f x = 0) :
    CountingProbability (fun x : Subtype p => f x.val) := by
  refine ⟨fun x => hf.1 x.val, hf.2.1.comp_injective Subtype.val_injective, ?_⟩
  have hsp : Function.support f ⊆ {x | p x} := by
    intro x hx
    by_contra h
    exact hx (hs x h)
  exact (tsum_subtype_eq_of_support_subset hsp).trans hf.2.2

abbrev IncreasingRows (L : Lattice) (n : ℕ) := (i : Fin (n+1)) → Chamber L (i.val+1)
abbrev EvenRows (L : Lattice) (n : ℕ) := (i : Fin n) → Chamber L (i.val+1)
abbrev AlternatingRows (L : Lattice) (n : ℕ) := IncreasingRows L n × EvenRows L n

private def Increasing.prefix {n : ℕ} (D : Increasing L (n+1)) : Increasing L n :=
  ⟨D.bottom, fun i => D.up i.castSucc⟩

private def Alternating.prefix {n : ℕ} (D : Alternating L (n+1)) : Alternating L n :=
  ⟨D.bottom, fun i => D.same i.castSucc, fun i => D.up i.castSucc⟩

private def Increasing.rawGibbsMass {n : ℕ} (D : Increasing L n)
    (w : Chamber L (n+1) → ℝ) (r : IncreasingRows L n) : ℝ :=
  w (r (Fin.last n)) * ∏ i : Fin n, (D.up i).rowLink (r i.succ) (r i.castSucc)

private def Alternating.rawGibbsMass {n : ℕ} (D : Alternating L n)
    (w : Chamber L (n+1) → ℝ) (r : AlternatingRows L n) : ℝ :=
  w (r.1 (Fin.last n)) * ∏ i : Fin n,
    (D.up i).rowLink (r.1 i.succ) (r.2 i) * (D.same i).rowLink (r.2 i) (r.1 i.castSucc)

private def firstRowEquiv (L : Lattice) : IncreasingRows L 0 ≃ Chamber L 1 :=
  Equiv.piUnique (fun i : Fin 1 => Chamber L (i.val+1))

private theorem increasingRaw_probability {n : ℕ} (D : Increasing L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    CountingProbability (D.rawGibbsMass w) := by
  induction n with
  | zero =>
    apply countingProbability_of_equiv (firstRowEquiv L).symm
    have h : D.rawGibbsMass w ∘ (firstRowEquiv L).symm = w := by
      funext x
      simp only [Function.comp_apply, Increasing.rawGibbsMass, Fin.prod_univ_zero, mul_one]
      exact congrArg w ((firstRowEquiv L).apply_symm_apply x)
    rw [h]
    exact hw
  | succ n ih =>
    let e : IncreasingRows L n × Chamber L (n+2) ≃ IncreasingRows L (n+1) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun i : Fin (n+2) => Chamber L (i.val+1)))
    apply countingProbability_of_equiv e
    have hprob := countingProbability_joint hw
      (fun x => ih D.prefix ((D.up (Fin.last n)).rowLink_probability x))
    convert hprob using 1
    funext q
    simp only [Function.comp_apply, Increasing.rawGibbsMass, Increasing.prefix, e, Equiv.trans_apply,
      Equiv.prodComm_apply, Fin.snocEquiv_apply, Fin.snoc_last, Fin.prod_univ_castSucc]
    simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_castSucc, Prod.swap]
    ring

private def lastRowsEquiv (L : Lattice) (n : ℕ) :
    (AlternatingRows L n × Chamber L (n+1)) × Chamber L (n+2) ≃ AlternatingRows L (n+1) :=
  let e₁ := Fin.snocEquiv (fun i : Fin (n+2) => Chamber L (i.val+1))
  let e₂ := Fin.snocEquiv (fun i : Fin (n+1) => Chamber L (i.val+1))
  { toFun := fun a => (e₁ (a.2, a.1.1.1), e₂ (a.1.2, a.1.1.2))
    invFun := fun r => ((((e₁.symm r.1).2, (e₂.symm r.2).2), (e₂.symm r.2).1), (e₁.symm r.1).1)
    left_inv := by
      rintro ⟨⟨⟨a,b⟩,y⟩,x⟩
      simp
    right_inv := by
      rintro ⟨a,b⟩
      simp }

private theorem alternatingRaw_probability {n : ℕ} (D : Alternating L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    CountingProbability (D.rawGibbsMass w) := by
  induction n with
  | zero =>
    let e : AlternatingRows L 0 ≃ Chamber L 1 :=
      { toFun := fun a => firstRowEquiv L a.1
        invFun := fun x => ((firstRowEquiv L).symm x, fun i => Fin.elim0 i)
        left_inv := fun a => Prod.ext ((firstRowEquiv L).symm_apply_apply a.1)
          (funext fun i => Fin.elim0 i)
        right_inv := (firstRowEquiv L).apply_symm_apply }
    apply countingProbability_of_equiv e.symm
    have h : D.rawGibbsMass w ∘ e.symm = w := by
      funext x
      simp only [Function.comp_apply, Alternating.rawGibbsMass, Fin.prod_univ_zero, mul_one]
      exact congrArg w ((firstRowEquiv L).apply_symm_apply x)
    rw [h]
    exact hw
  | succ n ih =>
    apply countingProbability_of_equiv (lastRowsEquiv L n)
    have hprob := countingProbability_joint (α := AlternatingRows L n × Chamber L (n+1)) hw (fun x =>
      countingProbability_joint (ι := Chamber L (n+1)) ((D.up (Fin.last n)).rowLink_probability x)
        (fun y => ih D.prefix ((D.same (Fin.last n)).rowLink_probability y)))
    convert hprob using 1
    funext q
    simp only [Function.comp_apply, Alternating.rawGibbsMass, Alternating.prefix, lastRowsEquiv,
      Equiv.coe_fn_mk, Fin.snocEquiv_apply, Fin.snoc_last, Fin.prod_univ_castSucc]
    simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_castSucc]
    ring

private theorem UpStep.rowLink_zero {k : ℕ} (S : UpStep L k)
    (x : Chamber L (k+1)) (y : Chamber L k) (h : ¬InterlacesUp y x) : S.rowLink x y = 0 := by
  have hz : linkUp S.base.rates x y = 0 := by
    simp only [linkUp]
    split_ifs with hh
    · exact (h hh).elim
    · rfl
  simp only [UpStep.rowLink, upRowLink, link, DoobTransform.scale, hz, zero_mul, zero_div]

private theorem SameStep.rowLink_zero {k : ℕ} (S : SameStep L k)
    (x y : Chamber L k) (h : ¬InterlacesSame y x) : S.rowLink x y = 0 := by
  have hz : linkSame S.base.rates x y = 0 := by
    simp only [linkSame]
    split_ifs with hh
    · exact (h hh).elim
    · rfl
  simp only [SameStep.rowLink, sameRowLink, link, DoobTransform.scale, hz, zero_mul, zero_div]

/-- The entire Gibbs product (44) is a normalized counting density. -/
theorem Increasing.gibbsMass_probability {n : ℕ} (D : Increasing L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    CountingProbability (D.gibbsMass w) := by
  let p (r : IncreasingRows L n) := ∀ i : Fin n, InterlacesUp (r i.castSucc) (r i.succ)
  let e : {r // p r} ≃ IncreasingState L n :=
    ⟨fun r => ⟨r.val, r.property⟩, fun a => ⟨a.row, a.interlaces⟩, fun _ => rfl, fun _ => rfl⟩
  apply countingProbability_of_equiv e
  exact countingProbability_subtype p (D.rawGibbsMass w) (increasingRaw_probability D hw)
    (fun r hr => by
      classical
      unfold p at hr
      push Not at hr
      obtain ⟨i, hi⟩ := hr
      unfold Increasing.rawGibbsMass
      rw [Finset.prod_eq_zero (Finset.mem_univ i) ((D.up i).rowLink_zero _ _ hi), mul_zero])

/-- The entire Gibbs product (51) is a normalized counting density. -/
theorem Alternating.gibbsMass_probability {n : ℕ} (D : Alternating L n)
    {w : Chamber L (n+1) → ℝ} (hw : CountingProbability w) :
    CountingProbability (D.gibbsMass w) := by
  let p (r : AlternatingRows L n) :=
    (∀ i : Fin n, InterlacesSame (r.1 i.castSucc) (r.2 i)) ∧
    (∀ i : Fin n, InterlacesUp (r.2 i) (r.1 i.succ))
  let e : {r // p r} ≃ AlternatingState L n :=
    ⟨fun r => ⟨r.val.1, r.val.2, r.prop.1, r.prop.2⟩,
      fun a => ⟨(a.odd, a.even), a.sameInterlaces, a.upInterlaces⟩, fun _ => rfl, fun _ => rfl⟩
  apply countingProbability_of_equiv e
  exact countingProbability_subtype p (D.rawGibbsMass w) (alternatingRaw_probability D hw)
    (fun r hr => by
      classical
      unfold p at hr
      unfold Alternating.rawGibbsMass
      by_cases h : ∀ i : Fin n, InterlacesSame (r.1 i.castSucc) (r.2 i)
      · obtain ⟨i, hi⟩ := not_forall.mp (fun hu => hr ⟨h, hu⟩)
        have hz : (D.up i).rowLink (r.1 i.succ) (r.2 i) *
            (D.same i).rowLink (r.2 i) (r.1 i.castSucc) = 0 := by
          rw [(D.up i).rowLink_zero _ _ hi, zero_mul]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        have hz : (D.up i).rowLink (r.1 i.succ) (r.2 i) *
            (D.same i).rowLink (r.2 i) (r.1 i.castSucc) = 0 := by
          rw [(D.same i).rowLink_zero _ _ hi, mul_zero]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
)

end KM.GeneralGibbs
