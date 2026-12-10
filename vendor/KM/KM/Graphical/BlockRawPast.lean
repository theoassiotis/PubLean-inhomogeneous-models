module

public import KM.Graphical.BlockRawPaths

/-! Deterministic-time Markov conditioning on the complete observed past.
Finite ordered atoms determine the pushforwards of the restricted path
measures, including observations at the absorbing cemetery. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace KM.Graphical.BlockRawHistory

open BlockRawFiniteLaw
variable {α : Type*} [TopologicalSpace α] [Countable α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

abbrev ClosedPast (α : Type*) (s : ℝ≥0) := Set.Iic s → α

def fullPast (s : ℝ≥0) (f : PathSpace.Space α) : ClosedPast α s :=
  fun u => PathSpace.eval (u.val : ℝ) f

omit [Countable α] [MeasurableSingletonClass α] in
theorem fullPast_measurable (s : ℝ≥0) : Measurable (fullPast (α := α) s) :=
  Measurable.of_eval fun u => PathSpace.measurable_eval (u.val : ℝ)

private theorem strictMono_snoc {m : ℕ} (t : Fin (m+1) → ℝ≥0) (ht : StrictMono t)
    (s : ℝ≥0) (hs : t (Fin.last m) < s) : StrictMono (Fin.snoc t s) := by
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using hs
  · simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ]
    exact ht j.castSucc_lt_succ

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem event_snoc {m : ℕ} (t : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → α)
    (u : ℝ≥0) (b : α) :
    {f : PathSpace.Space α | ∀ i, PathSpace.eval (Fin.snoc (α := fun _ => ℝ≥0) t u i : ℝ) f =
      Fin.snoc (α := fun _ => α) z b i} =
    {f | (∀ i, PathSpace.eval (t i : ℝ) f = z i) ∧ PathSpace.eval (u:ℝ) f = b} := by
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc,
      by simpa only [Fin.snoc_last] using h (Fin.last (m+1))⟩
  · rintro ⟨h, hb⟩ i
    exact Fin.lastCases (by simpa only [Fin.snoc_last] using hb)
      (fun j => by simpa only [Fin.snoc_castSucc] using h j) i

omit [Countable α] [MeasurableSingletonClass α] in
private theorem ordered_atom_future (P : ℝ≥0 → α → PMF α)
    (μ : Measure (PathSpace.Space α)) (a : α)
    (hfdd : ∀ {m : ℕ} (times : Fin m → ℝ≥0), StrictMono times → ∀ z : Fin m → α,
      μ {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
        historyPMF P a (durations 0 (List.ofFn times)) (List.ofFn z))
    (s d : ℝ≥0) (hd : 0 < d) {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ht : StrictMono t) (hlast : t (Fin.last m) = s) (z : Fin (m+1) → α) (b : α) :
    μ {f | (∀ i, PathSpace.eval (t i : ℝ) f = z i) ∧ PathSpace.eval ((s+d:ℝ≥0):ℝ) f = b} =
      μ {f | ∀ i, PathSpace.eval (t i : ℝ) f = z i} * P d (z (Fin.last m)) b := by
  have hlt : t (Fin.last m) < s+d := by rw [hlast]; exact lt_add_of_pos_right _ hd
  rw [← event_snoc t z (s+d) b, hfdd _ (strictMono_snoc t ht _ hlt), hfdd _ ht,
    historyPMF_atom_prod, historyPMF_atom_prod]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_apply_zero, ← Fin.castSucc_succ, Fin.succ_last, Fin.snoc_castSucc,
    Fin.snoc_last, hlast, add_tsub_cancel_left, tsub_zero, mul_assoc]

/-- Conditional deterministic-time transition given any measurable event
of the full closed joint past, with every possible cemetery observation. -/
theorem fullPast_endpoint_of_atoms (P : ℝ≥0 → α → PMF α) (h0 : ∀ x, P 0 x = PMF.pure x)
    (μ : Measure (PathSpace.Space α)) [IsFiniteMeasure μ] (a : α)
    (hfdd : ∀ {m : ℕ} (times : Fin m → ℝ≥0), StrictMono times → ∀ z : Fin m → α,
      μ {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
        historyPMF P a (durations 0 (List.ofFn times)) (List.ofFn z))
    (s d : ℝ≥0) (x b : α) (C : Set (ClosedPast α s)) (hC : MeasurableSet C) :
    μ {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧ PathSpace.eval ((s+d:ℝ≥0):ℝ) f = b} =
      μ {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} * P d x b := by
  classical
  by_cases hd : d = 0
  · subst d
    rw [h0, PMF.pure_apply, add_zero]
    by_cases hb : b = x
    · subst b
      simp
    · have he : {f : PathSpace.Space α | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧
          PathSpace.eval (s:ℝ) f = b} = ∅ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hb (h.2.2.symm.trans h.2.1)
      rw [he, measure_empty, ite_eq_right hb, mul_zero]
  have hpos : 0 < d := lt_of_le_of_ne bot_le (Ne.symm hd)
  let P0 : Set (PathSpace.Space α) := {f | PathSpace.eval (s:ℝ) f = x}
  let F : Set (PathSpace.Space α) := {f | PathSpace.eval ((s+d:ℝ≥0):ℝ) f = b}
  let μ₁ := (μ.restrict (P0 ∩ F)).map (fullPast s)
  let μ₀ := (μ.restrict P0).map (fullPast s)
  let ν := (P d x b) • μ₀
  have hμ₁ {A : Set (ClosedPast α s)} (hA : MeasurableSet A) :
      μ₁ A = μ {f | fullPast s f ∈ A ∧ PathSpace.eval (s:ℝ) f = x ∧
        PathSpace.eval ((s+d:ℝ≥0):ℝ) f = b} := by
    rw [Measure.map_apply (fullPast_measurable s) hA,
      Measure.restrict_apply (hA.preimage (fullPast_measurable s))]
    rfl
  have hν {A : Set (ClosedPast α s)} (hA : MeasurableSet A) :
      ν A = μ {f | fullPast s f ∈ A ∧ PathSpace.eval (s:ℝ) f = x} * P d x b := by
    rw [Measure.smul_apply, Measure.map_apply (fullPast_measurable s) hA,
      Measure.restrict_apply (hA.preimage (fullPast_measurable s)), smul_eq_mul, mul_comm]
    rfl
  have : IsFiniteMeasure μ₀ := by dsimp only [μ₀]; infer_instance
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (PMF.apply_lt_top _ _) (measure_lt_top μ₀ _)⟩
  have heq : μ₁ = ν := by
    apply IsProjectiveLimit.unique (P := fun I : Finset (Set.Iic s) => ν.map I.restrict) ?_ (fun _ => rfl)
    intro I
    apply Measure.ext_of_singleton
    intro v
    let project : ClosedPast α s → (I → α) := I.restrict
    have hp : Measurable project := Finset.measurable_restrict I
    have hv : MeasurableSet ({v} : Set (I → α)) := measurableSet_singleton v
    change μ₁.map project {v} = ν.map project {v}
    rw [Measure.map_apply hp hv, Measure.map_apply hp hv, hμ₁ (hp hv), hν (hp hv)]
    let c : Set.Iic s := ⟨s, le_rfl⟩
    by_cases hconflict : ∃ i : I, i.val = c ∧ v i ≠ x
    · obtain ⟨i, hi, hix⟩ := hconflict
      have hnone : {f : PathSpace.Space α | fullPast s f ∈ project ⁻¹' {v} ∧
          PathSpace.eval (s:ℝ) f = x} = ∅ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hval : PathSpace.eval (i.val.val : ℝ) f = v i := congrFun h.1 i
        rw [hi] at hval
        exact hix (hval.symm.trans h.2)
      have hn : μ {f | fullPast s f ∈ project ⁻¹' {v} ∧ PathSpace.eval (s:ℝ) f = x ∧
          PathSpace.eval ((s+d:ℝ≥0):ℝ) f = b} = 0 := by
        apply measure_mono_null (t := {f | fullPast s f ∈ project ⁻¹' {v} ∧ PathSpace.eval (s:ℝ) f = x})
        · exact fun _ h => ⟨h.1, h.2.1⟩
        · rw [hnone, measure_empty]
      rw [hn, hnone, measure_empty, zero_mul]
    · let J := insert c I
      let m := J.card - 1
      have hcard : J.card = m+1 := by
        have hn : 0 < J.card := Finset.card_pos.2 ⟨c, by simp [J]⟩
        dsimp [m]
        omega
      let e : Fin (m+1) ≃o J := J.orderIsoOfFin hcard
      let t : Fin (m+1) → ℝ≥0 := fun i => (e i).val.val
      let z (i : Fin (m+1)) : α :=
        if hi : (e i).val = c then x else
          v ⟨(e i).val, (Finset.mem_insert.1 (e i).property).resolve_left hi⟩
      have ht : StrictMono t := fun i j hij => e.strictMono hij
      have hlast : (e (Fin.last m)).val = c := by
        have hc : c ∈ J := by simp [J]
        let i := e.symm (⟨c,hc⟩ : J)
        have hi : e i = ⟨c,hc⟩ := e.apply_symm_apply _
        have hl := e.monotone (Fin.le_last i)
        rw [hi] at hl
        exact Subtype.ext (le_antisymm (e (Fin.last m)).val.property hl)
      have he (f : PathSpace.Space α) :
          (fullPast s f ∈ project ⁻¹' {v} ∧ PathSpace.eval (s:ℝ) f = x) ↔
          ∀ i, PathSpace.eval (t i : ℝ) f = z i := by
        constructor
        · intro h i
          by_cases hi : (e i).val = c
          · simpa only [t, z, dite_eq_left hi, hi] using h.2
          · dsimp only [z]
            rw [dite_eq_right hi]
            have hproject : project (fullPast s f) = v := h.1
            exact congrFun hproject ⟨(e i).val, (Finset.mem_insert.1 (e i).property).resolve_left hi⟩
        · intro h
          have hx := h (Fin.last m)
          have hx' : PathSpace.eval (s:ℝ) f = x := by
            have hz' : z (Fin.last m) = x := dite_eq_left hlast
            rw [hz'] at hx
            simpa only [t, hlast] using hx
          refine ⟨?_, hx'⟩
          change project (fullPast s f) = v
          funext j
          have hj : j.val ∈ J := Finset.mem_insert_of_mem j.property
          let i := e.symm (⟨j.val,hj⟩ : J)
          have hi : e i = ⟨j.val,hj⟩ := e.apply_symm_apply _
          by_cases hjc : j.val = c
          · have hvx : v j = x := by by_contra hv; exact hconflict ⟨j, hjc, hv⟩
            change PathSpace.eval (j.val.val : ℝ) f = v j
            rw [hjc, hvx]
            exact hx'
          · have hh := h i
            have hval : (e i).val = j.val := congrArg Subtype.val hi
            have hzj : z i = v j := by
              dsimp only [z]
              rw [dite_eq_right (fun h => hjc (hval.symm.trans h))]
              exact congrArg v (Subtype.ext hval)
            have htj : t i = j.val.val := congrArg Subtype.val hval
            rw [hzj, htj] at hh
            exact hh
      have he' (f : PathSpace.Space α) :
          (fullPast s f ∈ project ⁻¹' {v} ∧ PathSpace.eval (s:ℝ) f = x ∧
            PathSpace.eval ((s+d:ℝ≥0):ℝ) f = b) ↔
          (∀ i, PathSpace.eval (t i : ℝ) f = z i) ∧ PathSpace.eval ((s+d:ℝ≥0):ℝ) f = b := by
        rw [← he, and_assoc]
      simp_rw [he', he]
      have hl : t (Fin.last m) = s := congrArg Subtype.val hlast
      have hz : z (Fin.last m) = x := by simp [z, hlast]
      simpa only [hz] using ordered_atom_future P μ a hfdd s d hpos t ht hl z b
  exact (hμ₁ hC).symm.trans ((congrArg (fun m : Measure (ClosedPast α s) => m C) heq).trans (hν hC))

/-- A state projection whose rows have the lower transition law evolves
by that law even when conditioning uses the complete joint past. -/
theorem fullPast_projected_endpoint_of_atoms {β : Type*}
    (P : ℝ≥0 → α → PMF α) (h0 : ∀ x, P 0 x = PMF.pure x)
    (Q : ℝ≥0 → β → PMF β) (p : α → β)
    (hPQ : ∀ t x, (P t x).map p = Q t (p x))
    (μ : Measure (PathSpace.Space α)) [IsFiniteMeasure μ] (a : α)
    (hfdd : ∀ {m : ℕ} (times : Fin m → ℝ≥0), StrictMono times → ∀ z : Fin m → α,
      μ {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
        historyPMF P a (durations 0 (List.ofFn times)) (List.ofFn z))
    (s d : ℝ≥0) (x : α) (b : β) (C : Set (ClosedPast α s)) (hC : MeasurableSet C) :
    μ {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧
        p (PathSpace.eval ((s+d:ℝ≥0):ℝ) f) = b} =
      μ {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x} * Q d (p x) b := by
  classical
  let fiber := {y : α // p y = b}
  let E (y : fiber) : Set (PathSpace.Space α) :=
    {f | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧ PathSpace.eval ((s+d:ℝ≥0):ℝ) f = y.val}
  have he : {f : PathSpace.Space α | fullPast s f ∈ C ∧ PathSpace.eval (s:ℝ) f = x ∧
      p (PathSpace.eval ((s+d:ℝ≥0):ℝ) f) = b} = ⋃ y : fiber, E y := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨h, hx, hb⟩
      exact ⟨⟨PathSpace.eval ((s+d:ℝ≥0):ℝ) f, hb⟩, h, hx, rfl⟩
    · rintro ⟨y, h, hx, hy⟩
      exact ⟨h, hx, (congrArg p hy).trans y.property⟩
  have hE (y : fiber) : MeasurableSet (E y) :=
    (hC.preimage (fullPast_measurable s)).inter
      ((measurableSet_eq_fun (PathSpace.measurable_eval (s:ℝ)) measurable_const).inter
        (measurableSet_eq_fun (PathSpace.measurable_eval ((s+d:ℝ≥0):ℝ)) measurable_const))
  have hdE : Pairwise fun y z => Disjoint (E y) (E z) :=
    fun _ _ h => Set.disjoint_left.2 fun _ hy hz => h (Subtype.ext (hy.2.2.symm.trans hz.2.2))
  have hsum : (∑' y : fiber, P d x y.val) = Q d (p x) b := by
    have h := congrArg (fun v : PMF β => v b) (hPQ d x)
    rw [PMF.map_apply] at h
    rw [← h]
    change (∑' y : {y : α | p y = b}, P d x y.val) = _
    rw [tsum_subtype]
    apply tsum_congr
    intro y
    by_cases hy : p y = b <;> simp [hy, eq_comm, Set.indicator]
  rw [he, measure_iUnion hdE hE, ← hsum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => fullPast_endpoint_of_atoms P h0 μ a hfdd s d x y.val C hC

end KM.Graphical.BlockRawHistory
