module

public import KM.Graphical.BlockRawAtoms
public import KM.Graphical.BlockRawRational

/-! The entire lower rational trajectory has the law of the constructed
independent killed row, including the cemetery. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawRational

open BlockRawKernel BlockRawFiniteLaw BlockRawHistory AdmissibleKilledProcess

/-- The strictly time-ordered rational observations of the actual trace. -/
theorem law_atom_ofFn {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α]
    (P : ℝ≥0 → α → PMF α) (hCK : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) {m : ℕ} (q : Fin m → ℚ) (hq : StrictMono (time ∘ q)) (z : Fin m → α) :
    law P x {f | ∀ i, f (q i) = z i} =
      historyPMF P x (durations 0 (List.ofFn (time ∘ q))) (List.ofFn z) := by
  let I := Finset.univ.image q
  let qi (i : Fin m) : I := ⟨q i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
  let A : Set (I → α) := {f | ∀ i, f (qi i) = z i}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  change law P x (I.restrict ⁻¹' A) = _
  rw [← Measure.map_apply (Finset.measurable_restrict I) hA, law_finite P hCK,
    Measure.map_apply (by fun_prop) hA]
  have hI : I.image time = Finset.univ.image (time ∘ q) := Finset.image_image
  exact finitePMF_atom_ofFn_of_image P x (time ∘ q) hq z (I.image time) hI.symm

private theorem lower_fdd {R : Rates} (hA : AdmissibleRates R) (dual : Bool) {n m : ℕ}
    (a : Option (Chamber R.lattice n)) (t : Fin m → ℝ≥0) (ht : Monotone t)
    (z : Fin m → Option (Chamber R.lattice n)) :
    (AdmissibleKilledCemeteryMarkov.pathLaw R dual (a.map chamberLive))
      {f | ∀ i, (PathSpace.eval (t i : ℝ) f).map liveChamber = z i} =
      historyPMF (lowerRow R hA dual) a (durations 0 (List.ofFn t)) (List.ofFn z) := by
  cases m with
  | zero =>
    have he : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) | ∀ i : Fin 0,
        (PathSpace.eval (t i : ℝ) f).map liveChamber = z i} = Set.univ := by
      ext f
      simp
    rw [he, measure_univ]
    simp [durations, PMF.pure_apply]
  | succ m =>
    have he : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) | ∀ i,
        (PathSpace.eval (t i : ℝ) f).map liveChamber = z i} =
        {f | ∀ i, PathSpace.eval (t i : ℝ) f = (z i).map chamberLive} := by
      ext f
      simp only [Set.mem_ofPred_eq]
      apply forall_congr'
      intro i
      have hl (s : AdmissibleKilledProcess.State R n) : (s.map liveChamber).map chamberLive = s := by
        cases s <;> simp
      have hr (s : Option (Chamber R.lattice n)) : (s.map chamberLive).map liveChamber = s := by
        cases s <;> simp
      exact ⟨fun h => by simpa only [hl] using congrArg (Option.map chamberLive) h,
        fun h => by simpa only [hr] using congrArg (Option.map liveChamber) h⟩
    rw [he, historyPMF_atom_prod,
      AdmissibleKilledCemeteryMarkov.pathLaw_fdd R hA dual (a.map chamberLive) t ht]
    simp_rw [tsub_zero, lowerRow_eq_killedKernel R hA dual]

private theorem lower_finite {R : Rates} (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (a : Option (Chamber R.lattice n)) (J : Finset ℝ≥0) :
    ((AdmissibleKilledCemeteryMarkov.pathLaw R dual (a.map chamberLive)).map
      (fun f (t : J) => (PathSpace.eval (t.val : ℝ) f).map liveChamber)) =
        (finitePMF (lowerRow R hA dual) a J).toMeasure := by
  apply Measure.ext_of_singleton
  intro z
  have hm : Measurable (fun f : PathSpace.Space (AdmissibleKilledProcess.State R n) =>
      fun u : J => (PathSpace.eval (u.val : ℝ) f).map liveChamber) :=
    Measurable.of_eval fun u =>
      (measurable_of_countable (f := Option.map liveChamber)).comp (PathSpace.measurable_eval u)
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let t : Fin J.card → ℝ≥0 := J.orderEmbOfFin rfl
  have hJ : Finset.univ.image t = J := by
    apply Finset.ext
    intro u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (congrArg (u ∈ ·) (J.range_orderEmbOfFin rfl)).to_iff
  rw [finitePMF_singleton_ofFn (lowerRow R hA dual) a J t (J.orderEmbOfFin rfl).strictMono hJ]
  have he : (fun (f : PathSpace.Space (AdmissibleKilledProcess.State R n)) (u : J) =>
      (PathSpace.eval (u.val : ℝ) f).map liveChamber) ⁻¹' {z} =
      {f | ∀ i, (PathSpace.eval (t i : ℝ) f).map liveChamber = z (e i)} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]
    exact ⟨fun h i => h (e i), fun h u => by
      have hu := h (e.symm u)
      change (PathSpace.eval ((e (e.symm u)).val : ℝ) f).map liveChamber = z (e (e.symm u)) at hu
      simpa only [OrderIso.apply_symm_apply] using hu⟩
  rw [he]
  exact lower_fdd hA dual a t (J.orderEmbOfFin rfl).monotone (fun i => z (e i))

private theorem ae_actual_eval_time {R : Rates} (dual : Bool) {n : ℕ}
    (a : Option (Chamber R.lattice n)) :
    ∀ᵐ f ∂AdmissibleKilledCemeteryMarkov.pathLaw R dual (a.map chamberLive),
      ∀ q : ℚ, PathSpace.eval (q : ℝ) f = PathSpace.eval (time q : ℝ) f := by
  apply ae_all_iff.2
  intro q
  by_cases hq : (0 : ℝ) ≤ q
  · have ht : (time q : ℝ) = (q : ℝ) := max_eq_left hq
    simp [ht]
  have ht : (time q : ℝ) = 0 := max_eq_right (le_of_not_ge hq)
  rw [ht]
  cases a with
  | none =>
    rw [Option.map_none, AdmissibleKilledCemeteryMarkov.pathLaw]
    exact (ae_dirac_iff (measurableSet_eq_fun (PathSpace.measurable_eval _)
      (PathSpace.measurable_eval _))).2 rfl
  | some a =>
    change ∀ᵐ f ∂cadlagLaw R dual a,
      PathSpace.eval (q : ℝ) f = PathSpace.eval 0 f
    rw [cadlagLaw, PathSpace.processLaw]
    exact (ae_map_iff (PathSpace.measurable_pathMap _ _ (process_measurable R)).aemeasurable
      (measurableSet_eq_fun (PathSpace.measurable_eval _) (PathSpace.measurable_eval _))).2
      (ae_of_all _ fun f => process_before f (le_of_not_ge hq))

/-- The general raw lower rational law equals the pushforward of the actual
killed càdlàg row. Negative coordinates are included by constancy before zero. -/
theorem lowerLaw_eq_actualTrace {R : Rates} (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (a : Option (Chamber R.lattice n)) :
    law (lowerRow R hA dual) a =
      (AdmissibleKilledCemeteryMarkov.pathLaw R dual (a.map chamberLive)).map
        (fun f (q : ℚ) => (PathSpace.eval (q : ℝ) f).map liveChamber) := by
  symm
  apply IsProjectiveLimit.unique (P := fun I : Finset ℚ =>
    (law (lowerRow R hA dual) a).map I.restrict) ?_ (fun _ => rfl)
  intro I
  have he : (fun f (q : ℚ) => (PathSpace.eval (q : ℝ) f).map liveChamber) =ᵐ[
      AdmissibleKilledCemeteryMarkov.pathLaw R dual (a.map chamberLive)]
      (fun f q => (PathSpace.eval (time q : ℝ) f).map liveChamber) := by
    filter_upwards [ae_actual_eval_time dual a] with f hf
    funext q
    rw [hf q]
  dsimp only
  rw [Measure.map_congr he, law_finite (lowerRow R hA dual) (lowerRow_bind R hA dual)]
  let J := I.image time
  have hm : Measurable (fun (f : PathSpace.Space (AdmissibleKilledProcess.State R n)) (u : J) =>
     (PathSpace.eval (u.val : ℝ) f).map liveChamber) :=
    Measurable.of_eval fun u =>
      (measurable_of_countable (f := Option.map liveChamber)).comp (PathSpace.measurable_eval u)
  have htrace : Measurable (fun (f : PathSpace.Space (AdmissibleKilledProcess.State R n)) (q : ℚ) =>
     (PathSpace.eval (time q : ℝ) f).map liveChamber) :=
    Measurable.of_eval fun q =>
      (measurable_of_countable (f := Option.map liveChamber)).comp (PathSpace.measurable_eval (time q))
  rw [Measure.map_map (Finset.measurable_restrict _) htrace,
    ← lower_finite hA dual a J, Measure.map_map (by fun_prop) hm]
  rfl

end KM.Graphical.BlockRawRational
