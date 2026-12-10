module

public import KM.NaturalDoobHorizon
public import KM.Graphical.NaturalKilledMarkov
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Data.Finset.Sort

/-! Finite-horizon canonical Doob finite-dimensional laws. The terminal
change of measure is the explicit actual density, and all uses of the
killed Markov property refer to the constructed independent graphical paths. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalDoobHorizon
open Graphical NaturalKilledProcess

/-- Exact disintegration of the actual terminal tilt on any measurable path
event. All sums and integrals are nonnegative extended-real operations. -/
theorem law_apply_eq_tsum (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (T : ℝ) (x : Chamber R.lattice (n+1))
    (A : Set (Sample n)) (hA : MeasurableSet A) :
    law R hL n T x A = ∑' y : Chamber R.lattice (n+1),
      ENNReal.ofReal (RecursiveHarmonic.original R hL n y /
        RecursiveHarmonic.original R hL n x) *
      cadlagLaw R (UnboundedKilledPaths.chamberNaturals x)
        (A ∩ {f | PathSpace.eval T f = some (chamberLive hL y)}) := by
  rw [law,withDensity_apply _ hA]
  simp_rw [density_eq_tsum R hL n T x]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro y
    have hm : MeasurableSet {f : Sample n | PathSpace.eval T f = some (chamberLive hL y)} :=
      measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const
    rw [lintegral_indicator hm,lintegral_const]
    simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rw [Measure.restrict_apply hm,inter_comm]
  · intro y
    exact (measurable_const.indicator
      (measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const)).aemeasurable

/-- The positive h factors telescope over an actual finite observation row. -/
theorem fdd_scale_delta {α : Type*} (P : ℝ → α → α → ℝ) (h : α → ℝ)
    (hh : ∀ x, h x ≠ 0) (x : α) {m : ℕ}
    (times : Fin (m+1) → ℝ) (a : Fin (m+1) → α) :
    DetStructures.fdd (fun t => DoobTransform.scale (P t) h h)
      (DetStructures.delta x) times a =
    DetStructures.fdd P (DetStructures.delta x) times a * h (a (Fin.last m)) / h x := by
  have hprod : (∏ j : Fin m, h (a j.castSucc)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hh _)
  have htelescope : h (a 0) * (∏ j : Fin m, h (a j.succ)) =
      (∏ j : Fin m, h (a j.castSucc)) * h (a (Fin.last m)) := by
    exact (Fin.prod_univ_succ (fun i => h (a i))).symm.trans
      (Fin.prod_univ_castSucc (fun i => h (a i)))
  have hratio : h (a 0) / h x *
      (∏ j : Fin m, h (a j.succ) / h (a j.castSucc)) = h (a (Fin.last m)) / h x := by
    rw [Finset.prod_div_distrib]
    field_simp [hh x,hprod]
    nlinarith only [htelescope]
  simp only [DetStructures.Path.fdd_delta,DoobTransform.scale]
  simp_rw [div_eq_mul_inv,mul_assoc,Finset.prod_mul_distrib]
  have he := hratio
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib] at he
  calc
    _ = (P (times 0) x (a 0) * ∏ j : Fin m,
        P (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ)) *
        (h (a 0) * (h x)⁻¹ * ((∏ j : Fin m, h (a j.succ)) *
          ∏ j : Fin m, (h (a j.castSucc))⁻¹)) := by ring
    _ = _ := by rw [he]; ring

/-- A literal finite live cylinder on the actual càdlàg path space. -/
def cylinder {R : Rates} (hL : R.lattice = .halfLine) {n m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (a : Fin (m+1) → Chamber R.lattice (n+1)) :
    Set (Sample n) :=
  {f | ∀ j : Fin (m+1), PathSpace.eval (times j) f = some (chamberLive hL (a j))}

theorem measurableSet_cylinder {R : Rates} (hL : R.lattice = .halfLine) {n m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (a : Fin (m+1) → Chamber R.lattice (n+1)) :
    MeasurableSet (cylinder hL times a) := by
  simp only [cylinder,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun (PathSpace.measurable_eval (times j)) measurable_const

/-- The constructed killed path Markov bridge against the complete finite
live cylinder, reindexed onto the genuine càdlàg path law. -/
theorem cadlag_cylinder_endpoint_bridge (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice (n+1)) (T : ℝ≥0)
    (hT : times (Fin.last m) ≤ T) (y : Chamber R.lattice (n+1)) :
    cadlagLaw R (UnboundedKilledPaths.chamberNaturals x)
      (cylinder hL times a ∩ {f | PathSpace.eval T f = some (chamberLive hL y)}) =
    cadlagLaw R (UnboundedKilledPaths.chamberNaturals x) (cylinder hL times a) *
      ENNReal.ofReal (kmDet R false ((T : ℝ)-times (Fin.last m)) (a (Fin.last m)) y) := by
  let c : ℕ → Fin (m+1) := fun j => ⟨min j m,by omega⟩
  have hc : Monotone c := fun i j hij => by
    change min i m ≤ min j m
    exact min_le_min_right m hij
  let S := times ∘ c
  let b := a ∘ c
  have hcj (j : Fin (m+1)) : c j = j := Fin.ext (min_eq_left (by have := j.isLt; omega))
  have hcm : c m = Fin.last m := Fin.ext (min_self m)
  have hST : S m ≤ T := by simpa only [S,Function.comp_apply,hcm] using hT
  have h := NaturalKilledMarkov.history_endpoint_bridge hR hL hN x S (hmono.comp hc) b m T hST y
  have hm := measurableSet_cylinder hL times a
  have hme : MeasurableSet {f : Sample n | PathSpace.eval T f = some (chamberLive hL y)} :=
    measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const
  have hA : cadlagLaw R (UnboundedKilledPaths.chamberNaturals x) (cylinder hL times a) =
      NaturalIndependentPaths.law R (n+1) (NaturalKilledMarkov.history hL x S b m) := by
    rw [cadlagLaw,PathSpace.processLaw,Measure.map_apply
      (PathSpace.measurable_pathMap _ _ (process_measurable R _)) hm]
    congr 1
    ext ω
    apply forall_congr'
    intro j
    simp only [PathSpace.eval,PathSpace.pathMap,S,b,Function.comp_apply,hcj j]
  have hB : cadlagLaw R (UnboundedKilledPaths.chamberNaturals x)
      (cylinder hL times a ∩ {f | PathSpace.eval T f = some (chamberLive hL y)}) =
      NaturalIndependentPaths.law R (n+1) {ω | ω ∈ NaturalKilledMarkov.history hL x S b m ∧
        process R (UnboundedKilledPaths.chamberNaturals x) T ω = some (chamberLive hL y)} := by
    rw [cadlagLaw,PathSpace.processLaw,Measure.map_apply
      (PathSpace.measurable_pathMap _ _ (process_measurable R _)) (hm.inter hme)]
    congr 1
    ext ω
    apply and_congr_left
    intro _
    apply forall_congr'
    intro j
    simp only [PathSpace.eval,PathSpace.pathMap,S,b,Function.comp_apply,hcj j]
  rw [hB,hA]
  simpa only [S,b,Function.comp_apply,hcm] using h

/-- Every intermediate live finite-dimensional distribution of the actual
terminally tilted path law has the literal canonical Doob semigroup factors.
The horizon may be strictly later than the last observation. -/
theorem law_fdd_live (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice (n+1)) (T : ℝ≥0)
    (hT : times (Fin.last m) ≤ T) :
    law R hL n T x (cylinder hL times a) =
      ENNReal.ofReal (DetStructures.fdd (DoobTransform.original R hL n)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  let z := a (Fin.last m)
  let d : ℝ := (T : ℝ)-times (Fin.last m)
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hT)
  have hp (y : Chamber R.lattice (n+1)) : 0 < RecursiveHarmonic.original R hL n y :=
    (RecursiveHarmonic.positive hR hL n).1 y
  have hs := (RecursiveHarmonic.natural_original_hasSum R hR hL hN n d hd z).div_const
    (RecursiveHarmonic.original R hL n x)
  have hn (y : Chamber R.lattice (n+1)) : 0 ≤
      kmDet R false d z y * RecursiveHarmonic.original R hL n y /
        RecursiveHarmonic.original R hL n x :=
    div_nonneg (mul_nonneg (NaturalLinkIntertwining.kmDet_nonneg R hR hL false (n+1) d hd z y)
      (hp y).le) (hp x).le
  have hsum : (∑' y : Chamber R.lattice (n+1), ENNReal.ofReal
      (kmDet R false d z y * RecursiveHarmonic.original R hL n y /
        RecursiveHarmonic.original R hL n x)) = ENNReal.ofReal
      (RecursiveHarmonic.original R hL n z / RecursiveHarmonic.original R hL n x) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable,hs.tsum_eq]
  rw [law_apply_eq_tsum R hL n T x _ (measurableSet_cylinder hL times a)]
  simp_rw [cadlag_cylinder_endpoint_bridge R hR hL hN x times hmono a T hT]
  calc
    _ = cadlagLaw R (UnboundedKilledPaths.chamberNaturals x) (cylinder hL times a) *
        ∑' y : Chamber R.lattice (n+1), ENNReal.ofReal
          (kmDet R false d z y * RecursiveHarmonic.original R hL n y /
            RecursiveHarmonic.original R hL n x) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      rw [mul_left_comm]
      congr 1
      rw [← ENNReal.ofReal_mul (div_nonneg (hp y).le (hp x).le)]
      congr 1
      dsimp [d,z]
      ring
    _ = _ := by
      rw [hsum]
      have hbase : cadlagLaw R (UnboundedKilledPaths.chamberNaturals x) (cylinder hL times a) =
          ENNReal.ofReal (DetStructures.fdd (kmDet R false) (DetStructures.delta x)
            (fun j => (times j : ℝ)) a) := by
        unfold cylinder
        rw [NaturalKilledMarkov.cadlagLaw_fdd_live hR hL hN x times hmono a,
          DetStructures.Path.fdd_delta]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ =>
          NaturalLinkIntertwining.kmDet_nonneg R hR hL false (n+1)
            ((times j.succ : ℝ)-times j.castSucc)
            (sub_nonneg.mpr (by exact_mod_cast hmono j.castSucc_le_succ)) _ _)]
        exact (ENNReal.ofReal_mul (NaturalLinkIntertwining.kmDet_nonneg R hR hL false
          (n+1) (times 0) (times 0).2 x (a 0))).symm
      rw [hbase]
      have hscale := fdd_scale_delta (kmDet R false) (RecursiveHarmonic.original R hL n)
        (fun y => (hp y).ne') x (fun j => (times j : ℝ)) a
      change _ = ENNReal.ofReal (DetStructures.fdd
        (fun t => DoobTransform.scale (kmDet R false t) (RecursiveHarmonic.original R hL n)
          (RecursiveHarmonic.original R hL n)) _ _ _)
      rw [hscale,mul_comm,← ENNReal.ofReal_mul (div_nonneg (hp z).le (hp x).le)]
      congr 1
      dsimp [z]
      ring

/-- Exact consistency on every finite live cylinder below both horizons. -/
theorem law_cylinder_consistent (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice (n+1)) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice (n+1)) (S T : ℝ≥0)
    (hS : times (Fin.last m) ≤ S) (hT : times (Fin.last m) ≤ T) :
    law R hL n S x (cylinder hL times a) = law R hL n T x (cylinder hL times a) :=
  (law_fdd_live R hR hL hN x times hmono a S hS).trans
    (law_fdd_live R hR hL hN x times hmono a T hT).symm

/-- Endpoint cemetery mass vanishes at every observation inside the
closed horizon, as a consequence of the single all-time survival event. -/
theorem law_eval_none_of_le (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (T : ℝ≥0) (x : Chamber R.lattice (n+1)) (u : ℝ)
    (hu : 0 ≤ u) (huT : u ≤ T) :
    law R hL n T x {f | PathSpace.eval u f = none} = 0 := by
  have h := (ae_horizonLive R hL n T T.2 x).mono (fun _ hf => hf u hu huT)
  simpa only [not_not] using (ae_iff.mp h)

/-- Full finite-vector distribution consistency, including all cemetery
assignments and arbitrary, unordered choices of observation times. -/
theorem law_finite_eval_consistent (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (S T : ℝ≥0) (hST : S ≤ T)
    (I : Finset (Set.Icc (0 : ℝ) (S : ℝ))) :
    (law R hL n S x).map (fun f => fun i : I => PathSpace.eval i.val.val f) =
      (law R hL n T x).map (fun f => fun i : I => PathSpace.eval i.val.val f) := by
  have hm : Measurable (fun (f : Sample n) (i : I) => PathSpace.eval i.val.val f) :=
    Measurable.of_eval (fun i => PathSpace.measurable_eval _)
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hm (measurableSet_singleton v),
    Measure.map_apply hm (measurableSet_singleton v)]
  by_cases hI : I = ∅
  · subst I
    have he : (fun f => fun i : (∅ : Finset (Set.Icc (0 : ℝ) (S : ℝ))) => PathSpace.eval i.val.val f) ⁻¹' {v} =
        (univ : Set (Sample n)) := by
      ext f
      simp only [mem_preimage,mem_singleton_iff,mem_univ,iff_true]
      funext i
      exact False.elim (Finset.notMem_empty i.val i.property)
    rw [he,law_univ R hR hL hN n S S.2 x,law_univ R hR hL hN n T T.2 x]
  · by_cases hv : ∀ i : I, v i ≠ none
    · have hex (i : I) : ∃ a : Chamber R.lattice (n+1), v i = some (chamberLive hL a) := by
        cases he : v i with
        | none => exact False.elim (hv i he)
        | some z => exact ⟨liveChamber hL z, by simp only [chamberLive_liveChamber]⟩
      choose a ha using hex
      obtain ⟨m,hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI))
      let e : Fin (m+1) ≃o I := I.orderIsoOfFin hcard
      let times : Fin (m+1) → ℝ≥0 := fun j => ⟨(e j).val.val,(e j).val.property.1⟩
      have hmono : Monotone times := fun i j hij => e.monotone hij
      have hS : times (Fin.last m) ≤ S := (e (Fin.last m)).val.property.2
      have hT : times (Fin.last m) ≤ T := hS.trans hST
      have he : (fun f => fun i : I => PathSpace.eval i.val.val f) ⁻¹' {v} =
          cylinder hL times (a ∘ e) := by
        ext f
        change (fun i : I => PathSpace.eval i.val.val f) = v ↔
          ∀ j : Fin (m+1), PathSpace.eval (times j) f = some (chamberLive hL (a (e j)))
        constructor
        · intro hf j
          exact (congrFun hf (e j)).trans (ha (e j))
        · intro hf
          funext i
          obtain ⟨j,rfl⟩ := e.surjective i
          exact (hf j).trans (ha (e j)).symm
      rw [he]
      exact law_cylinder_consistent R hR hL hN x times hmono (a ∘ e) S T hS hT
    · obtain ⟨i,hi⟩ := not_forall.mp hv
      have hi : v i = none := not_not.mp hi
      have hsub : (fun f => fun i : I => PathSpace.eval i.val.val f) ⁻¹' {v} ⊆
          {f : Sample n | PathSpace.eval i.val.val f = none} := by
        intro f hf
        exact (congrFun hf i).trans hi
      have hzeroS := law_eval_none_of_le R hL n S x i.val.val i.val.property.1 i.val.property.2
      have hzeroT := law_eval_none_of_le R hL n T x i.val.val i.val.property.1
        (i.val.property.2.trans (by exact_mod_cast hST))
      exact (measure_mono_null hsub hzeroS).trans (measure_mono_null hsub hzeroT).symm

/-- Literal restriction to the complete closed interval, retaining the
inherited evaluation sigma algebra. -/
def restrictPath (n : ℕ) (S : ℝ≥0) (f : Sample n)
    (t : Set.Icc (0 : ℝ) (S : ℝ)) : NaturalKilledProcess.State (n+1) :=
  PathSpace.eval t.val f

theorem restrictPath_measurable (n : ℕ) (S : ℝ≥0) : Measurable (restrictPath n S) :=
  Measurable.of_eval (fun t => PathSpace.measurable_eval t.val)

/-- Actual measure consistency on the entire closed initial path segment,
not merely equality of the one-time distributions. -/
theorem law_restriction_consistent (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (S T : ℝ≥0) (hST : S ≤ T) :
    (law R hL n S x).map (restrictPath n S) =
      (law R hL n T x).map (restrictPath n S) := by
  let μ := (law R hL n S x).map (restrictPath n S)
  let ν := (law R hL n T x).map (restrictPath n S)
  let : IsProbabilityMeasure (law R hL n S x) := law_probability R hR hL hN n S S.2 x
  let : IsProbabilityMeasure (law R hL n T x) := law_probability R hR hL hN n T T.2 x
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (restrictPath_measurable n S).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (restrictPath_measurable n S).aemeasurable).mpr inferInstance
  have hfinite (I : Finset (Set.Icc (0 : ℝ) (S : ℝ))) : μ.map I.restrict = ν.map I.restrict := by
    dsimp [μ,ν]
    rw [Measure.map_map (Finset.measurable_restrict _) (restrictPath_measurable n S),
      Measure.map_map (Finset.measurable_restrict _) (restrictPath_measurable n S)]
    exact law_finite_eval_consistent R hR hL hN n x S T hST I
  change μ = ν
  apply ext_of_generate_finite (measurableCylinders (fun _ : Set.Icc (0 : ℝ) (S : ℝ) =>
    NaturalKilledProcess.State (n+1))) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hA
    rw [MeasureTheory.cylinder,← Measure.map_apply (Finset.measurable_restrict _) hB,
      ← Measure.map_apply (Finset.measurable_restrict _) hB,hfinite]
  · exact measure_univ.trans measure_univ.symm

#print axioms law_restriction_consistent
#print axioms law_fdd_live
#print axioms law_cylinder_consistent
end KM.NaturalDoobHorizon
