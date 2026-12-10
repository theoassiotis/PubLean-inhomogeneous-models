module

public import KM.GibbsFiltering
public import KM.Graphical.BlockDoobPathProjectionLaw
public import KM.NaturalAlternatingMarkovFiniteHistory

/-! Filtering over the entire observed upper past of the two actual
Doob path laws. The endpoint version in Section 2 only conditions on a
single observation. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace KM.GibbsFiltering

open DetStructures
open BlockKernels Graphical.BlockDoobProjection
open Graphical.BlockDoobPathHistory
open AdmissibleDoobHorizon (Eigenfunction)

abbrev UpperPast (X : Type*) (T : ℝ≥0) := Set.Iic T → Option X

def observedPast {Ω A X : Type*} (π : A → X) (u : ℝ≥0 → Ω → Option A)
    (T : ℝ≥0) (ω : Ω) : UpperPast X T :=
  fun s => (u s.val ω).map π

def observes {Ω A X : Type*} (π : A → X) (u : ℝ≥0 → Ω → Option A)
    {m : ℕ} (t : Fin m → ℝ≥0) (z : Fin m → X) : Set Ω :=
  {ω | ∀ i, (u (t i) ω).map π = some (z i)}

theorem measurable_observedPast {Ω A X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option A)] [MeasurableSpace (Option X)]
    [Countable (Option A)] [MeasurableSingletonClass (Option A)]
    (π : A → X) (u : ℝ≥0 → Ω → Option A) (hu : ∀ s, Measurable (u s)) (T : ℝ≥0) :
    Measurable (observedPast π u T) :=
  measurable_pi_iff.2 fun s => (measurable_of_countable (Option.map π)).comp (hu s.val)

private theorem finiteEndpoint_mass {Ω A X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)] [Countable A]
    (μ : Measure Ω) (π : A → X) (u : ℝ≥0 → Ω → Option A) (hu : ∀ s, Measurable (u s))
    {m : ℕ} (t : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → X) (b : A)
    (d : (Fin (m+1) → A) → ℝ) (hd : ∀ a, 0 ≤ d a)
    (hμ : ∀ a, μ {ω | ∀ i, u (t i) ω = some (a i)} = ENNReal.ofReal (d a))
    (q : ℝ)
    (hq : HasSum (fun a : Fin (m+1) → A => if (fun i => π (a i)) = z ∧ a (Fin.last m) = b
      then d a else 0) q) :
    μ {ω | ω ∈ observes π u t z ∧ u (t (Fin.last m)) ω = some b} = ENNReal.ofReal q := by
  classical
  let S (a : Fin (m+1) → A) : Set Ω := if (fun i => π (a i)) = z ∧ a (Fin.last m) = b
      then {ω | ∀ i, u (t i) ω = some (a i)} else ∅
  have hS : ∀ a, MeasurableSet (S a) := by
    intro a
    unfold S
    split_ifs
    · have h : {ω | ∀ i, u (t i) ω = some (a i)} =
          ⋂ i, {ω | u (t i) ω = some (a i)} := by
        ext ω
        simp
      rw [h]
      exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (hu _) measurable_const)
    · exact MeasurableSet.empty
  have hdisj : Pairwise (fun a a' => Disjoint (S a) (S a')) := by
    intro a a' hne
    apply Set.disjoint_left.2
    intro ω ha ha'
    by_cases h₁ : (fun i => π (a i)) = z ∧ a (Fin.last m) = b
    · by_cases h₂ : (fun i => π (a' i)) = z ∧ a' (Fin.last m) = b
      · have ha₁ : ∀ i, u (t i) ω = some (a i) := by simpa only [S, ite_eq_left h₁, mem_ofPred_eq] using ha
        have ha₂ : ∀ i, u (t i) ω = some (a' i) := by simpa only [S, ite_eq_left h₂, mem_ofPred_eq] using ha'
        exact hne (funext fun i => Option.some.inj ((ha₁ i).symm.trans (ha₂ i)))
      · simp [S, h₂] at ha'
    · simp [S, h₁] at ha
  have he : {ω | ω ∈ observes π u t z ∧ u (t (Fin.last m)) ω = some b} = ⋃ a, S a := by
    ext ω
    constructor
    · rintro ⟨hupper, hend⟩
      have hsome (i : Fin (m+1)) : ∃ y, u (t i) ω = some y := by
        obtain hi := hupper i
        cases h : u (t i) ω with
        | none => simp [h] at hi
        | some y => exact ⟨y, rfl⟩
      choose a ha using hsome
      have hc : (fun i => π (a i)) = z := by
        funext i
        simpa [ha i] using hupper i
      have hb := Option.some.inj ((ha _).symm.trans hend)
      exact mem_iUnion.2 ⟨a, by simpa [S, hc, hb] using ha⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      by_cases hc : (fun i => π (a i)) = z ∧ a (Fin.last m) = b
      · have hpath : ∀ i, u (t i) ω = some (a i) := by simpa [S, hc] using ha
        exact ⟨fun i => by rw [hpath i, Option.map_some, congrFun hc.1 i], by rw [hpath, hc.2]⟩
      · exfalso
        simp [S, hc] at ha
  rw [he, measure_iUnion hdisj hS]
  have hmass (a : Fin (m+1) → A) : μ (S a) = ENNReal.ofReal
      (if (fun i => π (a i)) = z ∧ a (Fin.last m) = b then d a else 0) := by
    unfold S
    split_ifs
    · exact hμ a
    · simp
  simp_rw [hmass]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun a => by split_ifs <;> first | exact hd a | exact le_rfl) hq.summable, hq.tsum_eq]

section FullPast

variable {Ω A X : Type*} [MeasurableSpace Ω] [MeasurableSpace (Option A)]
  [MeasurableSpace (Option X)] [MeasurableSingletonClass (Option A)]
  [MeasurableSingletonClass (Option X)] [Countable A] [Countable X]

/-- A conditional-link identity on finite observation cylinders containing the
endpoint extends to every measurable event of the closed observed past. -/
theorem full_observed_past_of_cylinders (μ : Measure Ω) [IsFiniteMeasure μ]
    (π : A → X) (u : ℝ≥0 → Ω → Option A) (hu : ∀ s, Measurable (u s))
    (hlive : ∀ᵐ ω ∂μ, ∀ t, u t ω ≠ none) (T : ℝ≥0) (b : A) (l : ℝ≥0∞)
    (hl : l ≠ ⊤)
    (hc : ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → X),
      Monotone times → times (Fin.last m) = T → z (Fin.last m) = π b →
      μ {ω | ω ∈ observes π u times z ∧ u T ω = some b} =
        l * μ (observes π u times z))
    (C : Set (UpperPast X T)) (hC : MeasurableSet C) :
    μ {ω | observedPast π u T ω ∈ C ∧ u T ω = some b} =
      l * μ {ω | observedPast π u T ω ∈ C ∧ (u T ω).map π = some (π b)} := by
  classical
  let p := observedPast π u T
  have hp : Measurable p := measurable_observedPast π u hu T
  let E : Set Ω := {ω | u T ω = some b}
  let E' : Set Ω := {ω | (u T ω).map π = some (π b)}
  let P := (μ.restrict E).map p
  let Q := (μ.restrict E').map p
  have hP (D : Set (UpperPast X T)) (hD : MeasurableSet D) :
      P D = μ {ω | p ω ∈ D ∧ u T ω = some b} := by
    rw [Measure.map_apply hp hD, Measure.restrict_apply (hp hD)]
    rfl
  have hQ (D : Set (UpperPast X T)) (hD : MeasurableSet D) :
      Q D = μ {ω | p ω ∈ D ∧ (u T ω).map π = some (π b)} := by
    rw [Measure.map_apply hp hD, Measure.restrict_apply (hp hD)]
    rfl
  have : IsFiniteMeasure P := by dsimp only [P]; infer_instance
  have : IsFiniteMeasure Q := by dsimp only [Q]; infer_instance
  have : IsFiniteMeasure (l • Q) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hl.lt_top (measure_lt_top Q _)⟩
  suffices heq : P = l • Q by
    rw [← hP C hC, ← hQ C hC, heq, Measure.smul_apply, smul_eq_mul]
  apply IsProjectiveLimit.unique (P := fun I : Finset (Set.Iic T) => (l • Q).map I.restrict)
    ?_ (fun _ => rfl)
  intro I
  apply Measure.ext_of_singleton
  intro v
  let pI : UpperPast X T → (I → Option X) := I.restrict
  have hpI : Measurable pI := Finset.measurable_restrict I
  let D := pI ⁻¹' ({v} : Set (I → Option X))
  have hD : MeasurableSet D := hpI (measurableSet_singleton v)
  change P.map pI {v} = (l • Q).map pI {v}
  rw [Measure.map_apply hpI (measurableSet_singleton v),
    Measure.map_apply hpI (measurableSet_singleton v), Measure.smul_apply, smul_eq_mul,
    hP D hD, hQ D hD]
  by_cases hn : ∃ i, v i = none
  · obtain ⟨i, hi⟩ := hn
    have hz : μ (p ⁻¹' D) = 0 := by
      have hz' : ∀ᵐ ω ∂μ, ω ∉ p ⁻¹' D := by
        filter_upwards [hlive] with ω hω
        intro h
        have e : (u i.val.val ω).map π = none := (congrFun h i).trans hi
        exact hω _ (Option.map_eq_none_iff.mp e)
      have hnul := ae_iff.mp hz'
      change μ {ω | ¬ ¬ ω ∈ p ⁻¹' D} = 0 at hnul
      simpa only [not_not, Set.ofPred_mem_eq] using hnul
    rw [measure_mono_null (fun _ h => h.1) hz, measure_mono_null (fun _ h => h.1) hz, mul_zero]
  · have hnonempty (i : I) : v i ≠ none := fun he => hn ⟨i, he⟩
    let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    let times : Fin I.card → ℝ≥0 := fun j => (e j).val.val
    let z : Fin I.card → X := fun j => (v (e j)).getD (π b)
    have hz (j : Fin I.card) : some (z j) = v (e j) := by
      unfold z
      cases h : v (e j) with
      | none => exact (hnonempty _ h).elim
      | some x => rfl
    let times' : Fin (I.card+1) → ℝ≥0 := Fin.snoc times T
    let z' : Fin (I.card+1) → X := Fin.snoc z (π b)
    have ht : Monotone times := fun _ _ h => e.monotone h
    have ht' : Monotone times' :=
      NaturalAlternatingMarkov.monotone_snoc times T ht (fun j => (e j).val.prop)
    have hCyl (ω : Ω) : ω ∈ observes π u times' z' ↔
        p ω ∈ D ∧ (u T ω).map π = some (π b) := by
      constructor
      · intro hw
        refine ⟨?_, by simpa [times', z'] using hw (Fin.last I.card)⟩
        funext j
        obtain ⟨k, rfl⟩ := e.surjective j
        change (u (times k) ω).map π = v (e k)
        simpa only [times', z', Fin.snoc_castSucc, hz] using hw k.castSucc
      · rintro ⟨hD',hend⟩ i
        refine Fin.lastCases (by simpa [times', z'] using hend) (fun j => ?_) i
        have hv : (u (times j) ω).map π = v (e j) := congrFun hD' (e j)
        simpa only [times', z', Fin.snoc_castSucc, hz] using hv
    have hleft : {ω | p ω ∈ D ∧ u T ω = some b} =
        {ω | ω ∈ observes π u times' z' ∧ u T ω = some b} := by
      ext ω
      rw [mem_ofPred_eq, mem_ofPred_eq, hCyl]
      constructor
      · rintro ⟨h,hb⟩
        exact ⟨⟨h, by rw [hb, Option.map_some]⟩,hb⟩
      · rintro ⟨⟨h,_⟩,hb⟩
        exact ⟨h,hb⟩
    have hright : {ω | p ω ∈ D ∧ (u T ω).map π = some (π b)} =
        observes π u times' z' := by
      ext ω
      exact (hCyl ω).symm
    rw [hleft, hright]
    exact hc I.card times' z' ht' (Fin.snoc_last _ _) (Fin.snoc_last _ _)

end FullPast

section PathLaws

variable {A X : Type*} [TopologicalSpace (Option A)] [MeasurableSpace (Option A)]
  [MeasurableSingletonClass (Option A)] [MeasurableSpace (Option X)]
  [MeasurableSingletonClass (Option X)] [Countable A] [Countable X]

abbrev evaluate (t : ℝ≥0) (f : Segment A) : Option A := PathSpace.eval t f

omit [MeasurableSpace (Option X)] [MeasurableSingletonClass (Option X)] [Countable X] in
private theorem probability_observes_of_projected {B : Type*}
    [TopologicalSpace (Option B)] [MeasurableSpace (Option B)]
    [MeasurableSingletonClass (Option B)] [DiscreteTopology (Option A)]
    (μ : Measure (Segment A)) (π : A → X) (tag : X → B) (htag : Function.Injective tag)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (z : Fin (m+1) → X) :
    μ (observes π evaluate times z) = (μ.map (projectPath (tag ∘ π)))
      (DoobUnitPathChainFiniteHistory.cylinder times (tag ∘ z)) := by
  rw [Measure.map_apply (projectPath_measurable _)
    (DoobUnitPathChainFiniteHistory.measurableSet_cylinder _ _)]
  congr 1
  ext f
  constructor
  · intro h i
    change (evaluate (times i) f).map (tag ∘ π) = some (tag (z i))
    rw [← Option.map_map, h i]
    rfl
  · intro h i
    have hi : (evaluate (times i) f).map (tag ∘ π) = some (tag (z i)) := h i
    rw [← Option.map_map] at hi
    cases he : (evaluate (times i) f).map π with
    | none => simp [he] at hi
    | some x => exact congrArg some (htag (by simpa [he] using hi))

private theorem linked_past_endpoint (μ : Measure (Segment A)) [IsFiniteMeasure μ]
    (p : A → X) (L : X → A → ℝ) (hL : ∀ x, CountingProbability (L x))
    (P : ℝ → A → A → ℝ) (Q : ℝ → X → X → ℝ)
    (hP : StochasticSemigroup P) (hQ : StochasticSemigroup Q)
    (x : X)
    (hfinite : ∀ (m : ℕ) (t : Fin (m+1) → ℝ≥0), Monotone t → ∀ z b,
      HasSum (fun a : Fin (m+1) → A => if (fun i => p (a i)) = z ∧ a (Fin.last m) = b
        then fdd P (L x) (fun i => (t i : ℝ)) a else 0)
      (fdd Q (delta x) (fun i => (t i : ℝ)) z * L (z (Fin.last m)) b))
    (hj : ∀ (m : ℕ) (t : Fin (m+1) → ℝ≥0), Monotone t → ∀ a,
      μ (DoobUnitPathChainFiniteHistory.cylinder t a) =
        ENNReal.ofReal (fdd P (L x) (fun i => (t i : ℝ)) a))
    (htop : ∀ (m : ℕ) (t : Fin (m+1) → ℝ≥0), Monotone t → ∀ z,
      μ (observes p evaluate t z) = ENNReal.ofReal (fdd Q (delta x) (fun i => (t i : ℝ)) z))
    (hlive : ∀ᵐ f ∂μ, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none)
    (T : ℝ≥0) (b : A) (C : Set (UpperPast X T)) (hC : MeasurableSet C) :
    μ {f | observedPast p evaluate T f ∈ C ∧ evaluate T f = some b} =
      ENNReal.ofReal (L (p b) b) *
        μ {f | observedPast p evaluate T f ∈ C ∧ (evaluate T f).map p = some (p b)} := by
  refine full_observed_past_of_cylinders μ p evaluate (fun _ => PathSpace.measurable_eval _)
    (hlive.mono (fun f hf t => hf t t.prop)) T b _ ENNReal.ofReal_ne_top ?_ C hC
  intro m t z ht hT hz
  have ht' : Monotone (fun i => (t i : ℝ)) := fun _ _ h => ht h
  have hnonneg := (MarkovFunctions.fdd_countingProbability P
    (fun s hs a => ⟨hP.1 s hs a, hP.2.1 s hs a⟩) (hL x) m _ (fun i => (t i).prop) ht').1
  have hQnn := (MarkovFunctions.fdd_countingProbability Q
    (fun s hs a => ⟨hQ.1 s hs a, hQ.2.1 s hs a⟩) (delta_countingProbability x) m _
      (fun i => (t i).prop) ht').1 z
  rw [← hT, finiteEndpoint_mass μ p evaluate (fun _ => PathSpace.measurable_eval _) t z b
    _ hnonneg (hj m t ht) _ (hfinite m t ht z b), hz, htop m t ht]
  exact (ENNReal.ofReal_mul (q := L (p b) b) hQnn).trans (mul_comm _ _)

end PathLaws

/-- The chamber, with a cemetery marker, carries the discrete sigma algebra
for recorded row observations. -/
instance chamberObservationMeasurableSpace (L : Lattice) (n : ℕ) :
    MeasurableSpace (Option (Chamber L n)) := ⊤

instance chamberObservationSingleton (L : Lattice) (n : ℕ) :
    MeasurableSingletonClass (Option (Chamber L n)) := ⟨fun _ => trivial⟩

open Graphical.AdmissibleKilledProcess (chamberLive liveChamber)

/-- Full-past Gibbs filtering for the actual upward pair from Proposition 2.15. -/
theorem upward_full_observed_past (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) (T : ℝ≥0) (b : UpState R n)
    (C : Set (UpperPast (Chamber R.lattice (n+1)) T)) (hC : MeasurableSet C) :
    upLinkedPathLaw R hA he x {f | observedPast UpState.x evaluate T f ∈ C ∧
        evaluate T f = some b} =
      ENNReal.ofReal (upLink R h b.x b) * upLinkedPathLaw R hA he x
        {f | observedPast UpState.x evaluate T f ∈ C ∧ (evaluate T f).map UpState.x = some b.x} := by
  refine linked_past_endpoint (upLinkedPathLaw R hA he x) UpState.x (upLink R h)
    (upLink_probability R hA.1 h he.1) (upKernelH R h c) (upTopKernel R h c)
    (upKernelH_stochasticSemigroup R hA he) (upTopKernel_stochasticSemigroup R hA he) x
    ?_ ?_ ?_ (ae_initialMixture _ _ (ae_upPathLaw_live R hA he)) T b C hC
  · intro m t ht z a
    apply HasSum.congr_fun (upward_endpoint_hasSum R hA he x t ht z a)
    intro w
    split_ifs <;> rfl
  · intro m t ht a
    exact initialMixture_fdd _ (upLink_probability R hA.1 h he.1 x) _ _
      (upKernelH_stochasticSemigroup R hA he) (fun a _ => upPathLaw_fdd R hA he a) t ht a
  · intro m t ht z
    have hinj : Function.Injective (@chamberLive R (n+1)) :=
      by
        intro y z heq
        simpa only [Graphical.AdmissibleKilledProcess.liveChamber_chamberLive] using
          congrArg liveChamber heq
    rw [probability_observes_of_projected _ _ chamberLive hinj]
    exact upLinkedPathLaw_projected_fdd R hA he x t ht z

/-- Full-past Gibbs filtering for the actual equal-size pair of Theorem 2.16. -/
theorem equalSize_full_observed_past (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) (T : ℝ≥0) (b : SameState R n)
    (C : Set (UpperPast (Chamber R.lattice n) T)) (hC : MeasurableSet C) :
    sameLinkedPathLaw R hA he x {f | observedPast SameState.x evaluate T f ∈ C ∧
        evaluate T f = some b} =
      ENNReal.ofReal (sameLink R h b.x b) * sameLinkedPathLaw R hA he x
        {f | observedPast SameState.x evaluate T f ∈ C ∧ (evaluate T f).map SameState.x = some b.x} := by
  have : IsProbabilityMeasure (sameLinkedPathLaw R hA he x) :=
    sameLinkedPathLaw_probability R hA he hf x
  refine linked_past_endpoint (sameLinkedPathLaw R hA he x) SameState.x (sameLink R h)
    (sameLink_probability R hA.1 h he.1 hf) (sameKernelH R h c) (sameTopKernel R h c)
    (sameKernelH_stochasticSemigroup R hA he) (sameTopKernel_stochasticSemigroup R hA he hf) x
    ?_ ?_ ?_ (ae_initialMixture _ _ (ae_samePathLaw_live R hA he)) T b C hC
  · intro m t ht z a
    apply HasSum.congr_fun (equalSize_endpoint_hasSum R hA he hf x t ht z a)
    intro w
    split_ifs <;> rfl
  · intro m t ht a
    exact initialMixture_fdd _ (sameLink_probability R hA.1 h he.1 hf x) _ _
      (sameKernelH_stochasticSemigroup R hA he) (fun a _ => samePathLaw_fdd R hA he a) t ht a
  · intro m t ht z
    have hinj : Function.Injective (@chamberLive R n) :=
      by
        intro y z heq
        simpa only [Graphical.AdmissibleKilledProcess.liveChamber_chamberLive] using
          congrArg liveChamber heq
    rw [probability_observes_of_projected _ _ chamberLive hinj]
    exact sameLinkedPathLaw_projected_fdd R hA he hf x t ht z

end KM.GibbsFiltering
