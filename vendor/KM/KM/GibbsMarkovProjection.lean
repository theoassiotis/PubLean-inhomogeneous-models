module

public import KM.MultilevelCanonicalGibbs
public import DetStructures.MarkovFunctions

                                                                            
                                                                    
                                                       
                                                                           
                                                                           
                                                                            
                                                                   
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace KM.GibbsMarkovProjection
open GibbsState GibbsTower MultilevelGibbsTransfer

/-- Actual top chamber on admissible original arrays. Invalid storage is
assigned the packed chamber and has zero mass in every conditional fibre. -/
def originalProjection (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+1)) : Chamber E.rates.lattice (n+1) :=
  if ha : Admissible a then
    originalTop E.rates n (originalOfAdmissible E.rates E.halfLine n a ha)
  else GibbsPacked.packedRow E.rates E.halfLine (n+1)

def dualProjection (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+2)) : Chamber E.rates.lattice (n+1) :=
  if ha : Admissible a then
    dualTop E.rates n (dualOfAdmissible E.rates E.halfLine n a ha)
  else GibbsPacked.packedRow E.rates E.halfLine (n+1)

theorem originalProjection_encoded (E : BoundedPaths.Environment) (n : ℕ)
    (p : OriginalTower E.rates n) (ha : Admissible (originalState E.rates E.halfLine n p)) :
    originalProjection E n (originalState E.rates E.halfLine n p) = originalTop E.rates n p := by
  rw [originalProjection, dite_eq_left ha]
  congr 1
  apply originalState_injective E.rates E.halfLine n
  exact originalState_originalOfAdmissible E.rates E.halfLine n _ ha

theorem dualProjection_encoded (E : BoundedPaths.Environment) (n : ℕ)
    (p : DualTower E.rates n) (ha : Admissible (dualState E.rates E.halfLine n p)) :
    dualProjection E n (dualState E.rates E.halfLine n p) = dualTop E.rates n p := by
  rw [dualProjection, dite_eq_left ha]
  congr 1
  apply dualState_injective E.rates E.halfLine n
  exact dualState_dualOfAdmissible E.rates E.halfLine n _ ha

theorem originalConditional_support (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n+1)) (a : State (2*n+1))
    (hx : originalProjection E n a ≠ x) : originalConditional E n x a = 0 := by
  by_cases ha : Admissible a
  · let p := originalOfAdmissible E.rates E.halfLine n a ha
    have hp := originalState_originalOfAdmissible E.rates E.halfLine n a ha
    have htop : x ≠ originalTop E.rates n p := by
      simpa only [originalProjection, dite_eq_left ha, p, ne_comm] using hx
    rw [← hp, originalConditional_apply, ite_eq_right htop]
  · exact originalConditional_zero_of_not_admissible E n x a ha

theorem dualConditional_support (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n+1)) (a : State (2*n+2))
    (hx : dualProjection E n a ≠ x) : dualConditional E n x a = 0 := by
  by_cases ha : Admissible a
  · let p := dualOfAdmissible E.rates E.halfLine n a ha
    have hp := dualState_dualOfAdmissible E.rates E.halfLine n a ha
    have htop : x ≠ dualTop E.rates n p := by
      simpa only [dualProjection, dite_eq_left ha, p, ne_comm] using hx
    rw [← hp, dualConditional_apply, ite_eq_right htop]
  · exact dualConditional_zero_of_not_admissible E n x a ha

/-- Stochasticity and fibre support turn the actual ENNReal semigroup
intertwining into the summable endpoint factorisation used by Markov functions. -/
theorem intertwining_hasSum {α β : Type*} (π : α → β) (L : β → α → ℝ)
    (hL : ∀ x, DetStructures.CountingProbability (L x))
    (hsupport : ∀ x a, π a ≠ x → L x a = 0)
    (P : α → α → ℝ) (Q : β → β → ℝ)
    (hP : ∀ a, DetStructures.CountingProbability (P a))
    (hQ : ∀ x, DetStructures.CountingProbability (Q x))
    (hinter : DiscreteDuality.Extended.comp (fun x y => ENNReal.ofReal (Q x y))
      (fun x a => ENNReal.ofReal (L x a)) =
      DiscreteDuality.Extended.comp (fun x a => ENNReal.ofReal (L x a))
        (fun a b => ENNReal.ofReal (P a b))) (x : β) (b : α) :
    HasSum (fun a => L x a * P a b) (Q x (π b) * L (π b) b) := by
  have hs := DiscreteDuality.weighted_summable (hL x)
    (fun a => (hP a).1 b) (fun a => DetStructures.countingProbability_le_one (hP a) b)
  have h := congrFun (congrFun hinter x) b
  unfold DiscreteDuality.Extended.comp at h
  rw [← DiscreteDuality.ofReal_weighted_tsum (hQ x) (fun y => (hL y).1 b)
      (fun y => DetStructures.countingProbability_le_one (hL y) b),
    ← DiscreteDuality.ofReal_weighted_tsum (hL x) (fun a => (hP a).1 b)
      (fun a => DetStructures.countingProbability_le_one (hP a) b)] at h
  have he := (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun y => mul_nonneg ((hQ x).1 y) ((hL y).1 b)))
    (tsum_nonneg (fun a => mul_nonneg ((hL x).1 a) ((hP a).1 b)))).mp h
  rw [DetStructures.MarkovFunctions.linked_density π L hsupport (Q x) b] at he
  exact he.symm ▸ hs.hasSum

theorem original_intertwining_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n+1)) (b : State (2*n+1)) :
    HasSum (fun a => originalConditional E n x a * BoundedAlternating.kernel E (2*n+1) t a b)
      (DoobPaths.doobKernel E false n t x (originalProjection E n b) *
        originalConditional E n (originalProjection E n b) b) := by
  apply intertwining_hasSum (originalProjection E n) (originalConditional E n)
    (originalConditional_probability E n) (originalConditional_support E n)
    (BoundedAlternating.kernel E (2*n+1) t) (DoobPaths.doobKernel E false n t)
    (fun a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
      (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
    (fun a => ⟨(DoobTransform.original_stochasticSemigroup E n).1 t ht a,
      (DoobTransform.original_stochasticSemigroup E n).2.1 t ht a⟩)
  exact original_kernel_intertwining E n t ht

theorem dual_intertwining_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n+1)) (b : State (2*n+2)) :
    HasSum (fun a => dualConditional E n x a * BoundedAlternating.kernel E (2*n+2) t a b)
      (DoobPaths.doobKernel E true n t x (dualProjection E n b) *
        dualConditional E n (dualProjection E n b) b) := by
  apply intertwining_hasSum (dualProjection E n) (dualConditional E n)
    (dualConditional_probability E n) (dualConditional_support E n)
    (BoundedAlternating.kernel E (2*n+2) t) (DoobPaths.doobKernel E true n t)
    (fun a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
      (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
    (fun a => ⟨(DoobTransform.dual_stochasticSemigroup E n).1 t ht a,
      (DoobTransform.dual_stochasticSemigroup E n).2.1 t ht a⟩)
  exact dual_kernel_intertwining E n t ht

theorem originalStateLaw_density (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) (a : State (2*n+1)) :
    (originalStateLaw E.positive E.halfLine n top a).toReal =
      (top (originalProjection E n a)).toReal * originalConditional E n (originalProjection E n a) a := by
  by_cases ha : Admissible a
  · let p := originalOfAdmissible E.rates E.halfLine n a ha
    have hp := originalState_originalOfAdmissible E.rates E.halfLine n a ha
    rw [← hp, originalProjection_encoded E n p (by rwa [hp]), originalConditional,
      originalStateLaw_apply, originalStateLaw_apply]
    simp [PMF.pure_apply, ENNReal.toReal_mul, p]
  · have hz : originalStateLaw E.positive E.halfLine n top a = 0 := by
      apply (PMF.apply_eq_zero_iff _ _).mpr
      exact fun h => ha (originalStateLaw_support_admissible E.positive E.halfLine n top a h)
    rw [hz, originalConditional_zero_of_not_admissible E n _ a ha]
    simp

theorem dualStateLaw_density (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) (a : State (2*n+2)) :
    (dualStateLaw E.positive E.halfLine n top a).toReal =
      (top (dualProjection E n a)).toReal * dualConditional E n (dualProjection E n a) a := by
  by_cases ha : Admissible a
  · let p := dualOfAdmissible E.rates E.halfLine n a ha
    have hp := dualState_dualOfAdmissible E.rates E.halfLine n a ha
    rw [← hp, dualProjection_encoded E n p (by rwa [hp]), dualConditional,
      dualStateLaw_apply, dualStateLaw_apply]
    simp [PMF.pure_apply, ENNReal.toReal_mul, p]
  · have hz : dualStateLaw E.positive E.halfLine n top a = 0 := by
      apply (PMF.apply_eq_zero_iff _ _).mpr
      exact fun h => ha (dualStateLaw_support_admissible E.positive E.halfLine n top a h)
    rw [hz, dualConditional_zero_of_not_admissible E n _ a ha]
    simp

/-- Full projected FDDs from any actual original Gibbs initial PMF, as a
HasSum identity with all first-time and increment summability supplied. -/
theorem original_fdd_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) (m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    HasSum (fun a : Fin (m+1) → State (2*n+1) =>
      if (fun j => originalProjection E n (a j)) = x then
        DetStructures.fdd (BoundedAlternating.kernel E (2*n+1))
          (fun b => (originalStateLaw E.positive E.halfLine n top b).toReal)
          (fun j => (times j : ℝ)) a else 0)
      (DetStructures.fdd (DoobPaths.doobKernel E false n) (fun y => (top y).toReal)
        (fun j => (times j : ℝ)) x) := by
  have h := DetStructures.MarkovFunctions.fdd_projection_hasSum
    (originalProjection E n) (originalConditional E n) (originalConditional_probability E n)
    (originalConditional_support E n) (BoundedAlternating.kernel E (2*n+1))
    (DoobPaths.doobKernel E false n)
    (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
      (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
    (original_intertwining_hasSum E n)
    (μ := fun y => (top y).toReal)
    ⟨fun _ => ENNReal.toReal_nonneg, (pmf_real_hasSum top).summable,
      (pmf_real_hasSum top).tsum_eq⟩ m (fun j => (times j : ℝ))
    (fun j => (times j).coe_nonneg) (fun i j hij => hmono hij) x
  simpa only [← originalStateLaw_density] using h

theorem dual_fdd_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) (m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    HasSum (fun a : Fin (m+1) → State (2*n+2) =>
      if (fun j => dualProjection E n (a j)) = x then
        DetStructures.fdd (BoundedAlternating.kernel E (2*n+2))
          (fun b => (dualStateLaw E.positive E.halfLine n top b).toReal)
          (fun j => (times j : ℝ)) a else 0)
      (DetStructures.fdd (DoobPaths.doobKernel E true n) (fun y => (top y).toReal)
        (fun j => (times j : ℝ)) x) := by
  have h := DetStructures.MarkovFunctions.fdd_projection_hasSum
    (dualProjection E n) (dualConditional E n) (dualConditional_probability E n)
    (dualConditional_support E n) (BoundedAlternating.kernel E (2*n+2))
    (DoobPaths.doobKernel E true n)
    (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
      (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
    (dual_intertwining_hasSum E n)
    (μ := fun y => (top y).toReal)
    ⟨fun _ => ENNReal.toReal_nonneg, (pmf_real_hasSum top).summable,
      (pmf_real_hasSum top).tsum_eq⟩ m (fun j => (times j : ℝ))
    (fun j => (times j).coe_nonneg) (fun i j hij => hmono hij) x
  simpa only [← dualStateLaw_density] using h

@[simp] theorem pure_real_apply {α : Type*} (x a : α) :
    ((PMF.pure x) a).toReal = DetStructures.delta x a := by
  by_cases h : a = x
  · subst a; simp [PMF.pure_apply, DetStructures.delta]
  · simp [PMF.pure_apply, DetStructures.delta, h, Ne.symm h]

theorem original_packed_fdd_hasSum (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    HasSum (fun a : Fin (m+1) → State (2*n+1) =>
      if (fun j => originalProjection E n (a j)) = x then
        DetStructures.fdd (BoundedAlternating.kernel E (2*n+1))
          (DetStructures.delta (packed (2*n+1))) (fun j => (times j : ℝ)) a else 0)
      (DetStructures.fdd (DoobPaths.doobKernel E false n)
        (DetStructures.delta (GibbsPacked.packedRow E.rates E.halfLine (n+1)))
        (fun j => (times j : ℝ)) x) := by
  have h := original_fdd_hasSum E n
    (PMF.pure (GibbsPacked.packedRow E.rates E.halfLine (n+1))) m times hmono x
  rw [GibbsPacked.originalStateLaw_packed] at h
  simpa only [pure_real_apply] using h

theorem dual_packed_fdd_hasSum (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    HasSum (fun a : Fin (m+1) → State (2*n+2) =>
      if (fun j => dualProjection E n (a j)) = x then
        DetStructures.fdd (BoundedAlternating.kernel E (2*n+2))
          (DetStructures.delta (packed (2*n+2))) (fun j => (times j : ℝ)) a else 0)
      (DetStructures.fdd (DoobPaths.doobKernel E true n)
        (DetStructures.delta (GibbsPacked.packedRow E.rates E.halfLine (n+1)))
        (fun j => (times j : ℝ)) x) := by
  have h := dual_fdd_hasSum E n
    (PMF.pure (GibbsPacked.packedRow E.rates E.halfLine (n+1))) m times hmono x
  rw [GibbsPacked.dualStateLaw_packed] at h
  simpa only [pure_real_apply] using h

/-- Countable projection of a measurable random variable, with the actual
probability mass of every full-state fibre. -/
theorem projected_event_mass {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (μ : Measure Ω) (F : Ω → α)
    (hF : Measurable F) (π : α → β) (x : β) :
    μ {ω | π (F ω) = x} = ∑' a : α, if π a = x then μ {ω | F ω = a} else 0 := by
  let S : α → Set Ω := fun a => if π a = x then {ω | F ω = a} else ∅
  have he : {ω | π (F ω) = x} = ⋃ a, S a := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨F ω, by simp [S, h]⟩
    · rintro ⟨a, ha⟩
      by_cases h : π a = x
      · have hh : F ω = a := by simpa [S, h] using ha
        simpa only [hh] using h
      · simp [S, h] at ha
  have hm : ∀ a, MeasurableSet (S a) := by
    intro a
    dsimp [S]
    split_ifs
    · exact hF (measurableSet_singleton a)
    · exact MeasurableSet.empty
  have hd : Pairwise (fun a b => Disjoint (S a) (S b)) := by
    intro a b hab
    dsimp [S]
    split_ifs <;> try simp
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (ha.symm.trans hb)
  rw [he, measure_iUnion hd hm]
  apply tsum_congr
  intro a
  dsimp [S]
  split_ifs <;> simp

/-- Turn a fully summable projected FDD density into the probability of the
actual projected path event, using the actual full-state event masses. -/
theorem projected_fdd_mass {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (μ : Measure Ω) (F : Ω → α)
    (hF : Measurable F) (π : α → β) (x : β) (w : α → ℝ) (v : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hfull : ∀ a, μ {ω | F ω = a} = ENNReal.ofReal (w a))
    (hproj : HasSum (fun a => if π a = x then w a else 0) v) :
    μ {ω | π (F ω) = x} = ENNReal.ofReal v := by
  rw [projected_event_mass μ F hF π x]
  simp_rw [hfull]
  rw [← hproj.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun a => by split_ifs <;> first | exact hw a | exact le_rfl) hproj.summable]
  apply tsum_congr
  intro a
  split_ifs <;> simp

/-- Actual packed finite-array paths project to the full original Doob
finite-dimensional distribution, including positive first and repeated times. -/
theorem original_pathLaw_fdd (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    BoundedAlternating.pathLaw E (packed (2*n+1))
      {ω | (fun j => originalProjection E n (BoundedAlternating.process (times j) ω)) = x} =
      DoobPaths.pathLaw E false n (GibbsPacked.packedRow E.rates E.halfLine (n+1))
        {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  rw [DoobPaths.pathLaw_fdd E false n _ times hmono x]
  apply projected_fdd_mass
    (BoundedAlternating.pathLaw E (packed (2*n+1)))
    (fun ω j => BoundedAlternating.process (times j) ω)
    (Measurable.of_eval (fun j => BoundedAlternating.process_measurable (times j)))
    (fun a j => originalProjection E n (a j)) x
    (DetStructures.fdd (BoundedAlternating.kernel E (2*n+1))
      (DetStructures.delta (packed (2*n+1))) (fun j => (times j : ℝ))) _
  · exact (DetStructures.MarkovFunctions.fdd_countingProbability _
      (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
        (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
      (DetStructures.delta_countingProbability _) m _ (fun j => (times j).coe_nonneg)
      (fun i j hij => hmono hij)).1
  · exact fun a => BoundedAlternating.pathLaw_fdd E _ times hmono a
  · convert original_packed_fdd_hasSum E n m times hmono x using 1
    funext a
    split_ifs <;> rfl

theorem dual_pathLaw_fdd (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    BoundedAlternating.pathLaw E (packed (2*n+2))
      {ω | (fun j => dualProjection E n (BoundedAlternating.process (times j) ω)) = x} =
      DoobPaths.pathLaw E true n (GibbsPacked.packedRow E.rates E.halfLine (n+1))
        {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  rw [DoobPaths.pathLaw_fdd E true n _ times hmono x]
  apply projected_fdd_mass
    (BoundedAlternating.pathLaw E (packed (2*n+2)))
    (fun ω j => BoundedAlternating.process (times j) ω)
    (Measurable.of_eval (fun j => BoundedAlternating.process_measurable (times j)))
    (fun a j => dualProjection E n (a j)) x
    (DetStructures.fdd (BoundedAlternating.kernel E (2*n+2))
      (DetStructures.delta (packed (2*n+2))) (fun j => (times j : ℝ))) _
  · exact (DetStructures.MarkovFunctions.fdd_countingProbability _
      (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
        (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
      (DetStructures.delta_countingProbability _) m _ (fun j => (times j).coe_nonneg)
      (fun i j hij => hmono hij)).1
  · exact fun a => BoundedAlternating.pathLaw_fdd E _ times hmono a
  · convert dual_packed_fdd_hasSum E n m times hmono x using 1
    funext a
    split_ifs <;> rfl

/-- The total projection agrees with the literal physical top coordinates
on every admissible array, independently of its invalid-storage default. -/
theorem originalProjection_coordinates (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+1)) (ha : Admissible a) (i : Fin (n+1)) :
    (((originalProjection E n a).val i).val.toNat) = originalSquareTop n a i := by
  let p := originalOfAdmissible E.rates E.halfLine n a ha
  have hp := originalState_originalOfAdmissible E.rates E.halfLine n a ha
  rw [← hp, originalProjection_encoded E n p (by rwa [hp])]
  exact ((congrFun (originalState_top E.rates E.halfLine n p) i.val).trans
    (chamberEntry_apply _ i)).symm

theorem dualProjection_coordinates (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+2)) (ha : Admissible a) (i : Fin (n+1)) :
    (((dualProjection E n a).val i).val.toNat) = dualSquareTop n a i := by
  let p := dualOfAdmissible E.rates E.halfLine n a ha
  have hp := dualState_dualOfAdmissible E.rates E.halfLine n a ha
  rw [← hp, dualProjection_encoded E n p (by rwa [hp])]
  exact ((congrFun (dualState_top E.rates E.halfLine n p) i.val).trans
    (chamberEntry_apply _ i)).symm

/-- Full real-time original-level FDDs of the actual infinite packed array
are the FDDs of its constructed recursive-harmonic Doob path law. -/
theorem original_infinite_fdd (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    InfiniteAlternating.processMeasure E
      {ω | (fun j => originalProjection E n
        (restrictArray (2*n+1) (InfiniteArraySpace.eval (times j) ω))) = x} =
      DoobPaths.pathLaw E false n (GibbsPacked.packedRow E.rates E.halfLine (n+1))
        {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  rw [DoobPaths.pathLaw_fdd E false n _ times hmono x]
  apply projected_fdd_mass (InfiniteAlternating.processMeasure E)
    (fun ω j => restrictArray (2*n+1) (InfiniteArraySpace.eval (times j) ω))
    (Measurable.of_eval (fun j => (InfiniteArrayDecode.measurable_restrictArray _).comp
      (InfiniteArraySpace.measurable_eval (times j))))
    (fun a j => originalProjection E n (a j)) x
    (DetStructures.fdd (BoundedAlternating.kernel E (2*n+1))
      (DetStructures.delta (packed (2*n+1))) (fun j => (times j : ℝ))) _
  · exact (DetStructures.MarkovFunctions.fdd_countingProbability _
      (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
        (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
      (DetStructures.delta_countingProbability _) m _ (fun j => (times j).coe_nonneg)
      (fun i j hij => hmono hij)).1
  · exact fun a => InfiniteAlternating.processMeasure_fdd E _ m times hmono a
  · convert original_packed_fdd_hasSum E n m times hmono x using 1
    funext a
    split_ifs <;> rfl

theorem dual_infinite_fdd (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    InfiniteAlternating.processMeasure E
      {ω | (fun j => dualProjection E n
        (restrictArray (2*n+2) (InfiniteArraySpace.eval (times j) ω))) = x} =
      DoobPaths.pathLaw E true n (GibbsPacked.packedRow E.rates E.halfLine (n+1))
        {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  rw [DoobPaths.pathLaw_fdd E true n _ times hmono x]
  apply projected_fdd_mass (InfiniteAlternating.processMeasure E)
    (fun ω j => restrictArray (2*n+2) (InfiniteArraySpace.eval (times j) ω))
    (Measurable.of_eval (fun j => (InfiniteArrayDecode.measurable_restrictArray _).comp
      (InfiniteArraySpace.measurable_eval (times j))))
    (fun a j => dualProjection E n (a j)) x
    (DetStructures.fdd (BoundedAlternating.kernel E (2*n+2))
      (DetStructures.delta (packed (2*n+2))) (fun j => (times j : ℝ))) _
  · exact (DetStructures.MarkovFunctions.fdd_countingProbability _
      (fun t ht a => ⟨(BoundedAlternating.kernel_stochasticSemigroup E _).1 t ht a,
        (BoundedAlternating.kernel_stochasticSemigroup E _).2.1 t ht a⟩)
      (DetStructures.delta_countingProbability _) m _ (fun j => (times j).coe_nonneg)
      (fun i j hij => hmono hij)).1
  · exact fun a => InfiniteAlternating.processMeasure_fdd E _ m times hmono a
  · convert dual_packed_fdd_hasSum E n m times hmono x using 1
    funext a
    split_ifs <;> rfl

theorem chamber_eq_iff_coordinates (E : BoundedPaths.Environment) {k : ℕ}
    (x y : Chamber E.rates.lattice k) :
    x = y ↔ ∀ i, (x.val i).val.toNat = (y.val i).val.toNat := by
  constructor
  · rintro rfl i; rfl
  · intro h
    apply (HalfLineChambers.sourceOrderedEquiv E.rates E.halfLine k).symm.injective
    apply Subtype.ext
    exact funext h

theorem originalProjection_eq_iff (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+1)) (ha : Admissible a) (x : Chamber E.rates.lattice (n+1)) :
    originalProjection E n a = x ↔ ∀ i, originalSquareTop n a i = (x.val i).val.toNat := by
  rw [chamber_eq_iff_coordinates]
  simp_rw [originalProjection_coordinates E n a ha]

theorem dualProjection_eq_iff (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+2)) (ha : Admissible a) (x : Chamber E.rates.lattice (n+1)) :
    dualProjection E n a = x ↔ ∀ i, dualSquareTop n a i = (x.val i).val.toNat := by
  rw [chamber_eq_iff_coordinates]
  simp_rw [dualProjection_coordinates E n a ha]

/-- Source-coordinate formulation: every ordered finite set of real-time
observations of the original row of the actual infinite array has precisely
the constructed original recursive-harmonic Doob path law. -/
theorem original_source_fdd (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    InfiniteAlternating.processMeasure E
      {ω | ∀ j : Fin (m+1), ∀ i : Fin (n+1),
        InfiniteArraySpace.eval (times j) ω (Level.original n).height i.val = ((x j).val i).val.toNat} =
      DoobPaths.pathLaw E false n (GibbsPacked.packedRow E.rates E.halfLine (n+1))
        {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  have he : {ω : InfiniteArraySpace.Space | (fun j => originalProjection E n
        (restrictArray (2*n+1) (InfiniteArraySpace.eval (times j) ω))) = x} =
      {ω | ∀ j : Fin (m+1), ∀ i : Fin (n+1),
        InfiniteArraySpace.eval (times j) ω (Level.original n).height i.val = ((x j).val i).val.toNat} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff]
    apply forall_congr'
    intro j
    rw [originalProjection_eq_iff E n _ (InfiniteArraySpace.eval_admissible ω _ _)]
    apply forall_congr'
    intro i
    have hi : i.val < 2*n+1 := by omega
    simp [originalSquareTop, entry, restrictArray, Level.height, hi, show 2*n < 2*n+1 by omega]
  rw [← he]
  exact original_infinite_fdd E n m times hmono x

theorem dual_source_fdd (E : BoundedPaths.Environment) (n m : ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (x : Fin (m+1) → Chamber E.rates.lattice (n+1)) :
    InfiniteAlternating.processMeasure E
      {ω | ∀ j : Fin (m+1), ∀ i : Fin (n+1),
        InfiniteArraySpace.eval (times j) ω (Level.dual n).height i.val = ((x j).val i).val.toNat} =
      DoobPaths.pathLaw E true n (GibbsPacked.packedRow E.rates E.halfLine (n+1))
        {ω | (fun j => DoobPaths.process (times j) ω) = x} := by
  have he : {ω : InfiniteArraySpace.Space | (fun j => dualProjection E n
        (restrictArray (2*n+2) (InfiniteArraySpace.eval (times j) ω))) = x} =
      {ω | ∀ j : Fin (m+1), ∀ i : Fin (n+1),
        InfiniteArraySpace.eval (times j) ω (Level.dual n).height i.val = ((x j).val i).val.toNat} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff]
    apply forall_congr'
    intro j
    rw [dualProjection_eq_iff E n _ (InfiniteArraySpace.eval_admissible ω _ _)]
    apply forall_congr'
    intro i
    have hi : i.val < 2*n+2 := by omega
    simp [dualSquareTop, entry, restrictArray, Level.height, hi, show 2*n+1 < 2*n+2 by omega]
  rw [← he]
  exact dual_infinite_fdd E n m times hmono x

#print axioms originalConditional_support
#print axioms dualConditional_support
#print axioms original_intertwining_hasSum
#print axioms dual_intertwining_hasSum
#print axioms original_fdd_hasSum
#print axioms dual_fdd_hasSum
#print axioms original_pathLaw_fdd
#print axioms dual_pathLaw_fdd
#print axioms original_infinite_fdd
#print axioms dual_infinite_fdd
#print axioms original_source_fdd
#print axioms dual_source_fdd
end KM.GibbsMarkovProjection
