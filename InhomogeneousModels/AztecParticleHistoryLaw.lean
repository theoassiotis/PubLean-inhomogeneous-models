module

public import InhomogeneousModels.AztecParticleHistory
public import InhomogeneousModels.BernoulliSpatialMarks

                                                                      
                                                                   
                                                   
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InhomogeneousModels.AztecParticle

def historyQuery {N T : ℕ} (states : Fin (T+1) → Array N) (p : Fin T × Slot N) :
    (ℕ × ℕ) × ℕ :=
  ((p.1.val,p.2.1.val),(states p.1.castSucc).val p.2.1 p.2.2)

theorem historyQuery_injective {N T : ℕ} (states : Fin (T+1) → Array N) :
    Function.Injective (historyQuery states) := by
  rintro ⟨t,n,i⟩ ⟨s,m,j⟩ h
  have ht : t=s := Fin.ext (congrArg (fun p : (ℕ × ℕ) × ℕ => p.1.1) h)
  subst s
  have hn : n=m := Fin.ext (congrArg (fun p : (ℕ × ℕ) × ℕ => p.1.2) h)
  subst m
  have hx : (states t.castSucc).val n i = (states t.castSucc).val n j := congrArg Prod.snd h
  have hi : i=j := ((states t.castSucc).property.1 n).injective hx
  subst j
  rfl

theorem historyMarks_law (a : Rates) (ha : ∀ x, a.atSite x < 1) {N T : ℕ}
    (states : Fin (T+1) → Array N) :
    (markFieldLaw a.atSite).map
      (fun (ω : MarkField) (p : Fin T × Slot N) => ω (historyQuery states p).1 (historyQuery states p).2) =
      Measure.pi (fun p : Fin T × Slot N => siteMarkLaw a.atSite (historyQuery states p).2) := by
  have hpos : ∀ x, 0 < a.atSite x ∧ a.atSite x < 1 := fun x => ⟨a.atSite_pos x,ha x⟩
  let := markFieldLaw_probability a.atSite hpos
  have hi := (markField_cells_independent a.atSite hpos).precomp (historyQuery_injective states)
  have hm := hi.map_fun_eq_pi_map (fun p => (by fun_prop : Measurable
    (fun ω : MarkField => ω (historyQuery states p).1 (historyQuery states p).2)).aemeasurable)
  have he (p : Fin T × Slot N) := markField_cell_law a.atSite hpos (historyQuery states p)
  simp_rw [he] at hm
  exact hm

def historyMarkSet {N T : ℕ} (states : Fin (T+1) → Array N) (p : Fin T × Slot N) :
    Set AztecShuffle.PairDirection :=
  {b | (states p.1.succ).val p.2.1 p.2.2 =
    capAt (lowerRight (states p.1.succ).val p.2)
      (max ((states p.1.castSucc).val p.2.1 p.2.2 + markBit b)
        (lowerLeftFloor (states p.1.succ).val p.2))}

theorem historyConstraint_probability (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) {N T : ℕ} (states : Fin (T+1) → Array N) :
    markFieldLaw a.atSite {ω | HistoryConstraint states ω} =
      ENNReal.ofReal (∏ t : Fin T,
        (DiscreteStep.bernoulli 1).arrayMass a (states t.castSucc) (states t.succ)) := by
  have hpos : ∀ x, 0 < a.atSite x ∧ a.atSite x < 1 := fun x => ⟨a.atSite_pos x,ha x⟩
  let := siteMarkLaw_probability a.atSite hpos
  have he : {ω | HistoryConstraint states ω} =
      (fun (ω : MarkField) (p : Fin T × Slot N) => ω (historyQuery states p).1 (historyQuery states p).2) ⁻¹'
        (Set.univ.pi (historyMarkSet states)) := by
    ext ω
    simp only [HistoryConstraint,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,
      historyMarkSet,Set.mem_ofPred_eq,historyQuery,Prod.forall]
  rw [he,← Measure.map_apply (by fun_prop) (MeasurableSet.pi (Set.to_countable _)
    (fun _ _ => (Set.to_countable _).measurableSet)),historyMarks_law a ha,Measure.pi_pi]
  have hs (p : Fin T × Slot N) : siteMarkLaw a.atSite (historyQuery states p).2
      (historyMarkSet states p) = ENNReal.ofReal
        (bernoulliSlotMass a 1 (states p.1.castSucc).val (states p.1.succ).val p.2) := by
    simpa only [one_mul,historyQuery,historyMarkSet,bernoulliSlotMass_eq_clipped] using
      BernoulliSpatialMarks.site_update_probability a 1 hB
        ((states p.1.castSucc).val p.2.1 p.2.2) (lowerLeftFloor (states p.1.succ).val p.2)
        (lowerRight (states p.1.succ).val p.2) ((states p.1.succ).val p.2.1 p.2.2)
  simp_rw [hs]
  rw [Fintype.prod_prod_type]
  have hprod (t : Fin T) : (∏ q : Slot N, ENNReal.ofReal
      (bernoulliSlotMass a 1 (states t.castSucc).val (states t.succ).val q)) =
      ENNReal.ofReal (∏ q : Slot N, bernoulliSlotMass a 1
        (states t.castSucc).val (states t.succ).val q) :=
    (ENNReal.ofReal_prod_of_nonneg (fun q _ => bernoulliClippedMass_nonneg a hB _ _ _ _)).symm
  simp_rw [hprod]
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · rfl
  · intro t _
    exact Finset.prod_nonneg (fun q _ => bernoulliClippedMass_nonneg a hB _ _ _ _)

/-- Full finite consecutive cylinder law of the actual cover-particle
coupling. This is a joint law in all particles, levels, and sampled times. -/
theorem markedArray_history_probability (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) {N T : ℕ} (states : Fin (T+1) → Array N) :
    markFieldLaw a.atSite {ω | ∀ t, markedArray ω t.val N = states t} =
      if states 0 = packed N then ENNReal.ofReal (∏ t : Fin T,
        (DiscreteStep.bernoulli 1).arrayMass a (states t.castSucc) (states t.succ)) else 0 := by
  have he : {ω | ∀ t, markedArray ω t.val N = states t} =
      if states 0 = packed N then {ω | HistoryConstraint states ω} else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [markedArray_history_iff]
    split_ifs with h <;> simp [h]
  rw [he]
  split_ifs
  · exact historyConstraint_probability a hB ha states
  · exact measure_empty

end InhomogeneousModels.AztecParticle
