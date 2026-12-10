module

public import InhomogeneousModels.ContinuousRows
public import InhomogeneousModels.ContinuousArrayClock
public import DetStructures.DeterminantalDensity
public import DetStructures.Multilevel.SemigroupIntertwining
public import DetStructures.PackedDeterminantalLaw

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

theorem detRow_toDetState {N : ℕ} (z : Array N) (n : Fin N) :
    DetStructures.row (toDetState z.val) n.val = z.val n := by
  funext i
  exact toDetState_entry z.val n.isLt i.isLt

theorem detLink_product_eq_gibbsWeight (a : Rates) {N : ℕ} (z : Array (N + 1)) :
    ((∏ k ∈ Finset.range N, DetStructures.link a.toDetEnvironment
      (DetStructures.row (toDetState z.val) (k + 1))
      (DetStructures.row (toDetState z.val) k) : ℝ) : ℂ) = gibbsWeight a z := by
  rw [← Fin.prod_univ_eq_prod_range (fun k => DetStructures.link a.toDetEnvironment
    (DetStructures.row (toDetState z.val) (k + 1))
    (DetStructures.row (toDetState z.val) k)) N]
  push_cast
  unfold gibbsWeight
  apply Finset.prod_congr rfl
  intro n _
  have hl := detRow_toDetState z n.castSucc
  change DetStructures.row (toDetState z.val) n.val = z.val n.castSucc at hl
  have hu := detRow_toDetState z n.succ
  change DetStructures.row (toDetState z.val) (n.val + 1) = z.val n.succ at hu
  rw [hl,hu]
  exact (phiDet_eq_weightedLink a
    ⟨z.val n.castSucc,z.property.1 n.castSucc⟩ ⟨z.val n.succ,z.property.1 n.succ⟩).symm

/-- The actual fixed-top Gibbs fibre is precisely the determinant tower
divided by its positive harmonic normalization. -/
theorem detArrayFibre_eq_hatTower (a : Rates) {N : ℕ} (x : W (N + 1))
    (z : Array (N + 1)) :
    (DetStructures.Multilevel.arrayFibre a.toDetEnvironment N x (toDetState z.val) : ℂ) =
      hatTower a x z / (rowH a (N + 1) x : ℂ) := by
  rw [DetStructures.Multilevel.arrayFibre_eq]
  have had := toDetState_admissible z.property
  have htop := toDetState_top z
  have heq : DetStructures.top (toDetState z.val) = x.val ↔ x = topRow z := by
    rw [htop]
    exact Subtype.ext_iff.symm.trans eq_comm
  by_cases hx : x = topRow z
  · rw [ite_eq_left ⟨had,heq.mpr hx⟩]
    rw [DetStructures.DeterminantalDensity.doobLink_product a.toDetEnvironment (toDetState z.val) had N le_rfl]
    have hh : DetStructures.h a.toDetEnvironment (N + 1)
        (DetStructures.row (toDetState z.val) N) = rowH a (N + 1) x := by
      rw [show DetStructures.row (toDetState z.val) N = (topRow z).val from htop,
        detH_eq_rowH,← hx]
    rw [hh]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv]
    rw [detLink_product_eq_gibbsWeight,hatTower,ite_eq_left hx]
    ring
  · rw [ite_eq_right (fun h => hx (heq.mp h.2))]
    simp [hatTower,hx]

/-- Reindex a supported square-storage sum by the legal triangular array. -/
theorem array_hasSum_iff {N : ℕ} {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    {F : DetStructures.State N → V} {v : V}
    (hzero : ∀ q, ¬ DetStructures.Admissible q → F q = 0) :
    HasSum (fun z : Array N => F (toDetState z.val)) v ↔ HasSum F v := by
  apply (toDetState_injective.comp Subtype.val_injective).hasSum_iff
  intro q hq
  apply hzero q
  intro had
  exact hq ⟨⟨fromDetState q,fromDetState_legal had⟩,toDetState_fromDetState had⟩

/-- The determinant tower, normalized by h, is an actual probability fibre. -/
theorem hatTower_normalized_hasSum (a : Rates) {N : ℕ} (x : W (N + 1)) :
    HasSum (fun z : Array (N + 1) => hatTower a x z / (rowH a (N + 1) x : ℂ)) 1 := by
  have hp := DetStructures.Multilevel.arrayFibre_countingProbability a.toDetEnvironment N x
  have hs : HasSum (DetStructures.Multilevel.arrayFibre a.toDetEnvironment N x) 1 :=
    hp.2.2 ▸ hp.2.1.hasSum
  have hlegal := (array_hasSum_iff (fun q hq =>
    DetStructures.Multilevel.arrayFibre_eq_zero_of_not_admissible a.toDetEnvironment N x q hq)).mpr hs
  have hc := Complex.ofRealCLM.hasSum hlegal
  simpa only [Complex.ofRealCLM_apply,detArrayFibre_eq_hatTower,Complex.ofReal_one] using hc

theorem hatTower_normalized_re_nonneg (a : Rates) {N : ℕ} (x : W (N + 1))
    (z : Array (N + 1)) : 0 ≤ (hatTower a x z / (rowH a (N + 1) x : ℂ)).re := by
  rw [← detArrayFibre_eq_hatTower]
  exact (DetStructures.Multilevel.arrayFibre_countingProbability a.toDetEnvironment N x).1 _

private theorem detTopChamber_toDetState {N : ℕ} (z : Array (N + 1)) :
    DetStructures.Multilevel.topChamber (toDetState z.val) = topRow z := by
  apply Subtype.ext
  rw [DetStructures.Multilevel.topChamber_val _ (toDetState_admissible z.property),toDetState_top]

                                                                           
                                                          
theorem continuous_gibbs_fibre_hasSum {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) {N : ℕ}
    (x : W (N + 1)) (z : Array (N + 1)) :
    HasSum (fun q : Array (N + 1) =>
      (hatTower a x q / (rowH a (N + 1) x : ℂ)) * (arrayBirth a t q z : ℂ))
      (rowHKernel a C (birthSymbol t) x (topRow z) *
        (gibbsWeight a z / (rowH a (N + 1) (topRow z) : ℂ))) := by
  have hs := DetStructures.Multilevel.arrayFibre_pushBlock_hasSum a.toDetEnvironment N t t.property x
    (toDetState z.val)
  have hz (q : DetStructures.State (N + 1)) (hq : ¬ DetStructures.Admissible q) :
      DetStructures.Multilevel.arrayFibre a.toDetEnvironment N x q *
        DetStructures.pushBlock a.toDetEnvironment (N + 1) t q (toDetState z.val) = 0 := by
    rw [DetStructures.Multilevel.arrayFibre_eq_zero_of_not_admissible _ _ _ _ hq,zero_mul]
  have hlegal := (array_hasSum_iff hz).mpr hs
  have hc := Complex.ofRealCLM.hasSum hlegal
  rw [DetStructures.Multilevel.gibbs_eq_fibre_density,detTopChamber_toDetState z] at hc
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,
    detArrayFibre_eq_hatTower,← arrayBirth_eq_pushBlock,
    show DetStructures.doobKM a.toDetEnvironment (N + 1) t x.val (topRow z).val =
      DetStructures.chamberKM a.toDetEnvironment (N + 1) t x (topRow z) from rfl,
    detChamberKM_eq_rowHKernel hR hC t x (topRow z),hatTower] at hc
  exact hc

/-- The packed continuous terminal Gibbs law (83), with its explicit
normalization and every virtual-row determinant retained. -/
theorem continuous_packed_terminal_gibbs {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) {N : ℕ}
    (z : Array (N + 1)) :
    (arrayBirth a t (packed (N + 1)) z : ℂ) =
      rowMinor a C (birthSymbol t) (packedRow (N + 1)) (topRow z) /
        (rowH a (N + 1) (packedRow (N + 1)) : ℂ) * gibbsWeight a z := by
  rw [arrayBirth_eq_pushBlock,toDetState_packed,
    DetStructures.pushBlock_packed_eq_packedGibbs a.toDetEnvironment N t t.property,
    DetStructures.DeterminantalDensity.packedGibbs_raw a.toDetEnvironment N t
      (toDetState z.val) (toDetState_admissible z.property)]
  rw [show DetStructures.top (toDetState z.val) = (topRow z).val from toDetState_top z]
  have hpack : DetStructures.packedChamber (N + 1) = packedRow (N + 1) := rfl
  rw [hpack,detH_eq_rowH]
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  rw [detKarlinMcGregor_eq_rowMinor hR hC t,detLink_product_eq_gibbsWeight]

theorem packedTerminalMass_nil (a : Rates) (t : ℝ) {N : ℕ} (z : Array N) :
    packedTerminalMass a [] [] t z = arrayBirth a t (packed N) z := by
  unfold packedTerminalMass
  simp only [List.map_nil,List.nil_append,arraySteps,compose]
  rw [tsum_eq_single (packed N)]
  · simp [delta]
  · intro q hq
    simp [delta,Ne.symm hq]

                                                                  
                                                            
theorem packedTerminalMass_nil_eq_gibbs {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) {N : ℕ}
    (z : Array (N + 1)) :
    (packedTerminalMass a [] [] t z : ℂ) =
      rowMinor a C (birthSymbol t) (packedRow (N + 1)) (topRow z) /
        (rowH a (N + 1) (packedRow (N + 1)) : ℂ) * gibbsWeight a z := by
  rw [packedTerminalMass_nil]
  exact continuous_packed_terminal_gibbs hR hC t z

end InhomogeneousModels
