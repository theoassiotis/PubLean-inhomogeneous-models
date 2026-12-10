module

public import InhomogeneousModels.AztecGeometryRenewal
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Deterministic size-two enumeration on the explicit Aztec graph.
The finite classifier uses ordinary kernel-checked `decide`, not a
native-computation axiom. No shuffling or Propp theorem is an input. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecGeometry.SizeTwo

def vCode : Vertical 2 ≃ Fin 6 := finProdFinEquiv
def hCode : Horizontal 2 ≃ Fin 6 := finProdFinEquiv

def Adjacent (i j : Fin 6) : Prop :=
  let v := vCode.symm i
  let h := hCode.symm j
  (v.1.val = h.1.val ∨ v.1.val = h.1.val+1) ∧
    (h.2.val = v.2.val ∨ h.2.val = v.2.val+1)

instance (i j : Fin 6) : Decidable (Adjacent i j) := by unfold Adjacent; infer_instance

theorem adjacent_iff_edge : ∀ i j : Fin 6,
    Adjacent i j ↔ ∃ e : Edge 2, vCode (left e) = i ∧ hCode (right e) = j := by
  decide

def Legal (p : Fin 6 → Fin 6) : Prop := Function.Injective p ∧ ∀ i, Adjacent i (p i)
instance (p : Fin 6 → Fin 6) : Decidable (Legal p) := by unfold Legal; infer_instance

def eight : Finset (Fin 6 → Fin 6) :=
  {![0,1,3,2,4,5], ![0,1,4,2,3,5], ![0,2,1,4,3,5], ![0,2,1,5,3,4],
   ![0,2,3,1,4,5], ![0,2,4,1,3,5], ![1,2,0,4,3,5], ![1,2,0,5,3,4]}

theorem allowed0 : ∀ j : Fin 6, Adjacent 0 j ↔ j=0 ∨ j=1 := by decide
theorem allowed1 : ∀ j : Fin 6, Adjacent 1 j ↔ j=1 ∨ j=2 := by decide
theorem allowed2 : ∀ j : Fin 6, Adjacent 2 j ↔ j=0 ∨ j=1 ∨ j=3 ∨ j=4 := by decide
theorem allowed3 : ∀ j : Fin 6, Adjacent 3 j ↔ j=1 ∨ j=2 ∨ j=4 ∨ j=5 := by decide
theorem allowed4 : ∀ j : Fin 6, Adjacent 4 j ↔ j=3 ∨ j=4 := by decide
theorem allowed5 : ∀ j : Fin 6, Adjacent 5 j ↔ j=4 ∨ j=5 := by decide

set_option maxHeartbeats 2000000 in
/-- Exhaustive classification of every neighboring bijective matching. -/
theorem legal_iff_eight : ∀ p : Fin 6 → Fin 6, Legal p ↔ p ∈ eight := by
  intro p
  constructor
  · intro hp
    have h0 := (allowed0 (p 0)).mp (hp.2 0)
    have h1 := (allowed1 (p 1)).mp (hp.2 1)
    have h2 := (allowed2 (p 2)).mp (hp.2 2)
    have h3 := (allowed3 (p 3)).mp (hp.2 3)
    have h4 := (allowed4 (p 4)).mp (hp.2 4)
    have h5 := (allowed5 (p 5)).mp (hp.2 5)
    have heta : p = ![p 0,p 1,p 2,p 3,p 4,p 5] := by
      ext i
      fin_cases i <;> rfl
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
      rcases h2 with h2|h2|h2|h2 <;> rcases h3 with h3|h3|h3|h3 <;>
      rcases h4 with h4|h4 <;> rcases h5 with h5|h5
    all_goals
      simp only [h0,h1,h2,h3,h4,h5] at heta
      rw [heta] at hp ⊢
      revert hp
      decide
  · intro hp
    simp only [eight,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem eight_card : eight.card = 8 := by decide

def coverCode (d : DimerCover 2) : Fin 6 → Fin 6 :=
  fun i => hCode (d.val (vCode.symm i))

theorem coverCode_legal (d : DimerCover 2) : Legal (coverCode d) := by
  refine ⟨hCode.injective.comp (d.val.injective.comp vCode.symm.injective),?_⟩
  intro i
  obtain ⟨e,hl,hr⟩ := d.property (vCode.symm i)
  apply (adjacent_iff_edge i _).2
  refine ⟨e,?_,?_⟩
  · rw [hl]; exact vCode.apply_symm_apply i
  · rw [hr]; rfl

theorem coverCode_injective : Function.Injective coverCode := by
  intro d e h
  apply Subtype.ext
  apply Equiv.ext
  intro v
  apply hCode.injective
  have hh := congrFun h (vCode v)
  simpa only [coverCode,Equiv.symm_apply_apply] using hh

def coverFromCode (p : Fin 6 → Fin 6) (hp : Legal p) : DimerCover 2 :=
  let σ : Vertical 2 ≃ Horizontal 2 :=
    vCode.trans ((Equiv.ofBijective p ⟨hp.1,Finite.surjective_of_injective hp.1⟩).trans hCode.symm)
  ⟨σ,by
    intro v
    obtain ⟨e,hl,hr⟩ := (adjacent_iff_edge (vCode v) (p (vCode v))).1 (hp.2 _)
    refine ⟨e,vCode.injective hl,?_⟩
    apply hCode.injective
    simpa only [σ,Equiv.trans_apply,Equiv.ofBijective_apply,Equiv.apply_symm_apply] using hr⟩

theorem coverCode_coverFromCode (p : Fin 6 → Fin 6) (hp : Legal p) :
    coverCode (coverFromCode p hp) = p := by
  funext i
  simp only [coverCode,coverFromCode,Equiv.trans_apply,Equiv.ofBijective_apply,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply]

/-- Every one of the eight coded rows is an actual dimer cover, and every
actual dimer cover occurs exactly once. -/
theorem code_bijective : Function.Bijective
    (fun d : DimerCover 2 => (⟨coverCode d,(legal_iff_eight _).mp (coverCode_legal d)⟩ :
      {p : Fin 6 → Fin 6 // p ∈ eight})) := by
  refine ⟨fun d e h => coverCode_injective (congrArg Subtype.val h),?_⟩
  rintro ⟨p,hp⟩
  refine ⟨coverFromCode p ((legal_iff_eight p).mpr hp),?_⟩
  exact Subtype.ext (coverCode_coverFromCode p _)

theorem dimerCover_card : Fintype.card (DimerCover 2) = 8 := by
  rw [Fintype.card_of_bijective code_bijective,Fintype.card_coe,eight_card]

def testRate (x : ℕ) : ℝ := if x=0 then 1/3 else 2/3
def testWeight : Weighting 2 := separableWeight testRate (fun x => 1-testRate x) 2

theorem testWeight_positive : Positive testWeight := by
  apply separableWeight_positive
  · intro x; unfold testRate; split_ifs <;> norm_num
  · intro x; unfold testRate; split_ifs <;> norm_num

def pairWeight (v : Vertical 2) (h : Horizontal 2) : ℝ :=
  if v.1.val = h.1.val then
    if h.2.val = v.2.val then testRate h.1.val else 1-testRate h.1.val
  else 1

theorem pairWeight_endpoints (e : Edge 2) : pairWeight (left e) (right e) = testWeight e := by
  rcases e with ⟨s,x,j⟩
  cases s <;> fin_cases x <;> fin_cases j <;>
    norm_num [pairWeight,testWeight,separableWeight,left,right,testRate]

def codeWeight (p : Fin 6 → Fin 6) : ℝ :=
  ∏ i : Fin 6, pairWeight (vCode.symm i) (hCode.symm (p i))

theorem coverWeight_eq_codeWeight (d : DimerCover 2) :
    coverWeight testWeight d = codeWeight (coverCode d) := by
  have he (v : Vertical 2) : testWeight (coverEdge d v) = pairWeight v (d.val v) := by
    rw [← pairWeight_endpoints,coverEdge_left,coverEdge_right]
  simp only [coverWeight,he,codeWeight,coverCode,Equiv.symm_apply_apply]
  exact (Equiv.prod_comp vCode.symm (fun v => pairWeight v (d.val v))).symm

/-- The source particle at square (x=1,level=1) is a selected S/E dimer. -/
def JumpEvent (p : Fin 6 → Fin 6) : Prop := p 2=4 ∨ p 4=4
instance (p : Fin 6 → Fin 6) : Decidable (JumpEvent p) := by unfold JumpEvent; infer_instance

def CoverJumpEvent (d : DimerCover 2) : Prop :=
  d.val (left (.south,((1 : Fin 2),(0 : Fin 2)))) =
    right (.south,((1 : Fin 2),(0 : Fin 2))) ∨
  d.val (left (.east,((1 : Fin 2),(0 : Fin 2)))) =
    right (.east,((1 : Fin 2),(0 : Fin 2)))

instance (d : DimerCover 2) : Decidable (CoverJumpEvent d) := by
  unfold CoverJumpEvent
  infer_instance

theorem jumpEvent_coverCode (d : DimerCover 2) :
    JumpEvent (coverCode d) ↔ CoverJumpEvent d := by
  change (hCode (d.val (left (.south,((1 : Fin 2),(0 : Fin 2))))) =
      hCode (right (.south,((1 : Fin 2),(0 : Fin 2)))) ∨
    hCode (d.val (left (.east,((1 : Fin 2),(0 : Fin 2))))) =
      hCode (right (.east,((1 : Fin 2),(0 : Fin 2))))) ↔ _
  exact or_congr hCode.injective.eq_iff hCode.injective.eq_iff

theorem sum_eight (f : (Fin 6 → Fin 6) → ℝ) :
    (∑ p ∈ eight, f p) =
      f ![0,1,3,2,4,5] + (f ![0,1,4,2,3,5] + (f ![0,2,1,4,3,5] +
      (f ![0,2,1,5,3,4] + (f ![0,2,3,1,4,5] + (f ![0,2,4,1,3,5] +
      (f ![1,2,0,4,3,5] + f ![1,2,0,5,3,4])))))) := by
  unfold eight
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]

set_option maxHeartbeats 1000000 in
private theorem codeWeight_eight_values :
    codeWeight ![0,1,3,2,4,5] = 2/27 ∧
    codeWeight ![0,1,4,2,3,5] = 1/27 ∧
    codeWeight ![0,2,1,4,3,5] = 4/27 ∧
    codeWeight ![0,2,1,5,3,4] = 2/27 ∧
    codeWeight ![0,2,3,1,4,5] = 4/27 ∧
    codeWeight ![0,2,4,1,3,5] = 2/27 ∧
    codeWeight ![1,2,0,4,3,5] = 8/27 ∧
    codeWeight ![1,2,0,5,3,4] = 4/27 := by
  norm_num [codeWeight, Fin.prod_univ_succ, pairWeight, vCode, hCode, finProdFinEquiv, testRate]

theorem eight_weight_sum : (∑ p ∈ eight, codeWeight p) = 1 := by
  rw [sum_eight]
  rcases codeWeight_eight_values with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  norm_num [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

set_option maxHeartbeats 1000000 in
theorem eight_jump_weight :
    (∑ p ∈ eight, if JumpEvent p then codeWeight p else 0) = 1/3 := by
  rw [sum_eight]
  rcases codeWeight_eight_values with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  norm_num [JumpEvent, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

theorem partition_testWeight : partition testWeight = 1 := by
  unfold partition
  rw [← eight_weight_sum]
  apply Finset.sum_bij (fun d _ => coverCode d)
  · intro d _; exact (legal_iff_eight _).mp (coverCode_legal d)
  · intro d _ e _ h; exact coverCode_injective h
  · intro p hp
    refine ⟨coverFromCode p ((legal_iff_eight p).mpr hp),Finset.mem_univ _,?_⟩
    exact coverCode_coverFromCode p _
  · intro d _; exact coverWeight_eq_codeWeight d

/-- Direct finite weighted enumeration on the actual matching carrier.
It agrees with a₀=1/3 and uses no renewal or particle-dynamics theorem. -/
theorem normalized_jump_probability :
    (∑ d : DimerCover 2, if CoverJumpEvent d then normalizedMass testWeight d else 0) = 1/3 := by
  classical
  simp only [normalizedMass,partition_testWeight,div_one]
  rw [← eight_jump_weight]
  apply Finset.sum_bij (fun d _ => coverCode d)
  · intro d _; exact (legal_iff_eight _).mp (coverCode_legal d)
  · intro d _ e _ h; exact coverCode_injective h
  · intro p hp
    refine ⟨coverFromCode p ((legal_iff_eight p).mpr hp),Finset.mem_univ _,?_⟩
    exact coverCode_coverFromCode p _
  · intro d _
    simp only [← jumpEvent_coverCode,coverWeight_eq_codeWeight]

end InhomogeneousModels.AztecGeometry.SizeTwo
