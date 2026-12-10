module
public import DetStructures.DeterminantalDensity.FiniteModel
public import DetStructures.Correlations.Cutoff

/-! Exact finite cutoff and occupancy dictionaries between the actual source
square arrays and the finite increasing-row ensemble. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity.FiniteModel
open Multilevel

theorem arrayDensity_zero_of_not_admissible (E : Environment) (t : ℝ) (N : ℕ)
    (a : State N) (ha : ¬ Admissible a) : arrayDensity E t N a = 0 := by
  cases N with
  | zero =>
    have he : a = packed 0 := Subsingleton.elim _ _
    exact (ha (he ▸ packed_admissible 0)).elim
  | succ n => simp only [arrayDensity, packedGibbs, gibbs, ite_eq_right ha]

/-- The genuine coordinate cutoff is precisely the admissible bounded-array
sum whenever the actual density vanishes away from admissibility. -/
theorem cutoffSum_eq_arraySum {N B : ℕ} (f : State N → ℝ)
    (hf : ∀ a, ¬ Admissible a → f a = 0) :
    CorrelationReduction.cutoffSum f B = ∑ a : ArrayBox N B, f a.val := by
  have hz (a : FiniteBox N B) (ha : a ∉ Set.range (@arrayCoords N B)) : f (unbox a) = 0 := by
    apply hf
    intro had
    apply ha
    let b : ArrayBox N B := ⟨unbox a, had, fun r i => (a r i).isLt⟩
    refine ⟨b, ?_⟩
    ext r i
    rfl
  exact (Fintype.sum_of_injective (@arrayCoords N B) (arrayCoords_injective N B)
    (fun a : ArrayBox N B => f a.val) (fun a => f (unbox a)) hz (fun _ => rfl)).symm

theorem cutoffMass_eq_reduction (E : Environment) (t : ℝ) (N B : ℕ) :
    cutoffMass E t N B = CorrelationReduction.cutoffMass (arrayDensity E t N) B :=
  (cutoffSum_eq_arraySum _ (arrayDensity_zero_of_not_admissible E t N)).symm

theorem cutoffProbability_eq_arraySum (E : Environment) (t : ℝ) (N B : ℕ) (P : State N → Prop) :
    CorrelationReduction.cutoffProbability (arrayDensity E t N) P B =
      (∑ a : ArrayBox N B, if P a.val then arrayDensity E t N a.val else 0) / cutoffMass E t N B := by
  unfold CorrelationReduction.cutoffProbability
  rw [← cutoffMass_eq_reduction]
  congr 1
  apply cutoffSum_eq_arraySum
  intro a ha
  rw [arrayDensity_zero_of_not_admissible E t N a ha]
  simp

/-- Every actual source event has the same normalized cutoff mass on strict
chains and on bounded square arrays, including the off-interlacing zero terms. -/
theorem ensemble_event_eq_cutoffProbability (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (N B : ℕ) (P : State N → Prop) :
    (∑' q : EynardMehta.VirtualChain B N,
      if P (chainState B N q) then ensemble E t R N B q else 0) =
      CorrelationReduction.cutoffProbability (arrayDensity E t N) P B := by
  rw [tsum_fintype, cutoffProbability_eq_arraySum]
  have hz (q : EynardMehta.VirtualChain B N) (hq : q ∉ Set.range (arrayChain B N)) :
      (if P (chainState B N q) then ensemble E t R N B q else 0) = 0 := by
    have hw := weight_eq_zero_of_not_arrayChain E t R N B q hq
    have he : ensemble E t R N B q = weight E t R N B q / (partialGram E t R N B).det := rfl
    rw [he, hw]
    simp
  have hs := Fintype.sum_of_injective (arrayChain B N) (arrayChain_injective B N)
    (fun a : ArrayBox N B => if P a.val then ensemble E t R N B (arrayChain B N a) else 0)
    (fun q => if P (chainState B N q) then ensemble E t R N B q else 0) hz
    (fun a => by rw [chainState_arrayChain])
  rw [← hs]
  simp_rw [ensemble_eq_normalized E t ht R hR, chainState_arrayChain]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

/-- Occupancy of an actual finite level-site in square-array row coordinates. -/
def siteOccupied {N B : ℕ} (a : State N) (s : EynardMehta.LevelSite N B) : Prop :=
  ∃ j : Fin (s.1.val + 1), row a s.1.val j = s.2.val

theorem chainOccupied_cast {B n : ℕ} (q : EynardMehta.VirtualChain B (n + 1))
    (s : EynardMehta.LevelSite n B) :
    (s.1.castSucc, s.2) ∈ EynardMehta.chainOccupied (n + 1) q ↔
      s ∈ EynardMehta.chainOccupied n q.1 := by
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hl | hr
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hl
      have h₁ := Fin.castSucc_injective n (congrArg Prod.fst he)
      have h₂ := congrArg Prod.snd he
      exact Prod.ext h₁ h₂ ▸ hp
    · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hr
      have hh := congrArg Prod.fst he
      exact ((Fin.ne_of_lt (Fin.castSucc_lt_last s.1)) hh.symm).elim
  · intro hs
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)

theorem chainOccupied_last {B n : ℕ} (q : EynardMehta.VirtualChain B (n + 1)) (x : Fin B) :
    (Fin.last n, x) ∈ EynardMehta.chainOccupied (n + 1) q ↔ ∃ j, q.2.val j = x := by
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hl | hr
    · obtain ⟨p, _, he⟩ := Finset.mem_image.mp hl
      have hh := congrArg Prod.fst he
      exact ((Fin.ne_of_lt (Fin.castSucc_lt_last p.1)) hh).elim
    · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hr
      exact ⟨j, congrArg Prod.snd he⟩
  · rintro ⟨j, hj⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext rfl hj⟩)

/-- The chain point process is exactly the actual occupied sites of its square array. -/
theorem chainOccupied_iff_siteOccupied (B N : ℕ) (q : EynardMehta.VirtualChain B N)
    (s : EynardMehta.LevelSite N B) :
    s ∈ EynardMehta.chainOccupied N q ↔ siteOccupied (chainState B N q) s := by
  induction N with
  | zero => exact Fin.elim0 s.1
  | succ n ih =>
    rcases s with ⟨l, x⟩
    induction l using Fin.lastCases with
    | last =>
      rw [chainOccupied_last]
      change (∃ j, q.2.val j = x) ↔ ∃ j : Fin (n + 1), top (chainState B (n + 1) q) j = x.val
      rw [top_chainState]
      simp only [KM.chamberEmbed, KM.natConfig, Fin.ext_iff]
    | cast l =>
      rw [chainOccupied_cast q (l, x), ih q.1 (l, x)]
      change siteOccupied (chainState B n q.1) (l, x) ↔
        ∃ j : Fin (l.val + 1), row (stack (chainState B n q.1) (KM.chamberEmbed q.2).val) l.val j = x.val
      rw [row_stack_of_lt _ _ l.isLt]
      rfl

theorem siteOfPoint_injective {N B : ℕ} (u v : Point) (hu : Inside N B u) (hv : Inside N B v)
    (he : siteOfPoint u hu = siteOfPoint v hv) : u = v := by
  have hl : u.1.val - 1 = v.1.val - 1 := congrArg (fun s : EynardMehta.LevelSite N B => s.1.val) he
  have hx : u.2 = v.2 := congrArg (fun s : EynardMehta.LevelSite N B => s.2.val) he
  apply Prod.ext
  · apply Subtype.ext
    change u.1.val = v.1.val
    have hup : 0 < u.1.val := u.1.property
    have hvp : 0 < v.1.val := v.1.property
    omega
  · exact hx

theorem siteOccupied_point {N B : ℕ} (a : State N) (z : Point) (hz : Inside N B z) :
    siteOccupied a (siteOfPoint z hz) ↔ CorrelationReduction.finiteOccupied a z := by
  have hp : 1 ≤ z.1.val := z.1.property
  change (∃ j : Fin (z.1.val - 1 + 1), entry a (z.1.val - 1) j.val = z.2) ↔
    ∃ j : Fin z.1.val, entry a (z.1.val - 1) j.val = z.2
  rw [Nat.sub_add_cancel hp]

theorem chainOccupied_point {N B : ℕ} (q : EynardMehta.VirtualChain B N)
    (z : Point) (hz : Inside N B z) :
    siteOfPoint z hz ∈ EynardMehta.chainOccupied N q ↔
      CorrelationReduction.finiteOccupied (chainState B N q) z := by
  rw [chainOccupied_iff_siteOccupied, siteOccupied_point]

/-- A bounded square cannot contain a point beyond its coordinate box. -/
theorem finiteOccupied_coord_lt {N B : ℕ} (a : ArrayBox N B) (z : Point)
    (hz : z.1.val ≤ N) (ho : CorrelationReduction.finiteOccupied a.val z) : z.2 < B := by
  obtain ⟨i, hi⟩ := ho
  have hp : 0 < z.1.val := z.1.property
  have hn : z.1.val - 1 < N := by omega
  have hik : i.val < N := i.isLt.trans_le hz
  have hb := a.property.2 ⟨z.1.val - 1, hn⟩ ⟨i.val, hik⟩
  have he : entry a.val (z.1.val - 1) i.val < B := by
    simpa only [entry, dite_eq_left hn, dite_eq_left hik] using hb
  rwa [hi] at he

end DetStructures.DeterminantalDensity.FiniteModel
