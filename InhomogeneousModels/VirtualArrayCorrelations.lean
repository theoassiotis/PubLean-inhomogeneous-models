module

public import InhomogeneousModels.ContinuousGibbs
public import DetStructures.DeterminantalDensity.FiniteModel.Events
public import DetStructures.EynardMehta.VirtualCorrelations
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section
open scoped BigOperators Topology
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels.VirtualArrayCorrelations


                                                                       
                                                          
def weight (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (z : Array (N+1)) : ℝ :=
  (Matrix.of (fun i j : Fin (N+1) => Ψ i ((topRow z).val j))).det * (gibbsWeight a z).re

/-- The actual terminal matrix, with its site index first. -/
def terminal {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (B : ℕ) :
    Matrix (Fin B) (Fin (N+1)) ℝ := fun x i => Ψ i x.val

def chainWeight (a : Rates) {N B : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (q : DetStructures.EynardMehta.VirtualChain B (N+1)) : ℝ :=
  DetStructures.EynardMehta.chainWeight (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B) (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B) (N+1) q *
    ((terminal Ψ B).submatrix (DetStructures.EynardMehta.chainTop B (N+1) q).val id).det

def gram (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (B : ℕ) :
    Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  DetStructures.EynardMehta.virtualBasis (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B) (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B) (N+1) * terminal Ψ B

def kernel (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (B : ℕ) :
    Matrix (DetStructures.EynardMehta.LevelSite (N+1) B) (DetStructures.EynardMehta.LevelSite (N+1) B) ℝ :=
  DetStructures.EynardMehta.virtualKernel (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B) (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B) (terminal Ψ B)

                                                                        
                                                          
def liftBox {N B : ℕ} (z : DetStructures.Multilevel.ArrayBox (N+1) B) : Array (N+1) :=
  ⟨fromDetState z.val,fromDetState_legal z.property.1⟩

@[simp] theorem toDetState_liftBox {N B : ℕ} (z : DetStructures.Multilevel.ArrayBox (N+1) B) :
    toDetState (liftBox z).val = z.val := toDetState_fromDetState z.property.1

theorem liftBox_injective {N B : ℕ} : Function.Injective (@liftBox N B) := by
  intro x y h
  apply Subtype.ext
  simpa only [toDetState_liftBox] using congrArg (fun z : Array (N+1) => toDetState z.val) h

/-- The finite box consists of actual legal arrays, not unrestricted chains. -/
def arrayBox (N B : ℕ) : Finset (Array (N+1)) := Finset.univ.image (@liftBox N B)

@[simp] theorem mem_arrayBox {N B : ℕ} (z : Array (N+1)) :
    z ∈ arrayBox N B ↔ ∀ r i, z.val r i < B := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    intro r i
    exact x.property.2 r ⟨i.val,by have := r.isLt; have := i.isLt; omega⟩
  · intro h
    have hB : 0 < B := (Nat.zero_le (z.val 0 0)).trans_lt (h 0 0)
    let q : DetStructures.Multilevel.ArrayBox (N+1) B := ⟨toDetState z.val,toDetState_admissible z.property,by
      intro r i
      by_cases hi : i.val < r.val+1
      · simpa only [toDetState,dite_eq_left hi] using h r ⟨i.val,hi⟩
      · simp [toDetState,hi,hB]⟩
    refine Finset.mem_image.mpr ⟨q,Finset.mem_univ _,?_⟩
    exact Subtype.ext (fromDetState_toDetState z.val)

theorem arrayBox_tendsto (N : ℕ) : Tendsto (arrayBox N) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro A B hAB z hz
    exact (mem_arrayBox z).mpr (fun r i => ((mem_arrayBox z).mp hz r i).trans_le hAB)
  · intro z
    refine ⟨(∑ q : Slot (N+1), z.val q.1 q.2)+1,(mem_arrayBox z).mpr ?_⟩
    intro r i
    exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun q : Slot (N+1) => z.val q.1 q.2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨r,i⟩ : Slot (N+1))))

theorem sum_arrayBox {N B : ℕ} {V : Type*} [AddCommMonoid V] (f : Array (N+1) → V) :
    (∑ z ∈ arrayBox N B, f z) = ∑ z : DetStructures.Multilevel.ArrayBox (N+1) B, f (liftBox z) :=
  Finset.sum_image (fun _ _ _ _ h => liftBox_injective h)

                                                                         
                                                                 
theorem chainWeight_arrayChain (a : Rates) {N B : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (z : DetStructures.Multilevel.ArrayBox (N+1) B) :
    chainWeight a Ψ (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1) z) = weight a Ψ (liftBox z) := by
  have hg := congrArg Complex.re (detLink_product_eq_gibbsWeight a (liftBox z))
  simp only [Complex.ofReal_re,toDetState_liftBox] at hg
  have hc := DetStructures.DeterminantalDensity.FiniteModel.chainWeight_product a.toDetEnvironment B N (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1) z)
  rw [DetStructures.DeterminantalDensity.FiniteModel.chainState_arrayChain] at hc
  unfold chainWeight
  rw [hc,hg]
  have htop := DetStructures.DeterminantalDensity.FiniteModel.chainTop_val B (N+1) (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1) z)
  rw [DetStructures.DeterminantalDensity.FiniteModel.chainState_arrayChain,DetStructures.Multilevel.lastRow_eq_top] at htop
  have ht := toDetState_top (liftBox z)
  rw [toDetState_liftBox] at ht
  have hmat : (terminal Ψ B).submatrix (DetStructures.EynardMehta.chainTop B (N+1) (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1) z)).val id =
      (Matrix.of (fun i j : Fin (N+1) => Ψ i ((topRow (liftBox z)).val j))).transpose := by
    ext i j
    have hi := congrFun (htop.trans ht) i
    exact congrArg (Ψ j) hi
  rw [hmat,Matrix.det_transpose]
  unfold weight
  ring

/-- Off-interlacing unrestricted chains make zero contribution for every
real terminal family; this uses no model-specific terminal identity. -/
theorem chainWeight_zero_off_image (a : Rates) {N B : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (q : DetStructures.EynardMehta.VirtualChain B (N+1)) (hq : q ∉ Set.range (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1))) :
    chainWeight a Ψ q = 0 := by
  by_contra hn
  have hc := (mul_ne_zero_iff.mp hn).1
  have ha := DetStructures.DeterminantalDensity.FiniteModel.chainWeight_admissible a.toDetEnvironment B (N+1) q hc
  exact hq ⟨DetStructures.DeterminantalDensity.FiniteModel.chainAsArray q ha,DetStructures.DeterminantalDensity.FiniteModel.arrayChain_chainAsArray q ha⟩

                                                                      
                                                           
theorem gram_det_eq_cutoff (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (B : ℕ) :
    (gram a Ψ B).det = ∑ z ∈ arrayBox N B, weight a Ψ z := by
  rw [sum_arrayBox]
  have hr := Fintype.sum_of_injective (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1)) (DetStructures.DeterminantalDensity.FiniteModel.arrayChain_injective B (N+1))
    (fun z => chainWeight a Ψ (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1) z)) (chainWeight a Ψ)
    (chainWeight_zero_off_image a Ψ) (fun _ => rfl)
  unfold gram
  rw [← DetStructures.EynardMehta.virtual_chain_partition]
  exact hr.symm.trans (Finset.sum_congr rfl (fun z _ => chainWeight_arrayChain a Ψ z))

                                                                       
                                                                           
theorem tested_chain_sum (a : Rates) {N B : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (P : DetStructures.State (N+1) → Prop) :
    (∑ q : DetStructures.EynardMehta.VirtualChain B (N+1),
      if P (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) then
        chainWeight a Ψ q else 0) =
      ∑ z ∈ arrayBox N B, if P (toDetState z.val) then weight a Ψ z else 0 := by
  rw [sum_arrayBox]
  have hz (q : DetStructures.EynardMehta.VirtualChain B (N+1))
      (hq : q ∉ Set.range (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1))) :
      (if P (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) then
        chainWeight a Ψ q else 0) = 0 := by
    rw [chainWeight_zero_off_image a Ψ q hq]
    split_ifs <;> rfl
  have hr := Fintype.sum_of_injective
    (DetStructures.DeterminantalDensity.FiniteModel.arrayChain B (N+1))
    (DetStructures.DeterminantalDensity.FiniteModel.arrayChain_injective B (N+1))
    (fun z => if P (toDetState (liftBox z).val) then weight a Ψ (liftBox z) else 0)
    (fun q => if P (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) then
      chainWeight a Ψ q else 0) hz (fun z => by
        rw [toDetState_liftBox,DetStructures.DeterminantalDensity.FiniteModel.chainState_arrayChain,
          chainWeight_arrayChain])
  exact hr.symm

/-- Finite signed normalized sums use the actual determinant partition. -/
theorem tested_ensemble_sum (a : Rates) {N B : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (P : DetStructures.State (N+1) → Prop) :
    (∑ q : DetStructures.EynardMehta.VirtualChain B (N+1),
      if P (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) then
        DetStructures.EynardMehta.virtualEnsemble
          (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B)
          (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B)
          (N+1) (terminal Ψ B) q else 0) =
      (∑ z ∈ arrayBox N B, if P (toDetState z.val) then weight a Ψ z else 0) / (gram a Ψ B).det := by
  have he (q : DetStructures.EynardMehta.VirtualChain B (N+1)) :
      (if P (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) then
        DetStructures.EynardMehta.virtualEnsemble
          (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B)
          (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B)
          (N+1) (terminal Ψ B) q else 0) =
      (if P (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) then
        chainWeight a Ψ q else 0) / (gram a Ψ B).det := by
    split_ifs <;> simp [DetStructures.EynardMehta.virtualEnsemble,chainWeight,gram]
  simp_rw [he]
  rw [← Finset.sum_div,tested_chain_sum]

/-- Physical occupancy is unchanged by the square/triangular adapter. -/
theorem siteOccupied_toDetState {N B : ℕ} (z : Array (N+1))
    (s : DetStructures.EynardMehta.LevelSite (N+1) B) :
    DetStructures.DeterminantalDensity.FiniteModel.siteOccupied (toDetState z.val) s ↔
      finiteArrayOccupies z (s.1,s.2.val) := by
  unfold DetStructures.DeterminantalDensity.FiniteModel.siteOccupied finiteArrayOccupies
  rw [detRow_toDetState z s.1]

                                                                       
                                                                      
theorem finite_correlations (a : Rates) {N B : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hZ : (gram a Ψ B).det ≠ 0)
    (s : Finset (DetStructures.EynardMehta.LevelSite (N+1) B)) :
    (∑ z ∈ arrayBox N B,
      if ∀ p ∈ s, finiteArrayOccupies z (p.1,p.2.val) then weight a Ψ z else 0) /
        (gram a Ψ B).det = DetStructures.EynardMehta.principalMinor (kernel a Ψ B) s := by
  have h := DetStructures.EynardMehta.virtualEnsemble_correlations
    (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B)
    (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B)
    (terminal Ψ B) hZ s
  unfold DetStructures.EynardMehta.inclusionMass at h
  have he (q : DetStructures.EynardMehta.VirtualChain B (N+1)) :
      (s ⊆ DetStructures.EynardMehta.chainOccupied (N+1) q) ↔
      ∀ p ∈ s, DetStructures.DeterminantalDensity.FiniteModel.siteOccupied
        (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) p := by
    simp only [Finset.subset_iff,DetStructures.DeterminantalDensity.FiniteModel.chainOccupied_iff_siteOccupied]
  have ht := tested_ensemble_sum a (B := B) Ψ (fun q => ∀ p ∈ s,
    DetStructures.DeterminantalDensity.FiniteModel.siteOccupied q p)
  have hsame : (∑ q : DetStructures.EynardMehta.VirtualChain B (N+1),
      if ∀ p ∈ s, DetStructures.DeterminantalDensity.FiniteModel.siteOccupied
        (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) p then
        DetStructures.EynardMehta.virtualEnsemble
          (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B)
          (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B)
          (N+1) (terminal Ψ B) q else 0) =
      ∑ q : DetStructures.EynardMehta.VirtualChain B (N+1),
      if s ⊆ DetStructures.EynardMehta.chainOccupied (N+1) q then
        DetStructures.EynardMehta.virtualEnsemble
          (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B)
          (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B)
          (N+1) (terminal Ψ B) q else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : s ⊆ DetStructures.EynardMehta.chainOccupied (N+1) q
    · simp only [ite_eq_left hq,ite_eq_left ((he q).mp hq)]
    · simp only [ite_eq_right hq,ite_eq_right (show ¬(∀ p ∈ s, DetStructures.DeterminantalDensity.FiniteModel.siteOccupied
        (DetStructures.DeterminantalDensity.FiniteModel.chainState B (N+1) q) p) from
          fun hh => hq ((he q).mpr hh))]
  have hh : _ = _ := hsame.trans h
  have hfinal := ht.symm.trans (show _ =
      DetStructures.EynardMehta.principalMinor (kernel a Ψ B) s from by
    convert hh using 1
    · apply Finset.sum_congr rfl
      intro q _
      congr 1
    · rfl)
  convert hfinal using 1
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have heq : (∀ p ∈ s, finiteArrayOccupies z (p.1,p.2.val)) ↔
      ∀ p ∈ s, DetStructures.DeterminantalDensity.FiniteModel.siteOccupied (toDetState z.val) p := by
    simp only [siteOccupied_toDetState]
  by_cases hz : ∀ p ∈ s, finiteArrayOccupies z (p.1,p.2.val)
  · rw [ite_eq_left hz,ite_eq_left (heq.mp hz)]
  · rw [ite_eq_right hz,ite_eq_right (fun h => hz (heq.mpr h))]

end InhomogeneousModels.VirtualArrayCorrelations
