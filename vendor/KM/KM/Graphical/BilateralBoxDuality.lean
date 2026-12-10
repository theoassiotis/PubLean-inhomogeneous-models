module
public import KM.Graphical.NaturalDualFiniteLaw
public import KM.SiegmundGenerator
public import KM.Graphical.FiniteEndpointPartition
/-! Actual probability duality for a finite bilateral reflecting cutoff.
The cutoff has zero rates outside its closed box; no positive-rate structure
is asserted for these cutoff rates. Finite actual arrow generators and the
literal generator cut identity supply the duality. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix Matrix.Norms.Operator
namespace KM.Graphical.BilateralBoxDuality
open FiniteFlow InfiniteFlow FiniteGraphicalLaw FiniteGraphicalExpansion NaturalDualFiniteLaw

def boxRates (R : Rates) (B : ℕ) : Rates :=
  ⟨.bilateral,fun x => if -(B : ℤ) ≤ x ∧ x < B then R.birth x else 0,
    fun x => if -(B : ℤ) < x ∧ x ≤ B then R.death x else 0⟩

@[simp] theorem boxRates_lattice (R : Rates) (B : ℕ) : (boxRates R B).lattice=.bilateral := rfl

theorem box_channel_nonneg (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (B : ℕ) (x : ℤ) (d : Direction) : 0 ≤ channelRate (boxRates R B) x d := by
  cases d with
  | right =>
    have he : channelRate (boxRates R B) x .right=(if -(B : ℤ) ≤ x ∧ x < B then R.birth x else 0) := by
      simp [channelRate,boxRates,InLattice]
    rw [he]
    split_ifs
    · exact (hR.1 x (Or.inl hL)).le
    · exact le_rfl
  | left =>
    have he : channelRate (boxRates R B) x .left=(if -(B : ℤ) < x ∧ x ≤ B then R.death x else 0) := by
      simp [channelRate,boxRates,InLattice]
    rw [he]
    split_ifs
    · exact (hR.2.1 x (Or.inl hL) (Or.inl hL)).le
    · exact le_rfl

theorem dual_box_channel_nonneg (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (B : ℕ) (x : ℤ) (d : Direction) : 0 ≤ channelRate (dualRates (boxRates R B)) x d := by
  cases d
  · simpa [channelRate,dualRates,InLattice,boxRates] using box_channel_nonneg R hR hL B (x+1) .left
  · simpa [channelRate,dualRates,InLattice,boxRates] using box_channel_nonneg R hR hL B x .right

theorem box_boundary_rates (R : Rates) (B : ℕ) :
    (boxRates R B).birth (B+1)=0 ∧ (boxRates R B).death (-(B+1 : ℕ))=0 ∧
    (dualRates (boxRates R B)).birth (B+1)=0 ∧ (dualRates (boxRates R B)).death (-(B+1 : ℕ))=0 := by
  simp [boxRates,dualRates]

/-- Delta selection on the literal signed-box labels. -/
theorem delta_sum (C : ℕ) (f : ℤ → ℝ) (z : ℤ) (hz : z ∈ box C) :
    (∑ k : Fin (2*C+1), (if z=boxSite C k then (1 : ℝ) else 0)*f (boxSite C k))=f z := by
  obtain ⟨i,rfl⟩ := boxSite_surjective C hz
  simp [(boxSite_injective C).eq_iff]

/-- An actual finite arrow generator acts on arbitrary test values by the
literal birth/death differences, when its two outward boundary rates vanish. -/
theorem actualGenerator_action (S : Rates) (hL : S.lattice=.bilateral) (C : ℕ)
    (hb : S.birth C=0) (hd : S.death (-(C : ℤ))=0) (i : Fin (2*C+1)) (f : ℤ → ℝ) :
    (∑ k : Fin (2*C+1), actualGenerator S C i k*f (boxSite C k))=
      S.birth (boxSite C i)*(f (boxSite C i+1)-f (boxSite C i)) +
      S.death (boxSite C i)*(f (boxSite C i-1)-f (boxSite C i)) := by
  have hx := Finset.mem_Icc.mp (boxSite_mem C i)
  have hbase := delta_sum C f (boxSite C i) (boxSite_mem C i)
  have hrow (k : Fin (2*C+1)) : actualGenerator S C i k=
      S.birth (boxSite C i)*((if boxSite C i+1=boxSite C k then 1 else 0)-(if boxSite C i=boxSite C k then 1 else 0)) +
      S.death (boxSite C i)*((if boxSite C i-1=boxSite C k then 1 else 0)-(if boxSite C i=boxSite C k then 1 else 0)) := by
    unfold actualGenerator
    rw [firstGenerator_eq_arrowGenerator,arrowGenerator_source _ _ (boxSite_mem C i)]
    simp [channelRate,InLattice,hL]
  simp_rw [hrow,add_mul,mul_sub,sub_mul,mul_assoc]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,hbase]
  have hright : S.birth (boxSite C i) *
      (∑ k : Fin (2*C+1), (if boxSite C i+1=boxSite C k then (1 : ℝ) else 0)*f (boxSite C k))=
        S.birth (boxSite C i)*f (boxSite C i+1) := by
    by_cases he : boxSite C i=(C : ℤ)
    · simp [he,hb]
    · rw [delta_sum C f _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  have hleft : S.death (boxSite C i) *
      (∑ k : Fin (2*C+1), (if boxSite C i-1=boxSite C k then (1 : ℝ) else 0)*f (boxSite C k))=
        S.death (boxSite C i)*f (boxSite C i-1) := by
    by_cases he : boxSite C i= -(C : ℤ)
    · simp [he,hd]
    · rw [delta_sum C f _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  rw [hright,hleft]

def cutMatrix (C : ℕ) : Matrix (Fin (2*C+1)) (Fin (2*C+1)) ℝ :=
  fun i j => if boxSite C i ≤ boxSite C j then 1 else 0

theorem generator_intertwines (R : Rates) (B : ℕ) :
    SemiconjBy (cutMatrix (B+1)) (actualGenerator (dualRates (boxRates R B)) (B+1))ᵀ
      (actualGenerator (boxRates R B) (B+1)) := by
  change cutMatrix (B+1) * (actualGenerator (dualRates (boxRates R B)) (B+1))ᵀ=
    actualGenerator (boxRates R B) (B+1) * cutMatrix (B+1)
  ext i j
  have hb := box_boundary_rates R B
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,cutMatrix]
  have hswap : (∑ k : Fin (2*(B+1)+1), (if boxSite (B+1) i ≤ boxSite (B+1) k then (1 : ℝ) else 0)*
      actualGenerator (dualRates (boxRates R B)) (B+1) j k)=
      ∑ k : Fin (2*(B+1)+1), actualGenerator (dualRates (boxRates R B)) (B+1) j k *
        (if boxSite (B+1) i ≤ boxSite (B+1) k then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro _ _
    exact mul_comm _ _
  rw [hswap]
  have hD := actualGenerator_action (dualRates (boxRates R B)) rfl (B+1) hb.2.2.1 hb.2.2.2 j
    (fun z : ℤ => if boxSite (B+1) i ≤ z then 1 else 0)
  have hO := actualGenerator_action (boxRates R B) rfl (B+1) hb.1 hb.2.1 i
    (fun z : ℤ => if z ≤ boxSite (B+1) j then 1 else 0)
  exact hD.trans ((generatorSiegmund (boxRates R B) (boxSite (B+1) i) (boxSite (B+1) j)).symm.trans hO.symm)

theorem exp_intertwines (R : Rates) (B : ℕ) (t : ℝ) :
    cutMatrix (B+1) * (NormedSpace.exp (t • actualGenerator (dualRates (boxRates R B)) (B+1)))ᵀ=
      NormedSpace.exp (t • actualGenerator (boxRates R B) (B+1)) * cutMatrix (B+1) := by
  have h := ((generator_intertwines R B).smul_right t).exp_right.eq
  simpa only [← Matrix.transpose_smul,Matrix.exp_transpose] using h

/-- Zero outward boundary rates identify the actual total selected flow
with its actual finite signed-box driver on every regular sample. -/
theorem flow_eq_finite_of_zero_boundary (S : Rates) (hL : S.lattice=.bilateral) (C : ℕ)
    (hb : S.birth C=0) (hd : S.death (-(C : ℤ))=0) {ω : Sample} (hn : NoSimultaneous S ω)
    (s t : ℝ) (x : ℤ) (hx : x ∈ box C) : flow S s t x ω=finite S (box C) s t x ω := by
  apply flow_eq_finite_interval hn (Finset.mem_Icc.mp hx)
  · intro v _ _
    apply no_arrows_of_nonpos S ω (-(C : ℤ)) .left
    simp [channelRate,InLattice,hL,hd]
  · intro v _ _
    apply no_arrows_of_nonpos S ω C .right
    simp [channelRate,InLattice,hL,hb]

theorem ae_flow_mem_box (S : Rates) (hL : S.lattice=.bilateral) (C : ℕ)
    (hb : S.birth C=0) (hd : S.death (-(C : ℤ))=0)
    (s t : ℝ) (x : ℤ) (hx : x ∈ box C) : ∀ᵐ ω ∂law S, flow S s t x ω ∈ box C := by
  filter_upwards [ae_noSimultaneous S] with ω hn
  rw [flow_eq_finite_of_zero_boundary S hL C hb hd hn s t x hx]
  apply Finset.mem_Icc.mpr
  apply finite_mem_Icc hn (box C) (Finset.mem_Icc.mp hx)
  · intro v _ _
    apply no_arrows_of_nonpos S ω (-(C : ℤ)) .left
    simp [channelRate,InLattice,hL,hd]
  · intro v _ _
    apply no_arrows_of_nonpos S ω C .right
    simp [channelRate,InLattice,hL,hb]

theorem flow_atom_eq_liveKernel (S : Rates) (hL : S.lattice=.bilateral) (C : ℕ)
    (hb : S.birth C=0) (hd : S.death (-(C : ℤ))=0)
    (t : ℝ) (i j : Fin (2*C+1)) :
    (law S).real {ω | flow S 0 t (boxSite C i) ω=boxSite C j}=liveKernel S C t i j := by
  have he : {ω | flow S 0 t (boxSite C i) ω=boxSite C j} =ᵐ[law S]
      {ω | finite S (box C) 0 t (boxSite C i) ω=boxSite C j} := by
    filter_upwards [ae_noSimultaneous S] with ω hn
    exact congrArg (fun z : ℤ => z=boxSite C j)
      (flow_eq_finite_of_zero_boundary S hL C hb hd hn 0 t (boxSite C i) (boxSite_mem C i))
  rw [measureReal_def,measure_congr he]
  exact (liveKernel_eq_probability S C t i j).symm

/-- The actual finite stochastic matrices obey the cut intertwining. All
rate premises are concrete channel nonnegativity, not positive cutoff rates. -/
theorem liveKernel_intertwines (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    cutMatrix (B+1) * (liveKernel (dualRates (boxRates R B)) (B+1) t)ᵀ=
      liveKernel (boxRates R B) (B+1) t * cutMatrix (B+1) := by
  rw [liveKernel_eq_actual_exp (boxRates R B) (box_channel_nonneg R hR hL B) (B+1) t ht,
    liveKernel_eq_actual_exp (dualRates (boxRates R B)) (dual_box_channel_nonneg R hR hL B) (B+1) t ht]
  exact exp_intertwines R B t

/-- Finite-cutoff actual CDF and source-dual tail probabilities agree as
real masses. Both absorbing shell labels of the finite matrix are retained. -/
theorem probability_duality_real (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n m : ℤ)
    (hn : n ∈ box (B+1)) (hm : m ∈ box (B+1)) :
    (law (boxRates R B)).real {ω | flow (boxRates R B) 0 t n ω ≤ m}=
      (law (dualRates (boxRates R B))).real {ω | n ≤ flow (dualRates (boxRates R B)) 0 t m ω} := by
  obtain ⟨i,rfl⟩ := boxSite_surjective (B+1) hn
  obtain ⟨j,rfl⟩ := boxSite_surjective (B+1) hm
  have hb := box_boundary_rates R B
  have hO := FiniteEndpointPartition.real_event_eq_sum (law (boxRates R B))
    (flow (boxRates R B) 0 t (boxSite (B+1) i)) (flow_measurable _ _ _ _) (B+1)
    (ae_flow_mem_box (boxRates R B) rfl (B+1) hb.1 hb.2.1 0 t (boxSite (B+1) i) (boxSite_mem (B+1) i))
    (fun z => z ≤ boxSite (B+1) j)
  have hD := FiniteEndpointPartition.real_event_eq_sum (law (dualRates (boxRates R B)))
    (flow (dualRates (boxRates R B)) 0 t (boxSite (B+1) j)) (flow_measurable _ _ _ _) (B+1)
    (ae_flow_mem_box (dualRates (boxRates R B)) rfl (B+1) hb.2.2.1 hb.2.2.2 0 t
      (boxSite (B+1) j) (boxSite_mem (B+1) j)) (fun z => boxSite (B+1) i ≤ z)
  simp_rw [flow_atom_eq_liveKernel (boxRates R B) rfl (B+1) hb.1 hb.2.1 t i] at hO
  simp_rw [flow_atom_eq_liveKernel (dualRates (boxRates R B)) rfl (B+1) hb.2.2.1 hb.2.2.2 t j] at hD
  rw [hO,hD]
  have he := congrArg (fun M : Matrix (Fin (2*(B+1)+1)) (Fin (2*(B+1)+1)) ℝ => M i j)
    (liveKernel_intertwines R hR hL B t ht)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,cutMatrix] at he
  convert he.symm.trans (Finset.sum_congr rfl (fun k _ => mul_comm _ _)) using 1 <;>
    apply Finset.sum_congr rfl <;> intro k hk <;> split_ifs <;> rfl

/-- Actual bounded reflecting cutoff probability duality, with the actual
source dual absorption at both finite boundary cuts. -/
theorem probability_duality (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (n m : ℤ)
    (hn : n ∈ box (B+1)) (hm : m ∈ box (B+1)) :
    law (boxRates R B) {ω | flow (boxRates R B) 0 t n ω ≤ m}=
      law (dualRates (boxRates R B)) {ω | n ≤ flow (dualRates (boxRates R B)) 0 t m ω} := by
  have h := probability_duality_real R hR hL B t ht n m hn hm
  rw [measureReal_def,measureReal_def] at h
  rcases (ENNReal.toReal_eq_toReal_iff _ _).mp h with he | he | he
  · exact he
  · exact False.elim ((measure_ne_top _ _) he.2)
  · exact False.elim ((measure_ne_top _ _) he.1)

#print axioms generator_intertwines
#print axioms exp_intertwines
#print axioms flow_atom_eq_liveKernel
#print axioms liveKernel_intertwines
#print axioms probability_duality
end KM.Graphical.BilateralBoxDuality
