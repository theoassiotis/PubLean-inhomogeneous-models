module

public import KM.Graphical.UnboundedKilledPaths
public import KM.Graphical.BilateralBoxDuality
public import KM.BilateralKilledKarlinMcGregor
public import KM.Graphical.FiniteGraphicalFDD
public import DetStructures.Path.Continuous.FDD

/-! Actual independently sampled finite graphical clocks and their killed
ordered chamber law. The extra signed shell stores frozen exits. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator
namespace KM.Graphical.IndependentKilledFinite
open InfiniteFlow FiniteFlow FiniteGraphicalLaw FiniteGraphicalExpansion
open IndependentFiniteLocality UnboundedKilledPaths
open DetStructures.Path.ProductSemigroup

/-- The exact channel rates on the inner box, with all other clocks erased.
This auxiliary array keeps the signed exit labels even for a half-line input. -/
def cutoff (A : Rates) (B : ℕ) : Rates :=
  ⟨.bilateral, fun x => if x ∈ box B then channelRate A x .right else 0,
    fun x => if x ∈ box B then channelRate A x .left else 0⟩

theorem cutoff_channelRate (A : Rates) (B : ℕ) (z : ℤ) (d : Direction) :
    channelRate (cutoff A B) z d = if z ∈ box B then channelRate A z d else 0 := by
  cases d <;> simp [cutoff,channelRate,InLattice]

theorem cutoff_nonneg (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (B : ℕ) (z : ℤ) (d : Direction) : 0 ≤ channelRate (cutoff A B) z d := by
  rw [cutoff_channelRate]
  split_ifs
  · exact hA z d
  · exact le_rfl

theorem active_channel_nonneg (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (z : ℤ) (d : Direction) : 0 ≤ channelRate (activeRates R dual) z d := by
  cases dual
  · exact FiniteGraphicalGeneral.channel_nonneg R hR z d
  · cases hL : R.lattice
    · exact NaturalDualFiniteLaw.dual_channel_nonneg R hR hL z d
    · cases d
      · simpa [activeRates,dualRates,channelRate,InLattice,hL] using
          (hR.2.1 (z+1) (Or.inl hL) (Or.inl hL)).le
      · simpa [activeRates,dualRates,channelRate,InLattice,hL] using
          (hR.1 z (Or.inl hL)).le

theorem cutoff_shell_birth (A : Rates) (B : ℕ) : (cutoff A B).birth (B+1)=0 := by
  simp [cutoff,box,Finset.mem_Icc]

theorem cutoff_shell_death (A : Rates) (B : ℕ) : (cutoff A B).death (-(B+1 : ℕ))=0 := by
  have h : -((B + 1 : ℕ) : ℤ) ∉ box B := by
    rw [box,Finset.mem_Icc]
    omega
  change (if -((B + 1 : ℕ) : ℤ) ∈ box B then _ else 0) = 0
  rw [ite_eq_right h]

/-- Adding the two frozen labels changes no arrow of the cutoff driver. -/
theorem cutoff_driver_eq (A : Rates) (B : ℕ) {ω : Sample}
    (hω : NoSimultaneous (cutoff A B) ω) (t x : ℝ) (z : ℤ) :
    finite (cutoff A B) (box B) x t z ω = finite (cutoff A B) (box (B+1)) x t z ω := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all]
  congr 2
  apply actual_events_ext hω (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he
    exact ((mem_siteEvents_iff _ _ _ _ _ _).mp he).2.2.2
  · intro e he
    exact ((mem_siteEvents_iff _ _ _ _ _ _).mp he).2.2.2
  · intro e
    simp only [mem_siteEvents_iff]
    constructor
    · rintro ⟨hz,hs,ht,ha⟩
      refine ⟨?_,hs,ht,ha⟩
      have hb := Finset.mem_Icc.mp hz
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨_,hs,ht,ha⟩
      have hz : e.2.site ∈ box B := by
        by_contra hout
        exact (no_arrows_of_nonpos _ _ _ _ (by rw [cutoff_channelRate,ite_eq_right hout]) _) ha
      exact ⟨hz,hs,ht,ha⟩

theorem cutoff_paths_law_eq (A : Rates) (B : ℕ) {n : ℕ} (x : Fin n → ℤ) :
    (NaturalIndependentPaths.law A n).map (paths A (box B) x) =
      (NaturalIndependentPaths.law (cutoff A B) n).map
        (paths (cutoff A B) (box (B+1)) x) := by
  rw [paths_law_eq_product,paths_law_eq_product]
  congr 1
  funext i
  rw [FiniteClockLocality.trajectoryLaw_eq A (cutoff A B) (box B)
    (fun z hz d => by rw [cutoff_channelRate,ite_eq_left hz])]
  apply Measure.map_congr
  filter_upwards [ae_noSimultaneous (cutoff A B)] with ω hn
  funext t
  exact cutoff_driver_eq A B hn t 0 (x i)

abbrev Alphabet (B : ℕ) := Fin (2*(B+1)+1)

theorem cutoff_mem_shell (A : Rates) (B : ℕ) {ω : Sample}
    (hω : NoSimultaneous (cutoff A B) ω) (s t : ℝ) (i : Alphabet B) :
    finite (cutoff A B) (box (B+1)) s t (boxSite (B+1) i) ω ∈ box (B+1) := by
  have hi := Finset.mem_Icc.mp (boxSite_mem (B+1) i)
  apply Finset.mem_Icc.mpr
  apply finite_mem_Icc hω (box (B+1)) hi
  · intro z _ _
    apply no_arrows_of_nonpos (cutoff A B) ω (-((B+1 : ℕ) : ℤ)) .left
    rw [cutoff_channelRate,ite_eq_right (show -((B+1 : ℕ) : ℤ) ∉ box B by
      rw [box,Finset.mem_Icc]
      omega)]
  · intro z _ _
    apply no_arrows_of_nonpos (cutoff A B) ω ((B+1 : ℕ) : ℤ) .right
    rw [cutoff_channelRate,ite_eq_right (show ((B+1 : ℕ) : ℤ) ∉ box B by
      rw [box,Finset.mem_Icc]
      omega)]

/-- One-particle finite signed generator including the two frozen states. -/
def oneGenerator (A : Rates) (B : ℕ) : Matrix (Alphabet B) (Alphabet B) ℝ :=
  NaturalDualFiniteLaw.actualGenerator (cutoff A B) (B+1)

theorem oneGenerator_rowSum (A : Rates) (B : ℕ) (x : Alphabet B) :
    ∑ y, oneGenerator A B x y = 0 := by
  have he := BilateralBoxDuality.actualGenerator_action (cutoff A B) rfl (B+1)
    (cutoff_shell_birth A B) (cutoff_shell_death A B) x (fun _ => 1)
  simpa [oneGenerator] using he

theorem oneGenerator_offdiag_nonneg (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (B : ℕ) (x y : Alphabet B) (hxy : x ≠ y) :
    0 ≤ oneGenerator A B x y := by
  have hp : boxSite (B+1) x ≠ boxSite (B+1) y :=
    (boxSite_injective _).ne hxy
  unfold oneGenerator NaturalDualFiniteLaw.actualGenerator
  rw [firstGenerator_eq_arrowGenerator,arrowGenerator_source _ _ (boxSite_mem (B+1) x)]
  simp only [hp,ite_false,sub_zero]
  exact add_nonneg (mul_nonneg (cutoff_nonneg A hA B _ _) (by split_ifs <;> norm_num))
    (mul_nonneg (cutoff_nonneg A hA B _ _) (by split_ifs <;> norm_num))

theorem cutoff_transition_atom (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (i j : Alphabet B) :
    FiniteGraphicalLaw.transition (cutoff A B) (box (B+1)) t (boxSite (B+1) i) {boxSite (B+1) j} =
      ENNReal.ofReal (NormedSpace.exp (t • oneGenerator A B) i j) := by
  have h := congrArg (fun M : Matrix (Alphabet B) (Alphabet B) ℝ => M i j)
    (NaturalDualFiniteLaw.liveKernel_eq_actual_exp (cutoff A B) (cutoff_nonneg A hA B) (B+1) t ht)
  change (liveMass (cutoff A B) (B+1) t i j).toReal = _ at h
  change liveMass (cutoff A B) (B+1) t i j = _
  exact (ENNReal.ofReal_toReal (liveMass_ne_top _ _ _ _ _)).symm.trans
    (congrArg ENNReal.ofReal h)

abbrev ShellRow (n B : ℕ) := Fin n → Alphabet B

def rowGenerator (A : Rates) (n B : ℕ) : Matrix (ShellRow n B) (ShellRow n B) ℝ :=
  DetStructures.Path.ProductSemigroup.generator n (oneGenerator A B)

theorem rowGenerator_offdiag_nonneg (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (n B : ℕ) (x y : ShellRow n B) (hxy : x ≠ y) :
    0 ≤ rowGenerator A n B x y := by
  unfold rowGenerator DetStructures.Path.ProductSemigroup.generator
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : x i ≠ y i
  · exact mul_nonneg (Finset.prod_nonneg (fun j _ => by split_ifs <;> norm_num))
      (oneGenerator_offdiag_nonneg A hA B _ _ hi)
  · push Not at hi
    have hne : ∃ j, x j ≠ y j := by simpa [funext_iff] using hxy
    obtain ⟨j,hj⟩ := hne
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)
      (show (if x j = y j then (1 : ℝ) else 0) = 0 by simp [hj]),zero_mul]

theorem rowGenerator_rowSum (A : Rates) (n B : ℕ) (x : ShellRow n B) :
    ∑ y, rowGenerator A n B x y = 0 := by
  unfold rowGenerator DetStructures.Path.ProductSemigroup.generator
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let w : Fin n → Alphabet B → ℝ :=
    fun j y => if j=i then oneGenerator A B (x i) y else DetStructures.delta (x j) y
  have hw (y : ShellRow n B) : (∏ j, w j (y j)) =
      (∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 : ℝ) else 0)) *
        oneGenerator A B (x i) (y i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [w,ite_eq_left rfl,DetStructures.delta]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    split_ifs <;> rfl
  simp_rw [← hw]
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa only [w,ite_eq_left rfl] using oneGenerator_rowSum A B (x i)

/-- A uniformly positive uniformization clock for the finite product. -/
def rowClock (A : Rates) (n B : ℕ) : ℝ :=
  1 + ∑ x, |rowGenerator A n B x x|

theorem rowClock_pos (A : Rates) (n B : ℕ) : 0 < rowClock A n B :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

def rowHolding (A : Rates) (n B : ℕ) : Matrix (ShellRow n B) (ShellRow n B) ℝ :=
  1 + (rowClock A n B)⁻¹ • rowGenerator A n B

theorem rowHolding_probability (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (n B : ℕ) (x : ShellRow n B) : DetStructures.CountingProbability (rowHolding A n B x) := by
  refine ⟨?_,Summable.of_finite,?_⟩
  · intro y
    simp only [rowHolding,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases hxy : x=y
    · subst y
      have hsum : |rowGenerator A n B x x| ≤ ∑ z, |rowGenerator A n B z z| :=
        Finset.single_le_sum (fun z _ => abs_nonneg (rowGenerator A n B z z)) (Finset.mem_univ x)
      have hc := rowClock_pos A n B
      have hl : -rowClock A n B ≤ rowGenerator A n B x x := by
        have hneg := neg_le_abs (rowGenerator A n B x x)
        unfold rowClock
        linarith
      have hd : (-1 : ℝ) ≤ rowGenerator A n B x x / rowClock A n B :=
        (le_div_iff₀ hc).mpr (by simpa using hl)
      rw [ite_eq_left rfl,← div_eq_inv_mul]
      linarith
    · rw [ite_eq_right hxy,zero_add]
      exact mul_nonneg (inv_nonneg.mpr (rowClock_pos A n B).le)
        (rowGenerator_offdiag_nonneg A hA n B x y hxy)
  · rw [tsum_fintype]
    simp only [rowHolding,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,← Finset.mul_sum,rowGenerator_rowSum,mul_zero,add_zero,
      Matrix.one_apply]
    simp

theorem rowHolding_generator (A : Rates) (n B : ℕ) :
    rowClock A n B • (rowHolding A n B - 1) = rowGenerator A n B := by
  rw [rowHolding,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ (rowClock_pos A n B).ne',one_smul]

theorem poisson_eq_product (A : Rates) (n B : ℕ) (t : ℝ) (x y : ShellRow n B) :
    DetStructures.poissonEvolution (rowClock A n B) (rowHolding A n B) t x y =
      ∏ i, NormedSpace.exp (t • oneGenerator A B) (x i) (y i) := by
  rw [FiniteBoxComparison.poissonEvolution_finite,rowHolding_generator]
  symm
  exact congrArg (fun M : Matrix (ShellRow n B) (ShellRow n B) ℝ => M x y)
    (product_exp n _ (oneGenerator A B) t)


/-- Physical integer sites represented by a row of shell indices. -/
def shellSites {n B : ℕ} (x : ShellRow n B) : Fin n → ℤ := fun i => boxSite (B+1) (x i)

theorem shellSites_injective (n B : ℕ) : Function.Injective (@shellSites n B) := by
  intro x y h
  funext i
  exact boxSite_injective _ (congrFun h i)

theorem cutoff_exp_nonneg (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (i j : Alphabet B) :
    0 ≤ NormedSpace.exp (t • oneGenerator A B) i j := by
  have he := congrArg (fun M : Matrix (Alphabet B) (Alphabet B) ℝ => M i j)
    (NaturalDualFiniteLaw.liveKernel_eq_actual_exp (cutoff A B) (cutoff_nonneg A hA B)
      (B+1) t ht)
  exact he ▸ liveKernel_nonneg (cutoff A B) (B+1) t i j

/-- The joint observation law for actually independent finite drivers. -/
theorem cutoff_history_probability (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (B : ℕ) {n m : ℕ} (times : Fin (m+1) → ℝ≥0) (ht : Monotone times)
    (x : ShellRow n B) (ys : Fin (m+1) → ShellRow n B) :
    NaturalIndependentPaths.law (cutoff A B) n
      {ω | ∀ j i, finite (cutoff A B) (box (B+1)) 0 (times j) (shellSites x i) (ω i) =
        shellSites (ys j) i} =
      ENNReal.ofReal (DetStructures.fdd (DetStructures.poissonEvolution (rowClock A n B)
        (rowHolding A n B)) (DetStructures.delta x) (fun j => (times j : ℝ)) ys) := by
  have hrect : {ω : NaturalIndependentPaths.Sample n |
      ∀ j i, finite (cutoff A B) (box (B+1)) 0 (times j) (shellSites x i) (ω i) =
        shellSites (ys j) i} = Set.pi Set.univ (fun i =>
      {ω | FiniteGraphicalFDD.History (cutoff A B) (box (B+1)) times
        (fun j => shellSites (ys j) i) (shellSites x i) ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies,FiniteGraphicalFDD.History]
    exact forall_comm
  rw [hrect,NaturalIndependentPaths.law,Measure.pi_pi]
  simp_rw [FiniteGraphicalFDD.history_probability _ _ times ht,FiniteGraphicalFDD.fddMass]
  have hadd (j : Fin m) : ((times j.succ - times j.castSucc : ℝ≥0) : ℝ) =
      (times j.succ : ℝ) - (times j.castSucc : ℝ) := NNReal.coe_sub (ht j.castSucc_le_succ)
  have h0 (i : Fin n) : FiniteGraphicalLaw.transition (cutoff A B) (box (B+1))
      (times 0) (shellSites x i) {shellSites (ys 0) i} =
      ENNReal.ofReal (NormedSpace.exp ((times 0 : ℝ) • oneGenerator A B) (x i) (ys 0 i)) :=
    cutoff_transition_atom A hA B _ (times 0).2 _ _
  have hstep (i : Fin n) (j : Fin m) : FiniteGraphicalLaw.transition (cutoff A B) (box (B+1))
      (times j.succ - times j.castSucc : ℝ≥0) (shellSites (ys j.castSucc) i) {shellSites (ys j.succ) i} =
      ENNReal.ofReal (NormedSpace.exp (((times j.succ : ℝ) - (times j.castSucc : ℝ)) •
        oneGenerator A B) (ys j.castSucc i) (ys j.succ i)) := by
    rw [← hadd j]
    exact cutoff_transition_atom A hA B _ (NNReal.coe_nonneg _) _ _
  simp_rw [h0,hstep,DetStructures.Path.fdd_delta,poisson_eq_product]
  let u (i : Fin n) : ℝ :=
    NormedSpace.exp ((times 0 : ℝ) • oneGenerator A B) (x i) (ys 0 i)
  let v (i : Fin n) (j : Fin m) : ℝ :=
    NormedSpace.exp (((times j.succ : ℝ) - (times j.castSucc : ℝ)) •
      oneGenerator A B) (ys j.castSucc i) (ys j.succ i)
  change ∏ i, ENNReal.ofReal (u i) * ∏ j, ENNReal.ofReal (v i j) =
    ENNReal.ofReal ((∏ i, u i) * (∏ j, ∏ i, v i j))
  have hu (i : Fin n) : 0 ≤ u i := cutoff_exp_nonneg A hA B _ (times 0).2 _ _
  have hv (i : Fin n) (j : Fin m) : 0 ≤ v i j :=
    cutoff_exp_nonneg A hA B _ (sub_nonneg.mpr (ht j.castSucc_le_succ)) _ _
  rw [Finset.prod_mul_distrib,ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => hu i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hu i),
    ENNReal.ofReal_prod_of_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => hv i j))]
  congr 1
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hv i j).symm

/-- A countable-state evaluation-path law is determined by its ordered
finite observations, allowing repeated observations and positive first times. -/
theorem ordered_eval_law_eq {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure Ω) (ν : Measure Ω') [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : Ω → ℝ≥0 → X) (g : Ω' → ℝ≥0 → X) (hf : Measurable f) (hg : Measurable g)
    (hobs : ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times →
      ∀ z : Fin (m+1) → X,
      μ {ω | (fun j => f ω (times j)) = z} = ν {η | (fun j => g η (times j)) = z}) :
    μ.map f = ν.map g := by
  let P (I : Finset ℝ≥0) : Measure (I → X) := (ν.map g).map I.restrict
  have hμ : IsProjectiveLimit (μ.map f) P := by
    intro I
    let U := I ∪ {0}
    have hpos : U.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, by simp [U]⟩)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    let e : Fin (m+1) ≃o U := U.orderIsoOfFin hm
    let ts : Fin (m+1) → ℝ≥0 := fun j => (e j).val
    let read (z : Fin (m+1) → X) (t : I) : X :=
      z (e.symm ⟨t.val,Finset.mem_union_left _ t.property⟩)
    have hread : Measurable read := by
      exact Measurable.of_eval fun _ => measurable_pi_apply _
    have hmf : Measurable (fun ω j => f ω (ts j)) :=
      Measurable.of_eval fun j => (measurable_pi_apply (ts j)).comp hf
    have hmg : Measurable (fun ω j => g ω (ts j)) :=
      Measurable.of_eval fun j => (measurable_pi_apply (ts j)).comp hg
    have he : μ.map (fun ω j => f ω (ts j)) = ν.map (fun ω j => g ω (ts j)) := by
      apply Measure.ext_of_singleton
      intro z
      rw [Measure.map_apply hmf (measurableSet_singleton _),
        Measure.map_apply hmg (measurableSet_singleton _)]
      exact hobs m ts (fun _ _ hij => e.monotone hij) z
    have h := congrArg (fun η : Measure (Fin (m+1) → X) => η.map read) he
    rw [Measure.map_map hread hmf,Measure.map_map hread hmg] at h
    change (μ.map f).map I.restrict = (ν.map g).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hf,
      Measure.map_map (Finset.measurable_restrict I) hg]
    simpa only [Function.comp_def,read,ts,OrderIso.apply_symm_apply,Finset.restrict_def] using h
  have (I : Finset ℝ≥0) : IsFiniteMeasure (P I) := by
    unfold P
    infer_instance
  exact hμ.unique (fun _ => rfl)

def uniformized (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    {n B : ℕ} (x : ShellRow n B) : Measure (DetStructures.Path.Sample (ShellRow n B)) :=
  DetStructures.Path.pathMeasure (rowClock A n B) (rowHolding A n B)
    (rowHolding_probability A hA n B) x

instance uniformized_probability (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    {n B : ℕ} (x : ShellRow n B) : IsProbabilityMeasure (uniformized A hA x) :=
  DetStructures.Path.pathMeasure_probability (rowClock_pos A n B) _ _ _

def cutoffRows (A : Rates) (B : ℕ) {n : ℕ} (x : ShellRow n B)
    (ω : NaturalIndependentPaths.Sample n) (t : ℝ≥0) : Fin n → ℤ :=
  fun i => finite (cutoff A B) (box (B+1)) 0 t (shellSites x i) (ω i)

theorem cutoffRows_measurable (A : Rates) (B : ℕ) {n : ℕ} (x : ShellRow n B) :
    Measurable (cutoffRows A B x) :=
  Measurable.of_eval fun t => Measurable.of_eval fun i =>
    (finite_measurable _ _ 0 t _).comp (measurable_pi_apply i)

def uniformRows {n B : ℕ} (ω : DetStructures.Path.Sample (ShellRow n B))
    (t : ℝ≥0) : Fin n → ℤ :=
  shellSites (DetStructures.Path.timeState t ω)

theorem uniformRows_measurable (n B : ℕ) : Measurable (@uniformRows n B) := by
  apply Measurable.of_eval
  intro t
  exact (measurable_of_countable (@shellSites n B)).comp
    (DetStructures.Path.measurable_timeState t)

theorem cutoffRows_eval_eq_uniform (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (B : ℕ) {n : ℕ} (x : ShellRow n B) :
    (NaturalIndependentPaths.law (cutoff A B) n).map (cutoffRows A B x) =
      (uniformized A hA x).map (@uniformRows n B) := by
  apply ordered_eval_law_eq _ _ _ _ (cutoffRows_measurable A B x) (uniformRows_measurable n B)
  intro m ts hts w
  by_cases hbox : ∀ j i, w j i ∈ box (B+1)
  · choose b hb using fun j i => boxSite_surjective (B+1) (hbox j i)
    have hb' (j : Fin (m+1)) : shellSites (b j) = w j := funext fun i => hb j i
    rw [← funext hb']
    have h₁ : {ω : NaturalIndependentPaths.Sample n | (fun j => cutoffRows A B x ω (ts j)) =
        fun j => shellSites (b j)} = {ω | ∀ j i,
          finite (cutoff A B) (box (B+1)) 0 (ts j) (shellSites x i) (ω i) =
            shellSites (b j) i} := by
      ext ω
      simp only [Set.mem_ofPred_eq,funext_iff,cutoffRows]
    have h₂ : {ω : DetStructures.Path.Sample (ShellRow n B) |
        (fun j => uniformRows ω (ts j)) = fun j => shellSites (b j)} =
        {ω | (fun j => DetStructures.Path.timeState (ts j) ω) = b} := by
      ext ω
      simp only [uniformRows,Set.mem_ofPred_eq,funext_iff,(shellSites_injective n B).eq_iff]
    rw [h₁,h₂,cutoff_history_probability A hA B ts hts x b]
    exact (DetStructures.Path.pathMeasure_fdd (rowClock_pos A n B) (rowHolding A n B)
      (rowHolding_probability A hA n B) x ts hts b).symm
  · push Not at hbox
    obtain ⟨j,i,hji⟩ := hbox
    have ha : ∀ᵐ ω ∂NaturalIndependentPaths.law (cutoff A B) n,
        NoSimultaneous (cutoff A B) (ω i) :=
      (measurePreserving_eval (fun _ : Fin n => law (cutoff A B)) i).quasiMeasurePreserving.ae
        (ae_noSimultaneous (cutoff A B))
    have h₁ : {ω : NaturalIndependentPaths.Sample n | (fun k => cutoffRows A B x ω (ts k)) = w}
        =ᵐ[NaturalIndependentPaths.law (cutoff A B) n] ∅ := by
      filter_upwards [ha] with ω hω
      apply propext
      simp only [Set.mem_empty_iff_false,iff_false]
      intro hw
      have h := cutoff_mem_shell A B hω 0 (ts j) (x i)
      exact hji ((congrFun (congrFun hw j) i) ▸ h)
    have h₂ : {ω : DetStructures.Path.Sample (ShellRow n B) |
        (fun k => uniformRows ω (ts k)) = w} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      intro hw
      exact hji ((congrFun (congrFun hw j) i) ▸ boxSite_mem (B+1)
        (DetStructures.Path.timeState (ts j) ω i))
    rw [measure_congr h₁,h₂,measure_empty,measure_empty]

theorem cutoff_paths_eq_uniform (A : Rates) (hA : ∀ z d, 0 ≤ channelRate A z d)
    (B : ℕ) {n : ℕ} (x : ShellRow n B) :
    (NaturalIndependentPaths.law A n).map (paths A (box B) (shellSites x)) =
      (uniformized A hA x).map (fun ω i t => uniformRows ω t i) := by
  let transpose : (ℝ≥0 → Fin n → ℤ) → (Fin n → ℝ≥0 → ℤ) := fun f i t => f t i
  have htrans : Measurable transpose :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (measurable_pi_apply t)
  rw [cutoff_paths_law_eq A B]
  have he := congrArg (fun η : Measure (ℝ≥0 → Fin n → ℤ) => η.map transpose)
    (cutoffRows_eval_eq_uniform A hA B x)
  rw [Measure.map_map htrans (cutoffRows_measurable A B x),
    Measure.map_map htrans (uniformRows_measurable n B)] at he
  exact he


abbrev LiveBox (R : Rates) (n B : ℕ) := {a : BoxConfig n B // validConfig R (boxConfig a)}

def safeBox (R : Rates) {n : ℕ} (B : ℕ) (a : Fin n → ℤ) : Prop :=
  validConfig R a ∧ ∀ i, a i ∈ box B

def liveEmbed {R : Rates} {n B : ℕ} (a : LiveBox R n B) : ShellRow n B :=
  BilateralKilledKarlinMcGregor.configEmbed (Nat.le_succ B) a.val

theorem liveEmbed_injective (R : Rates) (n B : ℕ) : Function.Injective (@liveEmbed R n B) :=
  (BilateralKilledKarlinMcGregor.configEmbed_injective (Nat.le_succ B)).comp Subtype.val_injective

@[simp] theorem shellSites_liveEmbed {R : Rates} {n B : ℕ} (a : LiveBox R n B) :
    shellSites (liveEmbed a) = boxConfig a.val :=
  BilateralKilledKarlinMcGregor.boxConfig_configEmbed (Nat.le_succ B) a.val

theorem safeBox_iff_range (R : Rates) {n B : ℕ} (z : ShellRow n B) :
    safeBox R B (shellSites z) ↔ z ∈ Set.range (@liveEmbed R n B) := by
  constructor
  · rintro ⟨hz,hbox⟩
    choose a ha using fun i => boxSite_surjective B (hbox i)
    have he : boxConfig a = shellSites z := funext ha
    refine ⟨⟨a,he ▸ hz⟩,?_⟩
    apply shellSites_injective n B
    rw [shellSites_liveEmbed,he]
  · rintro ⟨a,rfl⟩
    rw [shellSites_liveEmbed]
    exact ⟨a.property,fun i => boxSite_mem B (a.val i)⟩

theorem active_lattice (R : Rates) (dual : Bool) : (activeRates R dual).lattice = R.lattice := by
  cases dual <;> rfl

theorem boxConfig_injective (n B : ℕ) : Function.Injective (@boxConfig n B) := by
  intro x y h
  funext i
  exact boxSite_injective B (congrFun h i)

/-- The independent generator restricted to the ordered live chamber is
the source killed generator. Its diagonal keeps the box and wall losses. -/
theorem rowGenerator_live (R : Rates) (dual : Bool) {n B : ℕ} (a b : LiveBox R n B) :
    rowGenerator (activeRates R dual) n B (liveEmbed a) (liveEmbed b) =
      killedGenerator R dual n B a.val b.val := by
  let A := activeRates R dual
  let x := boxConfig a.val
  let y := boxConfig b.val
  have hlive (i : Fin n) : InLattice A.lattice (x i) := by
    rw [active_lattice]
    exact a.property.2 i
  have hw (i : Fin n) : x i ∈ box B := boxSite_mem B _
  have hdiag (i : Fin n) : (if liveEmbed a i = liveEmbed b i then (1 : ℝ) else 0) =
      DetStructures.delta (x i) (y i) := by
    have h : liveEmbed a i = liveEmbed b i ↔ x i = y i := by
      rw [← (boxSite_injective (B+1)).eq_iff]
      change shellSites (liveEmbed a) i = shellSites (liveEmbed b) i ↔ _
      rw [shellSites_liveEmbed,shellSites_liveEmbed]
    by_cases he : x i = y i <;> simp [h,DetStructures.delta,he]
  have hsite (i : Fin n) : oneGenerator A B (liveEmbed a i) (liveEmbed b i) =
      A.birth (x i) * (DetStructures.delta (x i + 1) (y i) -
        DetStructures.delta (x i) (y i)) +
      A.death (x i) * (DetStructures.delta (x i - 1) (y i) -
        DetStructures.delta (x i) (y i)) := by
    unfold oneGenerator NaturalDualFiniteLaw.actualGenerator
    rw [firstGenerator_eq_arrowGenerator,arrowGenerator_source _ _ (boxSite_mem (B+1) _)]
    have hx : boxSite (B+1) (liveEmbed a i) = x i := congrFun (shellSites_liveEmbed a) i
    have hy : boxSite (B+1) (liveEmbed b i) = y i := congrFun (shellSites_liveEmbed b) i
    have hr : channelRate (cutoff A B) (x i) .right = A.birth (x i) := by
      rw [cutoff_channelRate,ite_eq_left (hw i)]
      simp [channelRate,hlive i]
    have hd : channelRate (cutoff A B) (x i) .left = A.death (x i) := by
      rw [cutoff_channelRate,ite_eq_left (hw i)]
      simp [channelRate,hlive i]
    rw [hx,hy,hr,hd]
    simp only [DetStructures.delta]
    split_ifs <;> rfl
  change rowGenerator A n B (liveEmbed a) (liveEmbed b) = _
  unfold rowGenerator DetStructures.Path.ProductSemigroup.generator
  simp_rw [hdiag,hsite]
  have hs (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, DetStructures.delta (x j) (y j)) *
          (A.birth (x i) * (DetStructures.delta (x i+1) (y i) - DetStructures.delta (x i) (y i)) +
            A.death (x i) * (DetStructures.delta (x i-1) (y i) - DetStructures.delta (x i) (y i))) =
        A.birth (x i) * (DetStructures.delta (Function.update x i (x i+1)) y -
          DetStructures.delta x y) +
        A.death (x i) * (DetStructures.delta (Function.update x i (x i-1)) y -
          DetStructures.delta x y) := by
    have hself := KilledProduct.prod_delta_update x y i (x i)
    rw [Function.update_eq_self] at hself
    simp only [← KilledProduct.prod_delta_update x y i (x i+1),
      ← KilledProduct.prod_delta_update x y i (x i-1), ← hself]
    ring
  simp_rw [hs]
  have hne (i : Fin n) (d : ℤ) (hd : d ≠ 0) : Function.update x i (x i+d) ≠ x := by
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    omega
  by_cases hxy : a.val = b.val
  · have he : x=y := congrArg boxConfig hxy
    simp only [← he,DetStructures.delta,ite_true,ite_eq_right (hne _ 1 one_ne_zero),
      show ∀ i : Fin n, Function.update x i (x i-1) ≠ x by
        intro i; simpa only [sub_eq_add_neg] using hne i (-1) (by norm_num),
      ite_false,zero_sub,mul_neg,mul_one]
    unfold killedGenerator
    simp only [b.property,and_self,ite_true,hxy,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change -(A.birth (x i)) + -(A.death (x i)) = -(A.birth (y i) + A.death (y i))
    rw [← he]
    ring
  · have he : x ≠ y := (boxConfig_injective n B).ne hxy
    unfold killedGenerator
    simp only [a.property,b.property,and_self,ite_true,ite_eq_right hxy]
    apply Finset.sum_congr rfl
    intro i _
    simp only [DetStructures.delta,he,ite_false,sub_zero]
    by_cases hb : Function.update x i (x i+1)=y <;>
      by_cases hd : Function.update x i (x i-1)=y <;>
        simp [hb,hd,eq_comm (a := y),x,y,A] at *


theorem uniformized_box_event (R : Rates) {n B : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (b : LiveBox R n B) :
    (fun ω i u => @uniformRows n B ω u i) ⁻¹' observation (safeBox R B) t (boxConfig b.val) =
      DetStructures.Path.JointEvent (fun z => z ∈ Set.range (@liveEmbed R n B)) t (liveEmbed b) := by
  ext ω
  let f (s : ℝ) := shellSites (DetStructures.Path.timeState s ω)
  have hf : IsRightContinuous f := by
    intro s
    exact (continuous_of_discreteTopology : Continuous (@shellSites n B)).continuousAt.comp_continuousWithinAt
      ((DetStructures.Path.timeState_isCadlag ω).isRightContinuous s)
  change (fun i (u : ℝ≥0) => f u i) ∈ observation (safeBox R B) t (boxConfig b.val) ↔ _
  rw [observation_iff _ f hf t ht]
  change (shellSites (DetStructures.Path.timeState t ω) = boxConfig b.val ∧ _) ↔
    (DetStructures.Path.timeState t ω = liveEmbed b ∧ _)
  rw [← shellSites_liveEmbed b,(shellSites_injective n B).eq_iff]
  simp_rw [f,safeBox_iff_range R]

/-- Closed-interval independent finite-clock killing gives exactly the
literal killed-generator exponential. No rate bound is imposed on the
original array. The strict live condition excludes the half-line cemetery. -/
theorem safe_box_eq_exp (R : Rates) (hR : PositiveRates R) (dual : Bool) {n B : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : LiveBox R n B) :
    ((NaturalIndependentPaths.law (activeRates R dual) n).map
      (paths (activeRates R dual) (box B) (boxConfig a.val)))
      (observation (safeBox R B) t (boxConfig b.val)) =
      ENNReal.ofReal (NormedSpace.exp (t • killedGenerator R dual n B) a.val b.val) := by
  let A := activeRates R dual
  have hA := active_channel_nonneg R hR dual
  change ((NaturalIndependentPaths.law A n).map
    (paths A (box B) (boxConfig a.val))) _ = _
  rw [← shellSites_liveEmbed a,cutoff_paths_eq_uniform A hA B (liveEmbed a)]
  have hm : Measurable (fun ω i u => @uniformRows n B ω u i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun u =>
      (measurable_pi_apply i).comp ((measurable_pi_apply u).comp (uniformRows_measurable n B))
  rw [Measure.map_apply hm (measurableSet_observation _ _ _),uniformized_box_event R t ht b]
  let D : Matrix (LiveBox R n B) (LiveBox R n B) ℝ :=
    KilledProduct.restrictedMatrix (killedGenerator R dual n B) Subtype.val
  have hgen : rowClock A n B • (KilledProduct.restrictedMatrix (rowHolding A n B)
      (@liveEmbed R n B) - 1) = D := by
    ext i j
    have h := congrArg (fun M : Matrix (ShellRow n B) (ShellRow n B) ℝ =>
      M (liveEmbed i) (liveEmbed j)) (rowHolding_generator A n B)
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,
      (liveEmbed_injective R n B).eq_iff] at h
    rw [rowGenerator_live R dual] at h
    exact h
  have hfin := KilledProduct.finite_safe_exp (rowClock A n B) (rowClock_pos A n B)
    (rowHolding A n B) (rowHolding_probability A hA n B)
    (@liveEmbed R n B) (liveEmbed_injective R n B) t ht a b
  rw [hgen] at hfin
  have he := FiniteKarlinMcGregor.exp_restrict (killedGenerator R dual n B) D
    (Subtype.val : LiveBox R n B → BoxConfig n B) Subtype.val_injective
    (fun _ _ => rfl) (fun i k hk => by
      have hn : ¬ validConfig R (boxConfig k) :=
        fun h => hk ⟨⟨k,h⟩,rfl⟩
      simp [killedGenerator,hn]) t a b
  let ν := uniformized A hA (liveEmbed a)
  let E := DetStructures.Path.JointEvent (fun z => z ∈ Set.range (@liveEmbed R n B)) t (liveEmbed b)
  change ν.real E = _ at hfin
  rw [← he] at hfin
  change ν E = _
  exact (ENNReal.ofReal_toReal (measure_ne_top ν E)).symm.trans (congrArg ENNReal.ofReal hfin)

/-- For actual finite paths a terminal point in the source box certifies
there was no earlier spatial exit. Chamber killing remains mandatory. -/
theorem observation_valid_eq_safeBox (R A : Rates) {n : ℕ} (B : ℕ) (x y : Fin n → ℤ)
    (hy : ∀ i, y i ∈ box B) (t : ℝ) (ht : 0 ≤ t) :
    ((NaturalIndependentPaths.law A n).map (paths A (box B) x))
      (observation (validConfig R) t y) =
      ((NaturalIndependentPaths.law A n).map (paths A (box B) x))
        (observation (safeBox R B) t y) := by
  rw [Measure.map_apply (paths_measurable _ _ _) (measurableSet_observation _ _ _),
    Measure.map_apply (paths_measurable _ _ _) (measurableSet_observation _ _ _)]
  have hreg : ∀ᵐ ω ∂NaturalIndependentPaths.law A n, ∀ i : Fin n, NoSimultaneous A (ω i) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => law A) i).quasiMeasurePreserving.ae (ae_noSimultaneous A)
  apply measure_congr
  filter_upwards [hreg] with ω hω
  apply propext
  simp only [Set.mem_preimage,observation,Set.mem_ofPred_eq,safeBox]
  constructor
  · rintro ⟨he,hend,hq⟩
    have he' (i : Fin n) : finite A (box B) 0 t (x i) (ω i) = y i := by
      have hi := congrFun he i
      simpa only [paths,FiniteClockLocality.trajectory,Real.coe_toNNReal t ht] using hi
    have hb (i : Fin n) : ∀ u, 0 ≤ u → u ≤ t → finite A (box B) 0 u (x i) (ω i) ∈ box B :=
      (FiniteLyapunov.finite_survival_iff_stays (hω i) (box B) (x i) t ht).mp
        (he' i ▸ hy i)
    refine ⟨he,⟨hend,fun i => congrFun he i ▸ hy i⟩,fun q h0 hqt => ⟨hq q h0 hqt,?_⟩⟩
    intro i
    simpa only [paths,FiniteClockLocality.trajectory,Real.coe_toNNReal _ h0] using hb i q h0 hqt
  · rintro ⟨he,hend,hq⟩
    exact ⟨he,hend.1,fun q h0 hqt => (hq q h0 hqt).1⟩

/-- Source form with physical chamber endpoints. This is the safe event in
the original independent graphical law and the literal killed matrix. -/
theorem finite_observation_eq_finiteKilled (R : Rates) (hR : PositiveRates R) (dual : Bool)
    {n : ℕ} (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice n)
    (hx : ∀ i, chamberIntegers x i ∈ box B) (hy : ∀ i, chamberIntegers y i ∈ box B) :
    ((NaturalIndependentPaths.law (activeRates R dual) n).map
      (paths (activeRates R dual) (box B) (chamberIntegers x)))
      (observation (validConfig R) t (chamberIntegers y)) =
      ENNReal.ofReal (finiteKilled R dual B t x y) := by
  choose a ha using fun i => boxSite_surjective B (hx i)
  choose b hb using fun i => boxSite_surjective B (hy i)
  have hₐ : boxConfig a = chamberIntegers x := funext ha
  have hᵦ : boxConfig b = chamberIntegers y := funext hb
  have hv (z : Chamber R.lattice n) : validConfig R (chamberIntegers z) :=
    ⟨fun _ _ hij => z.property hij,fun i => (z.val i).property⟩
  rw [observation_valid_eq_safeBox R _ B _ _ hy t ht,
    FiniteKarlinMcGregor.finiteKilled_entry R dual B t x y a b ha hb,← hₐ,← hᵦ]
  exact safe_box_eq_exp R hR dual t ht ⟨a,hₐ ▸ hv x⟩ ⟨b,hᵦ ▸ hv y⟩

#print axioms cutoff_paths_eq_uniform
#print axioms rowGenerator_live
#print axioms safe_box_eq_exp
#print axioms observation_valid_eq_safeBox
#print axioms finite_observation_eq_finiteKilled

end KM.Graphical.IndependentKilledFinite
