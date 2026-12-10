module

public import KM.Graphical.BlockRawKernel
public import KM.Graphical.LocalJumpLaw

/-! Quiet clocks give explicit near-zero lower bounds for both raw block
kernels and uniform survival bounds on every finite set of lower-row states.
Rates are the active arrows, including the killed dual's left jump at zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BlockRawKernel

open BlockKernels BlockFlowProbability BlockFlowDifferences LocalJumpLaw ClockIncrements
  InfiniteFlow NaturalProperFlow DetStructures.Path.Clock

private theorem channelRate_active_nonneg (R : Rates) (hR : PositiveRates R)
    (dual : Bool) (x : ℤ) (dir : Direction) : 0 ≤ channelRate (activeRates R dual) x dir := by
  cases dual with
  | false =>
    change 0 ≤ channelRate R x dir
    by_cases hx : InLattice R.lattice x
    · rw [channelRate.eq_def, ite_eq_left hx]
      cases dir with
      | right => exact (hR.1 x hx).le
      | left =>
        by_cases h0 : R.lattice = .halfLine ∧ x = 0
        · rw [h0.2, hR.2.2 h0.1]
        · exact (hR.2.1 x hx (by cases hl : R.lattice <;> simp_all)).le
    · simp [channelRate.eq_def, hx]
  | true =>
    change 0 ≤ channelRate (dualRates R) x dir
    by_cases hx : InLattice R.lattice x
    · have hd : InLattice (dualRates R).lattice x := hx
      rw [channelRate.eq_def, ite_eq_left hd]
      cases dir with
      | left => exact (hR.1 x hx).le
      | right =>
        have hsucc : InLattice R.lattice (x+1) := hx.imp_right (by omega)
        have ht : R.lattice = .bilateral ∨ x+1 ≠ 0 := hx.imp_right (by omega)
        exact (hR.2.1 (x+1) hsucc ht).le
    · have hd : ¬ InLattice (dualRates R).lattice x := hx
      simp [channelRate.eq_def, hd]

def quietChannels (S : Finset ℤ) : Finset Channel := S.product Finset.univ

/-- Sum of rates of all outgoing actual arrows from a finite set of sites. -/
def quietRate (A : Rates) (S : Finset ℤ) : ℝ :=
  ∑ c ∈ quietChannels S, channelRate A c.1 c.2

theorem quietRate_nonneg (R : Rates) (hR : PositiveRates R) (dual : Bool) (S : Finset ℤ) :
    0 ≤ quietRate (activeRates R dual) S :=
  Finset.sum_nonneg fun c _ => channelRate_active_nonneg R hR dual c.1 c.2

private def quietEvent (A : Rates) (S : Finset ℤ) (t : ℝ) : Set Sample :=
  {ω | ∀ c ∈ quietChannels S, channelCount A t c ω = 0}

private theorem quietEvent_mass (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (S : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) :
    law (activeRates R dual) (quietEvent (activeRates R dual) S t) =
      ENNReal.ofReal (Real.exp (-quietRate (activeRates R dual) S * t)) := by
  have H := finite_channelCount_mass (activeRates R dual) t ht (quietChannels S) (fun _ => 0)
    (fun c _ => channelRate_active_nonneg R hR dual c.1 c.2)
  rw [quietEvent, H]
  simp only [mass, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  simp only [quietRate, neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]

private theorem flow_eq_self_of_quietEvent {A : Rates} {S : Finset ℤ} {t : ℝ}
    {ω : Sample} (hω : NoSimultaneous A ω) (hQ : ω ∈ quietEvent A S t)
    {x : ℤ} (hx : x ∈ S) : flow A 0 t x ω = x := by
  apply flow_eq_self_of_noOutgoing hω
  apply quietAt_noOutgoing
  exact ⟨hQ (x,.right) (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩),
    hQ (x,.left) (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)⟩

/-- The finite sites needed by the original forward clock and its inverse
cut at the initial pair. -/
def upQuietSites {R : Rates} {n : ℕ} (a : UpState R n) : Finset ℤ :=
  (Finset.univ.image (rowInt a.x)) ∪ (Finset.univ.image (rowInt a.y)) ∪
    (Finset.univ.image fun j => rowInt a.y j + 1)

/-- The same-size inverse cut uses the other neighbour, including the
frozen site −1 if the original lower row occupies zero. -/
def sameQuietSites {R : Rates} {n : ℕ} (a : SameState R n) : Finset ℤ :=
  (Finset.univ.image (rowInt a.x)) ∪ (Finset.univ.image (rowInt a.y)) ∪
    (Finset.univ.image fun j => rowInt a.y j - 1)

/-- Explicit, state-dependent quiet mass on the upward pair diagonal. -/
theorem upRow_quiet_bound (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-quietRate R (upQuietSites a) * t)) ≤
      upRow R hA t (some a) (some a) := by
  have hq := quietEvent_mass R hA.1 false (upQuietSites a) t t.property
  change law R (quietEvent R (upQuietSites a) t) =
    ENNReal.ofReal (Real.exp (-quietRate R (upQuietSites a) * t)) at hq
  rw [← hq, upRow_live, ofReal_upKernel_eq_upJointMass R hA, upJointMass,
    div_self (upWeight_pos R hA.1 a).ne', ENNReal.ofReal_one, one_mul]
  apply measure_mono_ae
  filter_upwards [ae_admissible_properGood R hA, ae_noSimultaneous R] with ω hg hω hQ
  have hf (x : ℤ) (hx : x ∈ upQuietSites a) : flow R 0 t x ω = x :=
    flow_eq_self_of_quietEvent hω hQ hx
  refine (upEvent_iff hg 0 t le_rfl t.property a a).2 ⟨?_, ?_⟩
  · exact fun i => hf (rowInt a.x i) (by simp [upQuietSites])
  · intro j
    rw [hf (rowInt a.y j) (by simp [upQuietSites]),
      hf (rowInt a.y j + 1) (by simp [upQuietSites])]
    omega

/-- Explicit, state-dependent quiet mass on the same-size pair diagonal. -/
theorem sameRow_quiet_bound (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-quietRate (dualRates R) (sameQuietSites a) * t)) ≤
      sameRow R hA t (some a) (some a) := by
  have hq := quietEvent_mass R hA.1 true (sameQuietSites a) t t.property
  change law (dualRates R) (quietEvent (dualRates R) (sameQuietSites a) t) =
    ENNReal.ofReal (Real.exp (-quietRate (dualRates R) (sameQuietSites a) * t)) at hq
  rw [← hq, sameRow_live, ofReal_sameKernel_eq_sameJointMass R hA, sameJointMass,
    div_self (sameWeight_pos R hA.1 a).ne', ENNReal.ofReal_one, one_mul]
  apply measure_mono_ae
  filter_upwards [DualInfimumProper.ae_dual_properGood R hA, ae_noSimultaneous (dualRates R)] with ω hg hω hQ
  have hf (x : ℤ) (hx : x ∈ sameQuietSites a) : flow (dualRates R) 0 t x ω = x :=
    flow_eq_self_of_quietEvent hω hQ hx
  refine (sameEvent_iff hg 0 t le_rfl t.property a a).2 ⟨?_, ?_⟩
  · exact fun i => hf (rowInt a.x i) (by simp [sameQuietSites])
  · intro j
    rw [hf (rowInt a.y j) (by simp [sameQuietSites]),
      hf (rowInt a.y j - 1) (by simp [sameQuietSites])]
    omega

/-- For either parity, the actual killed lower row can stay quietly in
its starting live state over any specified finite duration. -/
theorem lowerRow_quiet_bound (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (a : Chamber R.lattice n) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-quietRate (activeRates R dual)
      (Finset.univ.image (rowInt a)) * t)) ≤ lowerRow R hA dual t (some a) (some a) := by
  let A := activeRates R dual
  rw [← quietEvent_mass R hA.1 dual (Finset.univ.image (rowInt a)) t t.property]
  change law A (quietEvent A (Finset.univ.image (rowInt a)) t) ≤ ENNReal.ofReal (kmDet R dual t a a)
  rw [← SharedKMCoupling.endpoint_eq_kmDet R hA dual a a t t.property]
  apply measure_mono_ae
  filter_upwards [ae_noSimultaneous A] with ω hω hQ
  funext i
  exact flow_eq_self_of_quietEvent hω hQ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)

/-- Survival is uniformly bounded away from zero for every finite set of
lower states and all durations through the given horizon. -/
theorem lowerRow_uniform_survival (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (B : Finset (Chamber R.lattice n)) (T : ℝ≥0) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ a ∈ B, ∀ t : ℝ≥0, t ≤ T →
      δ ≤ ∑' b, lowerRow R hA dual t (some a) (some b) := by
  let C := ∑ a ∈ B, quietRate (activeRates R dual) (Finset.univ.image (rowInt a))
  refine ⟨ENNReal.ofReal (Real.exp (-C * T)), ENNReal.ofReal_pos.mpr (Real.exp_pos _), ?_⟩
  intro a ha t ht
  have hC : quietRate (activeRates R dual) (Finset.univ.image (rowInt a)) ≤ C :=
    Finset.single_le_sum (f := fun x => quietRate (activeRates R dual) (Finset.univ.image (rowInt x)))
      (fun x _ => quietRate_nonneg R hA.1 dual _) ha
  have hprod : quietRate (activeRates R dual) (Finset.univ.image (rowInt a)) * (t:ℝ) ≤ C*T :=
    mul_le_mul hC (by exact_mod_cast ht) t.property
      ((quietRate_nonneg R hA.1 dual _).trans hC)
  have hexp : -C * (T:ℝ) ≤ -quietRate (activeRates R dual)
      (Finset.univ.image (rowInt a)) * (t:ℝ) := by linarith
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)).trans
    ((lowerRow_quiet_bound R hA dual a t).trans
      (ENNReal.le_tsum (f := fun b => lowerRow R hA dual t (some a) (some b)) a))

end KM.Graphical.BlockRawKernel
