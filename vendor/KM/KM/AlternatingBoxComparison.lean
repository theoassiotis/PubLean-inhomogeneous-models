module

public import KM.BoundedAlternating
public import KM.FiniteBoxComparison

/-! Exact finite-box exhaustion of the constructed finite-depth alternating
paths. This closes the minimal-kernel adapter; it does not construct an
infinite-depth law or prove projective consistency in depth. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators Matrix.Norms.Operator ENNReal
namespace KM.AlternatingBoxComparison
open BoundedAlternating

/-- All square-storage coordinates lie in the finite array box. -/
def boxSafe {d : ℕ} (B : ℕ) (a : KM.State d) : Prop := ∀ l i, a l i ≤ B

theorem unboxArray_injective (d B : ℕ) :
    Function.Injective (KM.unboxArray (d := d) (B := B)) := by
  intro a b h
  funext l i
  apply Fin.ext
  exact congrFun (congrFun h l) i

def safeArray {d : ℕ} (B : ℕ) (a : KM.ArrayBox d B) :
    {x : KM.State d // boxSafe B x} :=
  ⟨KM.unboxArray a, fun l i => Nat.le_of_lt_succ (a l i).isLt⟩

theorem safeArray_bijective (d B : ℕ) :
    Function.Bijective (safeArray (d := d) B) := by
  constructor
  · intro a b h
    exact unboxArray_injective d B (congrArg Subtype.val h)
  · intro a
    refine ⟨fun l i => ⟨a.val l i, Nat.lt_succ_of_le (a.property l i)⟩, ?_⟩
    apply Subtype.ext
    rfl

def safeEquiv (d B : ℕ) : KM.ArrayBox d B ≃ {a : KM.State d // boxSafe B a} :=
  Equiv.ofBijective (safeArray B) (safeArray_bijective d B)

def boxHolding (E : Environment) (d B : ℕ) : Matrix (KM.ArrayBox d B) (KM.ArrayBox d B) ℝ :=
  fun a b => holding E (KM.unboxArray a) (KM.unboxArray b)

theorem box_generator_eq (E : Environment) (d B : ℕ) :
    clock E d • (boxHolding E d B - 1) = KM.finiteArrayGenerator E.rates d B := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    boxHolding, KM.finiteArrayGenerator]
  rw [generator_eq_holding]
  congr 2
  simp [DetStructures.delta, (unboxArray_injective d B).eq_iff]

/-- Killed paths in the actual box equal its finite matrix exponential. -/
theorem pathLaw_box_eq_exp (E : Environment) (d B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (a b : KM.ArrayBox d B) :
    (pathLaw E (KM.unboxArray a)).real
      (DetStructures.Path.JointEvent (boxSafe B) t (KM.unboxArray b)) =
      NormedSpace.exp (t • KM.finiteArrayGenerator E.rates d B) a b := by
  rw [show KM.unboxArray a = (safeArray B a).val from rfl,
    show KM.unboxArray b = (safeArray B b).val from rfl,
    pathLaw_survival E (boxSafe B) t ht]
  have hp : DetStructures.poissonEvolution (clock E d)
      (fun x y : {a : KM.State d // boxSafe B a} => holding E x.val y.val)
      t (safeArray B a) (safeArray B b) =
      DetStructures.poissonEvolution (clock E d) (boxHolding E d B) t a b := by
    unfold DetStructures.poissonEvolution
    congr 1
    apply tsum_congr
    intro n
    congr 1
    exact FiniteBoxComparison.matrixPower_equiv _ (safeEquiv d B) n a b
  rw [hp, FiniteBoxComparison.poissonEvolution_finite, box_generator_eq]

theorem finitePushBlock_inside (E : Environment) (d B : ℕ) (t : ℝ)
    (a b : KM.ArrayBox d B) :
    KM.finitePushBlock E.rates B t (KM.unboxArray a) (KM.unboxArray b) =
      NormedSpace.exp (t • KM.finiteArrayGenerator E.rates d B) a b := by
  simp [KM.finitePushBlock, (unboxArray_injective d B).eq_iff, ite_and]

theorem finitePushBlock_zero_outside (E : Environment) {d : ℕ} (B : ℕ) (t : ℝ)
    (a b : KM.State d) (hout : ¬ boxSafe B a ∨ ¬ boxSafe B b) :
    KM.finitePushBlock E.rates B t a b = 0 := by
  unfold KM.finitePushBlock
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    rcases hout with hout | hout
    · exact False.elim (hout (ha ▸ (safeArray B x).property))
    · exact False.elim (hout (hb ▸ (safeArray B y).property))
  · rfl

/-- Finite comparison includes sources and endpoints outside the box. -/
theorem ofReal_finitePushBlock_eq_pathLaw_box (E : Environment) {d : ℕ} (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a b : KM.State d) :
    ENNReal.ofReal (KM.finitePushBlock E.rates B t a b) =
      pathLaw E a (DetStructures.Path.JointEvent (boxSafe B) t b) := by
  by_cases ha : boxSafe B a
  · by_cases hb : boxSafe B b
    · let x : KM.ArrayBox d B := fun l i => ⟨a l i, Nat.lt_succ_of_le (ha l i)⟩
      let y : KM.ArrayBox d B := fun l i => ⟨b l i, Nat.lt_succ_of_le (hb l i)⟩
      have hx : KM.unboxArray x = a := rfl
      have hy : KM.unboxArray y = b := rfl
      rw [← hx, ← hy, finitePushBlock_inside, ← pathLaw_box_eq_exp E d B t ht,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [finitePushBlock_zero_outside E B t a b (Or.inr hb), ENNReal.ofReal_zero]
      symm
      trans (pathLaw E a) ∅
      · apply measure_congr
        filter_upwards [] with ω
        apply propext
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hω
        have hs := hω.2 t ht le_rfl
        exact hb (hω.1 ▸ hs)
      · exact measure_empty
  · rw [finitePushBlock_zero_outside E B t a b (Or.inl ha), ENNReal.ofReal_zero]
    symm
    trans (pathLaw E a) ∅
    · apply measure_congr
      filter_upwards [pathLaw_ae_start E a] with ω hstart
      apply propext
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have hs := hω.2 0 le_rfl ht
      exact ha (hstart ▸ hs)
    · exact measure_empty

/-- Every clock sample visits only finitely many finite arrays on a compact
time interval, including the fallback path for an invalid clock sample. -/
theorem process_locally_bounded {d : ℕ} (ω : Sample d) (t : ℝ) :
    ∃ B : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ t → boxSafe B (process s ω) := by
  let f : ℕ → ℕ := fun k => Finset.univ.sup
    (fun p : Fin d × Fin d => ω.2 k p.1 p.2)
  have hf (k : ℕ) (l i : Fin d) : ω.2 k l i ≤ f k :=
    Finset.le_sup (f := fun p : Fin d × Fin d => ω.2 k p.1 p.2) (Finset.mem_univ (l, i))
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · let B := (Finset.range (DetStructures.Path.Clock.count t ω.1 + 1)).sup f
    refine ⟨B, ?_⟩
    intro s hs hst l i
    have hc := DetStructures.Path.Clock.count_mono hG hs hst
    have hmem : DetStructures.Path.Clock.count s ω.1 ∈
        Finset.range (DetStructures.Path.Clock.count t ω.1 + 1) := by simp; omega
    have hbound := (hf (DetStructures.Path.Clock.count s ω.1) l i).trans
      (Finset.le_sup (f := f) hmem)
    simpa only [process, DetStructures.Path.timeState, ite_eq_left hG] using hbound
  · refine ⟨f 0, ?_⟩
    intro s hs hst l i
    simpa only [process, DetStructures.Path.timeState, ite_eq_right hG] using hf 0 l i

theorem jointEvent_box_monotone {d : ℕ} (t : ℝ) (b : KM.State d) :
    Monotone (fun B => DetStructures.Path.JointEvent (boxSafe B) t b) := by
  intro B C hBC ω hω
  refine ⟨hω.1, ?_⟩
  intro s hs hst l i
  exact (hω.2 s hs hst l i).trans hBC

/-- Exhaustion is pointwise: no cemetery or absorption qualification is needed
for the actual natural-number array state space. -/
theorem jointEvent_box_exhaustion {d : ℕ} (t : ℝ) (b : KM.State d) :
    (⋃ B : ℕ, DetStructures.Path.JointEvent (boxSafe B) t b) =
      {ω : Sample d | process t ω = b} := by
  ext ω
  constructor
  · intro hω
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hω
    exact hB.1
  · intro hend
    obtain ⟨B, hB⟩ := process_locally_bounded ω t
    exact Set.mem_iUnion.mpr ⟨B, hend, hB⟩

theorem pathLaw_endpoint (E : Environment) {d : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (a b : KM.State d) : pathLaw E a {ω | process t ω = b} =
      ENNReal.ofReal (BoundedAlternating.kernel E d t a b) := by
  have h := pathLaw_fdd E a (n := 0) (fun _ => ⟨t, ht⟩)
    (fun _ _ _ => le_refl _) (fun _ => b)
  have he : {ω : Sample d | (fun _ : Fin 1 => process t ω) = (fun _ => b)} =
      {ω | process t ω = b} := by
    ext ω
    constructor
    · intro he
      exact congrFun he 0
    · intro he
      exact funext (fun _ => he)
  change (pathLaw E a) {ω | (fun _ : Fin 1 => process t ω) = (fun _ => b)} =
    ENNReal.ofReal (DetStructures.fdd (BoundedAlternating.kernel E d) (DetStructures.delta a)
      (fun _ : Fin 1 => t) (fun _ => b)) at h
  rw [he] at h
  simpa only [DetStructures.Path.fdd_delta, Fin.prod_univ_zero, mul_one] using h

                                                                         
                                                                              
theorem kernel_eq_pushBlockMass (E : Environment) {d : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : KM.State d) :
    ENNReal.ofReal (BoundedAlternating.kernel E d t a b) = KM.pushBlockMass E.rates t a b := by
  unfold KM.pushBlockMass
  simp_rw [ofReal_finitePushBlock_eq_pathLaw_box E _ t ht a b]
  rw [← (jointEvent_box_monotone t b).measure_iUnion,
    jointEvent_box_exhaustion, pathLaw_endpoint E t ht]

                                                                         
theorem pathLaw_endpoint_eq_pushBlockMass (E : Environment) {d : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : KM.State d) :
    pathLaw E a {ω | process t ω = b} = KM.pushBlockMass E.rates t a b := by
  rw [pathLaw_endpoint E t ht, kernel_eq_pushBlockMass E t ht]

theorem pushBlockMass_finite (E : Environment) {d : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a b : KM.State d) :
    KM.pushBlockMass E.rates t a b ≠ ∞ := by
  rw [← kernel_eq_pushBlockMass E t ht]
  exact ENNReal.ofReal_ne_top

/-- No mass escapes the increasing array boxes at finite depth. -/
theorem pushBlockMass_sum_one (E : Environment) {d : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (a : KM.State d) :
    ∑' b : KM.State d, KM.pushBlockMass E.rates t a b = 1 := by
  have hp := DetStructures.poissonEvolution_countingProbability
    (holding_countingProbability E) (clock E d) t (mul_nonneg (clock_pos E d).le ht) a
  simp_rw [← kernel_eq_pushBlockMass E t ht a]
  unfold BoundedAlternating.kernel
  rw [← ENNReal.ofReal_tsum_of_nonneg hp.1 hp.2.1, hp.2.2, ENNReal.ofReal_one]

/-- The uniformized array kernel equals the minimal push-block kernel. -/
theorem kernel_matches_minimal (E : Environment) : KernelMatchesMinimalTarget E := by
  intro d t ht a b ha hb
  exact kernel_eq_pushBlockMass E t ht a b

#print axioms pathLaw_box_eq_exp
#print axioms ofReal_finitePushBlock_eq_pathLaw_box
#print axioms jointEvent_box_exhaustion
#print axioms kernel_eq_pushBlockMass
#print axioms pushBlockMass_sum_one
#print axioms kernel_matches_minimal
end KM.AlternatingBoxComparison
