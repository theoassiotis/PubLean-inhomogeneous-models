module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The product law is extremal among exchangeable laws. The proof uses
the strong law for disjoint blocks. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KM.ExchangeableProduct

/-- Invariance under every finite permutation of coordinates. -/
def Exchangeable {α : Type*} [MeasurableSpace α] (ν : Measure (ℕ → α)) : Prop :=
  ∀ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite →
    ν.map (fun x i => x (σ i)) = ν

/-- Absolute continuity with respect to an i.i.d. law fixes the common
coordinate marginal of a law whose coordinate marginals agree. -/
private theorem map_eval_zero_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure (ℕ → α)) [IsProbabilityMeasure ν]
    (hac : ν ≪ Measure.infinitePi (fun _ : ℕ => μ))
    (heq : ∀ i : ℕ, ν.map (fun x => x i) = ν.map (fun x => x 0)) :
    ν.map (fun x => x 0) = μ := by
  ext s hs
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let indicator : α → ℝ := s.indicator (fun _ => 1)
  let X (i : ℕ) (x : ℕ → α) : ℝ := indicator (x i)
  have hmeas : Measurable indicator := measurable_const.indicator hs
  have hXm (i : ℕ) : Measurable (X i) := hmeas.comp (measurable_pi_apply i)
  have hX0 (i : ℕ) (x : ℕ → α) : 0 ≤ X i x := by
    by_cases hx : x i ∈ s <;> simp [X, indicator, hx]
  have hX1 (i : ℕ) (x : ℕ → α) : X i x ≤ 1 := by
    by_cases hx : x i ∈ s <;> simp [X, indicator, hx]
  have hi (κ : Measure (ℕ → α)) [IsFiniteMeasure κ] (i : ℕ) : Integrable (X i) κ :=
    Integrable.of_bound (hXm i).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hX0 i x)] using hX1 i x)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ : ℕ => indicator) (fun _ => hmeas)
  have hPx (i : ℕ) : P.map (X i) = μ.map indicator := by
    rw [show X i = indicator ∘ fun x => x i from rfl,
      ← Measure.map_map hmeas (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, (hPx i).trans (hPx 0).symm⟩
  let A (n : ℕ) (x : ℕ → α) : ℝ := (∑ i ∈ Finset.range n, X i x) / n
  let c : ℝ := ∫ x, X 0 x ∂P
  have halim : ∀ᵐ x ∂ν, Tendsto (fun n => A n x) atTop (𝓝 c) :=
    hac (strong_law_ae_real X (hi P 0) (fun i j hij => hind.indepFun hij) hident)
  have ham (n : ℕ) : Measurable (A n) := by
    unfold A
    exact (Finset.measurable_fun_sum _ (fun i _ => hXm i)).div_const _
  have hab (n : ℕ) (x : ℕ → α) : ‖A n x‖ ≤ 1 := by
    have hAn : 0 ≤ A n x :=
      div_nonneg (Finset.sum_nonneg fun i _ => hX0 i x) (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hAn]
    by_cases hn : n = 0
    · simp [A, hn]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
      calc
        (∑ i ∈ Finset.range n, X i x) ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hX1 i x
        _ = 1 * (n : ℝ) := by simp
  have hintLim : Tendsto (fun n => ∫ x, A n x ∂ν) atTop (𝓝 c) := by
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ => c) (fun _ => 1)
      (fun n => (ham n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hab n)) halim
  have hsameInt (i : ℕ) : (∫ x, X i x ∂ν) = ∫ x, X 0 x ∂ν := by
    change (∫ x, indicator (x i) ∂ν) = ∫ x, indicator (x 0) ∂ν
    rw [← integral_map (measurable_pi_apply i).aemeasurable hmeas.aestronglyMeasurable,
      ← integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable, heq]
  have hmean : (fun n => ∫ x, A n x ∂ν) =ᶠ[atTop] (fun _ => ∫ x, X 0 x ∂ν) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change (∫ x, (∑ i ∈ Finset.range n, X i x) / (n : ℝ) ∂ν) = _
    rw [integral_div, integral_finsetSum _ (fun i _ => hi ν i)]
    simp only [hsameInt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (show n ≠ 0 by omega))
  have hfirst : (∫ x, X 0 x ∂ν) = c := tendsto_nhds_unique
    ((tendsto_congr' hmean).2 tendsto_const_nhds) hintLim
  change (∫ x, indicator (x 0) ∂ν) = ∫ x, indicator (x 0) ∂P at hfirst
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable,
    ← integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable,
    Measure.infinitePi_map_eval] at hfirst
  simp only [indicator, integral_indicator_const _ hs, smul_eq_mul, mul_one] at hfirst
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hfirst

/-- The length-k block beginning at coordinate i*k. -/
def block {α : Type*} (k i : ℕ) (x : ℕ → α) : Fin k → α :=
  fun j => x (i * k + j.val)

theorem measurable_block {α : Type*} [MeasurableSpace α] (k i : ℕ) :
    Measurable (block (α := α) k i) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

private theorem map_blocks_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) [NeZero k] :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun x i => block k i x) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin k => μ)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin k => α) (Nat.divModEquiv k)
  let c := MeasurableEquiv.curry ℕ (Fin k) α
  have hblock : (fun (x : ℕ → α) i => block k i x) = c ∘ e := by
    funext x i j
    simp [c, e, block, MeasurableEquiv.coe_curry, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft']
  rw [hblock]
  rw [← Measure.map_map c.measurable e.measurable]
  rw [show (Measure.infinitePi (fun _ : ℕ => μ)).map e =
        Measure.infinitePi (fun _ : ℕ × Fin k => μ) from
      Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin k => μ) (Nat.divModEquiv k)]
  exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin k) => μ)

private theorem map_blocks_eq {α : Type*} [MeasurableSpace α]
    {ν : Measure (ℕ → α)} (hν : Exchangeable ν) (k : ℕ) [NeZero k] (i : ℕ) :
    ν.map (block k i) = ν.map (block k 0) := by
  classical
  let e := Nat.divModEquiv k
  let σ : Equiv.Perm ℕ := e.trans
    ((Equiv.prodCongr (Equiv.swap 0 i) (Equiv.refl (Fin k))).trans e.symm)
  have hσ : {j | σ j ≠ j}.Finite := by
    refine ((finite_range (fun j : Fin k => e.symm (0, j))).union
      (finite_range (fun j : Fin k => e.symm (i, j)))).subset ?_
    intro j hj
    by_contra h
    have h0 : (e j).1 ≠ 0 := by
      intro he
      exact h (Or.inl ⟨(e j).2, by simp [← he]⟩)
    have hi : (e j).1 ≠ i := by
      intro he
      exact h (Or.inr ⟨(e j).2, by simp [← he]⟩)
    have hswap : Equiv.prodCongr (Equiv.swap 0 i) (Equiv.refl (Fin k)) (e j) = e j :=
      Prod.ext (Equiv.swap_apply_of_ne_of_ne h0 hi) rfl
    have : σ j = j := by
      simp only [σ, Equiv.trans_apply, hswap, Equiv.symm_apply_apply]
    exact hj this
  have hblock : block (α := α) k i =
      block k 0 ∘ (fun x j => x (σ j)) := by
    funext x j
    change x (e.symm (i, j)) = x (σ (e.symm (0, j)))
    simp [σ]
  rw [hblock, ← Measure.map_map (measurable_block k 0)
    (measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)), hν σ hσ]

/-- An exchangeable probability absolutely continuous with respect to an
i.i.d. probability is that i.i.d. probability. -/
theorem eq_infinitePi_of_exchangeable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure (ℕ → α)) [IsProbabilityMeasure ν]
    (hac : ν ≪ Measure.infinitePi (fun _ : ℕ => μ))
    (hν : Exchangeable ν) :
    ν = Measure.infinitePi (fun _ : ℕ => μ) := by
  have hprefix (k : ℕ) [NeZero k] :
      ν.map (block k 0) = Measure.infinitePi (fun _ : Fin k => μ) := by
    let B (x : ℕ → α) (i : ℕ) := block k i x
    have hB : Measurable B := measurable_pi_iff.2 fun i => measurable_block k i
    have : IsProbabilityMeasure (ν.map B) :=
      (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
    have hmap := hac.map hB
    rw [map_blocks_infinitePi] at hmap
    have heval (i : ℕ) : (ν.map B).map (fun x => x i) = ν.map (block k i) :=
      Measure.map_map (measurable_pi_apply i) hB
    rw [← heval 0]
    exact map_eval_zero_eq _ _ hmap (fun i => by
      rw [heval, heval]
      exact map_blocks_eq hν k i)
  refine Measure.eq_infinitePi (fun _ => μ) (fun s t ht => ?_)
  let k := s.sup id + 1
  have : NeZero k := ⟨Nat.succ_ne_zero _⟩
  let A : Set (Fin k → α) := Set.univ.pi (fun j => if j.val ∈ s then t j.val else Set.univ)
  have hA : MeasurableSet A := .univ_pi fun j => by
    split_ifs <;> simp [ht]
  have hpre : block k 0 ⁻¹' A = Set.pi (s : Set ℕ) t := by
    ext x
    simp only [mem_preimage, A, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe, block, zero_mul, zero_add]
    constructor
    · intro h i hi
      have hik : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      simpa [hi] using h ⟨i, hik⟩
    · intro h j
      split_ifs with hj
      · exact h j.val hj
      · exact mem_univ _
  have hprod :
      (Measure.infinitePi (fun _ : ℕ => μ)).map (block k 0) =
        Measure.infinitePi (fun _ : Fin k => μ) := by
    rw [show block (α := α) k 0 = (fun x : ℕ → Fin k → α => x 0) ∘
      (fun x i => block k i x) from rfl,
      ← Measure.map_map (measurable_pi_apply 0)
        (measurable_pi_iff.2 fun i => measurable_block k i),
      map_blocks_infinitePi, Measure.infinitePi_map_eval]
  have h := congrArg (fun (η : Measure (Fin k → α)) => η A) ((hprefix k).trans hprod.symm)
  rw [Measure.map_apply (measurable_block k 0) hA,
    Measure.map_apply (measurable_block k 0) hA, hpre, Measure.infinitePi_pi _ (fun j _ => ht j)] at h
  exact h

end KM.ExchangeableProduct
