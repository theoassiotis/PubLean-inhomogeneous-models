module

public import KM.ExchangeableProduct
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! A probability law is determined by its finite prefixes. Consistent
prefix laws have a probability extension via the corresponding conditional
kernels. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace KM.PrefixProbability

variable {α : Type*} [MeasurableSpace α]

abbrev Prefix (α : Type*) (n : ℕ) := (i : Finset.Iic n) → α

theorem ext_prefix {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n, μ.map (frestrictLe n) = ν.map (frestrictLe n)) : μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℕ => ν.map I.restrict) ?_ (fun _ => rfl)
  intro I
  have hcomp : I.restrict (π := fun _ => α) =
      restrict₂ I.subset_Iic_sup_id ∘ frestrictLe (I.sup id) :=
    (restrict₂_comp_restrict I.subset_Iic_sup_id).symm
  rw [hcomp, ← Measure.map_map (measurable_restrict₂ _) (measurable_frestrictLe _), h,
    Measure.map_map (measurable_restrict₂ _) (measurable_frestrictLe _)]
  exact congrArg (fun f => ν.map f) hcomp.symm

/-- Adjacent pushforward consistency of the finite-prefix probabilities. -/
def Consistent (P : (n : ℕ) → Measure (Prefix α n)) : Prop :=
  ∀ n, (P (n + 1)).map (frestrictLe₂ (π := fun _ => α) (Nat.le_succ n)) = P n

section Extension

variable [StandardBorelSpace α] [Nonempty α]

def stepKernel (P : (n : ℕ) → Measure (Prefix α n)) [∀ n, IsProbabilityMeasure (P n)]
    (n : ℕ) : Kernel (Prefix α n) α :=
  condDistrib (fun x => x ⟨n + 1, mem_Iic.mpr le_rfl⟩) (frestrictLe₂ (π := fun _ => α) (Nat.le_succ n))
    (P (n + 1))

instance (P : (n : ℕ) → Measure (Prefix α n)) [∀ n, IsProbabilityMeasure (P n)]
    (n : ℕ) : IsMarkovKernel (stepKernel P n) := by
  unfold stepKernel
  infer_instance

def extension (P : (n : ℕ) → Measure (Prefix α n)) [∀ n, IsProbabilityMeasure (P n)] :
    Measure (ℕ → α) :=
  Kernel.traj (X := fun _ => α) (stepKernel P) 0 ∘ₘ P 0

instance (P : (n : ℕ) → Measure (Prefix α n)) [∀ n, IsProbabilityMeasure (P n)] :
    IsProbabilityMeasure (extension P) := by
  unfold extension
  infer_instance

private theorem partialTraj_succ_comp (P : (n : ℕ) → Measure (Prefix α n))
    [∀ n, IsProbabilityMeasure (P n)] (hP : Consistent P) (n : ℕ) :
    Kernel.partialTraj (X := fun _ => α) (stepKernel P) n (n+1) ∘ₘ P n = P (n+1) := by
  let r : Prefix α (n+1) → Prefix α n := frestrictLe₂ (π := fun _ => α) n.le_succ
  let a : Prefix α (n+1) → α := fun x => x ⟨n+1, mem_Iic.mpr le_rfl⟩
  have hr : Measurable r := measurable_frestrictLe₂ _
  have ha : Measurable a := measurable_pi_apply _
  have hj : Measurable (IicProdIoc (X := fun _ => α) n (n+1)) :=
    measurable_IicProdIoc
  have hs : Measurable (MeasurableEquiv.piSingleton (X := fun _ => α) n) :=
    (MeasurableEquiv.piSingleton n).measurable
  have hpair : P n ⊗ₘ stepKernel P n = (P (n+1)).map (fun x => (r x, a x)) := by
    unfold stepKernel
    rw [← hP n]
    exact compProd_map_condDistrib hr.aemeasurable ha.aemeasurable
  rw [Kernel.partialTraj_succ_self, ← Measure.map_comp _ _ hj, ← Measure.compProd_eq_comp_prod,
    Measure.compProd_map hs, hpair]
  have hps : Measurable (Prod.map (id : Prefix α n → Prefix α n) (MeasurableEquiv.piSingleton (X := fun _ => α) n)) :=
    measurable_id.prodMap hs
  rw [Measure.map_map hj hps, Measure.map_map (hj.comp hps) (hr.prodMk ha)]
  trans (P (n+1)).map id
  · apply congrArg (fun f => (P (n+1)).map f)
    funext x i
    change IicProdIoc (X := fun _ => α) n (n+1)
      (r x, MeasurableEquiv.piSingleton (X := fun _ => α) n (a x)) i = x i
    by_cases hi : i.val ≤ n
    · simp [IicProdIoc_def, frestrictLe₂, r, hi]
    · have hlast : i.val = n + 1 := by
        have := mem_Iic.mp i.property
        omega
      simp [IicProdIoc_def, MeasurableEquiv.piSingleton, a, hlast]
      exact congrArg x (Subtype.ext hlast.symm)
  · exact Measure.map_id

theorem map_extension (P : (n : ℕ) → Measure (Prefix α n))
    [∀ n, IsProbabilityMeasure (P n)] (hP : Consistent P) (n : ℕ) :
    (extension P).map (frestrictLe n) = P n := by
  rw [extension, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe]
  induction n with
  | zero => rw [Kernel.partialTraj_self, Measure.id_comp]
  | succ n ih =>
    rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le n), ← Measure.comp_assoc, ih]
    exact partialTraj_succ_comp P hP n

end Extension

/-- A law with symmetric prefix marginals is exchangeable. -/
theorem exchangeable_of_prefix (μ : Measure (ℕ → α)) [IsFiniteMeasure μ]
    (hP : ∀ n (τ : Equiv.Perm (Finset.Iic n)),
      (μ.map (frestrictLe n)).map (fun x i => x (τ i)) = μ.map (frestrictLe n)) :
    ExchangeableProduct.Exchangeable μ := by
  intro σ hσ
  let f (x : ℕ → α) (i : ℕ) := x (σ i)
  have hf : Measurable f := measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  change μ.map f = μ
  apply ext_prefix
  intro n
  let m := max n (hσ.toFinset.sup id)
  have hnm : n ≤ m := le_max_left _ _
  have hfix (i : ℕ) (hi : m < i) : σ i = i := by
    by_contra h
    have hm : i ≤ m :=
      (Finset.le_sup (f := id) (hσ.mem_toFinset.2 h)).trans (le_max_right _ _)
    exact (not_le_of_gt hi) hm
  have hmem (i : ℕ) : i ∈ Iic m ↔ σ i ∈ Iic m := by
    simp only [mem_Iic]
    constructor
    · intro hi
      by_contra h
      have : σ (σ i) = σ i := hfix _ (lt_of_not_ge h)
      have he : σ i = i := σ.injective this
      exact h (he.symm ▸ hi)
    · intro hi
      by_contra h
      have he : σ i = i := hfix _ (lt_of_not_ge h)
      exact h (he ▸ hi)
  let τ : Equiv.Perm (Finset.Iic m) := σ.subtypeEquiv hmem
  let g (x : Prefix α m) (i : Iic m) := x (τ i)
  have hg : Measurable g := measurable_pi_iff.2 fun i => measurable_pi_apply (τ i)
  have hcomm : (frestrictLe (π := fun _ => α) m) ∘ f = g ∘ frestrictLe m := rfl
  have hlarge : (μ.map f).map (frestrictLe m) = μ.map (frestrictLe m) := by
    rw [Measure.map_map (measurable_frestrictLe _) hf, hcomm,
      ← Measure.map_map hg (measurable_frestrictLe _)]
    exact hP m τ
  have hr : Measurable (frestrictLe₂ (π := fun _ => α) hnm) := measurable_frestrictLe₂ _
  have hm : Measurable (frestrictLe (π := fun _ => α) m) := measurable_frestrictLe m
  rw [← frestrictLe₂_comp_frestrictLe (π := fun _ => α) hnm,
    ← Measure.map_map hr hm, ← Measure.map_map hr hm, hlarge]

end KM.PrefixProbability
