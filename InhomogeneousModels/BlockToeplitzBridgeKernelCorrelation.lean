module

public import InhomogeneousModels.BlockToeplitzBridgeKernel

/-! The inclusion determinant (141) on the unbounded source site space.
The finite-window bridge accounts for every history of nonzero weight. -/

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InhomogeneousModels.BlockToeplitzBridge

open BlockToeplitz
open DetStructures.EynardMehta (LevelSite)

/-- Natural-number observations in the free rows. `q.1+1` is source time. -/
def occupationEvent {n m k : ℕ} (sites : Fin k → Fin (m+1) × ℕ) : Set (History n m) :=
  {h | ∀ i, ∃ j, (h (sites i).1).val j = (sites i).2}

private theorem law_complex_test {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (hp : Positivity a C f N M m) (E : Set (History (d*N) m)) :
    ((law a C f N M m E).toReal : ℂ) =
      ∑' h, if h ∈ E then weight a C f N M m h / (gram a C f N M m).det else 0 := by
  let ν := law a C f N M m
  let : IsProbabilityMeasure ν := law_probability hR hC N M m hf hp
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  calc
    _ = ((∑' x, E.indicator (fun x => ν {x}) x).toReal : ℂ) := by
      rw [Measure.tsum_indicator_apply_singleton ν E hE]
    _ = ∑' x, ((E.indicator (fun x => ν {x}) x).toReal : ℂ) := by
      rw [ENNReal.tsum_toReal_eq (fun x => by
        by_cases hx : x ∈ E <;> simp [hx, measure_ne_top ν]), Complex.ofReal_tsum]
    _ = _ := by
      apply tsum_congr
      intro x
      by_cases hx : x ∈ E
      · simp only [indicator_of_mem hx, ite_eq_left hx, ν, law_singleton_real hR hC N M m hf hp,
          mass_coe_eq_weight_div hR hC N M m hf hp]
      · simp [hx]

private theorem kernel_det_zero_of_outside {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → Symbol d}
    (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1)) {k : ℕ}
    (sites : Fin k → Fin (m+1) × ℕ) (hout : ∃ i, cutoff d N M ≤ (sites i).2) :
    (Matrix.of (fun i j => sourceKernel a C f N M m (sites i) (sites j))).det = 0 := by
  let S := Finset.univ.filter (fun i : Fin k => cutoff d N M ≤ (sites i).2)
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := hout
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (fun i => (sites i).1) hs
  have hj' := (Finset.mem_filter.mp hj).2
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  change sourceKernel a C f N M m (sites i) (sites j) = 0
  unfold sourceKernel
  have hterm (μ : Fin (d*N)) :
      flat a C (intervalSymbol f ((sites j).1.val+1) (m+2)) (sites j).2 (d*M+μ.val) = 0 :=
    flat_zero_of_cutoff hC (holomorphic_intervalSymbol (fun u hu => hf u (by omega)))
      (M+N) _ _ hj' (terminal_lt_cutoff d N M μ)
  simp only [hterm, mul_zero, Finset.sum_const_zero, add_zero]
  split_ifs with hlt
  · have hi : (sites i).2<cutoff d N M := by
      by_contra hi
      exact (not_le.mpr hlt) (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hi⟩))
    rw [flat_zero_of_cutoff hC (holomorphic_intervalSymbol (fun u hu =>
      hf u (by have := (sites i).1.isLt; omega))) (M+N) _ _ hj' hi, neg_zero]
  · rfl

/-- The probability of simultaneous occupation at any distinct free-row
sites equals the determinant of (141), including tests beyond the finite window. -/
theorem source_correlations {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → Symbol d}
    (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1)) (hp : Positivity a C f N M m)
    {k : ℕ} (sites : Fin k → Fin (m+1) × ℕ) (hsites : Function.Injective sites) :
    ((law a C f N M m (occupationEvent (n := d*N) sites)).toReal : ℂ) =
      (Matrix.of (fun i j => sourceKernel a C f N M m (sites i) (sites j))).det := by
  rw [law_complex_test hR hC N M m hf hp]
  let W : History (d*N) m → ℂ := fun h =>
    if h ∈ occupationEvent sites then weight a C f N M m h/(gram a C f N M m).det else 0
  have hSupport : Function.support W ⊆ Set.range (@historyLift (d*N) (cutoff d N M) m) := by
    apply Set.Subset.trans _ (weight_support hC N M m hf)
    intro h hh
    by_contra hz
    apply hh
    simp [W, not_ne_iff.mp hz]
  change ∑' h, W h = _
  rw [← (historyLift_injective (d*N) (cutoff d N M) m).tsum_eq hSupport, tsum_fintype]
  by_cases hin : ∀ i, (sites i).2<cutoff d N M
  · let q : Fin k → LevelSite (m+1) (cutoff d N M) := fun i => ((sites i).1, ⟨(sites i).2, hin i⟩)
    have hq : Function.Injective q := by
      intro i j hij
      exact hsites (congrArg (fun x : LevelSite (m+1) (cutoff d N M) => (x.1,x.2.val)) hij)
    have htest (h : FiniteHistory (d*N) (cutoff d N M) m) :
        (historyLift h) ∈ occupationEvent sites ↔ ∀ i, ∃ j, (h (q i).1).val j=(q i).2 := by
      change (∀ i, ∃ j, ((h (sites i).1).val j).val = (sites i).2) ↔ _
      simp only [q, Fin.ext_iff]
    have he (i j : Fin k) : kernel a C f N M m (q i) (q j) =
        sourceKernel a C f N M m (sites i) (sites j) := by
      simpa only [q, Prod.eta] using kernel_eq_sourceKernel hR hC N M m hf (q i) (q j)
    simpa only [Function.comp_apply, W, htest, he] using
      finite_correlations hR hC N M m hf (gram_det_ne_zero hp) q hq
  · have hout : ∃ i, cutoff d N M ≤ (sites i).2 := by
      simpa only [not_forall, Nat.not_lt] using hin
    rw [kernel_det_zero_of_outside hC N M m hf sites hout]
    apply Finset.sum_eq_zero
    intro h _
    have hnot : historyLift h ∉ occupationEvent sites := by
      intro hh
      obtain ⟨i, hi⟩ := hout
      obtain ⟨j, hj⟩ := hh i
      change ((h (sites i).1).val j).val = (sites i).2 at hj
      exact (not_le.mpr ((h (sites i).1).val j).isLt) (hj ▸ hi)
    simp [W, hnot]

end InhomogeneousModels.BlockToeplitzBridge
