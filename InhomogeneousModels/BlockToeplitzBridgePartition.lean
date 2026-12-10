module

public import InhomogeneousModels.BlockToeplitzBridgeSupport

/-! The exact bridge partition (129) equals the Gram determinant (136).
The proof truncates all free rows to the endpoint-forced block window, then
uses the checked fixed-cardinality ordered Cauchy–Binet chain identity. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzBridge
open BlockToeplitz

def initialMatrix {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) (N M : ℕ) :
    Matrix (Fin (d*N)) (Fin (cutoff d N M)) ℂ :=
  Matrix.of (fun i j => flat a C (f 0) i.val j.val)

def transitionMatrix {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) (N M r : ℕ) :
    Matrix (Fin (cutoff d N M)) (Fin (cutoff d N M)) ℂ :=
  Matrix.of (fun i j => flat a C (f r) i.val j.val)

def terminalMatrix {d : ℕ} [NeZero d] (a : Rates) (C : Contour) (f : ℕ → Symbol d) (N M m : ℕ) :
    Matrix (Fin (cutoff d N M)) (Fin (d*N)) ℂ :=
  Matrix.of (fun i j => flat a C (f (m+1)) i.val (d*M+j.val))

                                                                          
                                                                     
theorem prefixWeight_historyLift {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → Symbol d) (N M m : ℕ) (h : FiniteHistory (d*N) (cutoff d N M) m) :
    prefixWeight a C f (packedRow (d*N)) m (historyLift h)=
      FiniteRowEynardMehta.prefixWeight (initialMatrix a C f N M) (transitionMatrix a C f N M) m h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change prefixWeight a C f (packedRow (d*N)) m (historyLift (h ∘ Fin.castSucc)) * _ =
      FiniteRowEynardMehta.prefixWeight (initialMatrix a C f N M) (transitionMatrix a C f N M)
        m (h ∘ Fin.castSucc) * _
    rw [ih]
    rfl

theorem weight_historyLift {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → Symbol d) (N M m : ℕ) (h : FiniteHistory (d*N) (cutoff d N M) m) :
    weight a C f N M m (historyLift h)=
      FiniteRowEynardMehta.weight (initialMatrix a C f N M) (transitionMatrix a C f N M)
        (terminalMatrix a C f N M m) h := by
  rw [weight,prefixWeight_historyLift,FiniteRowEynardMehta.weight]
  rfl

/-- The finite block window contains every scalar convolution index that
can contribute to a target within that window. -/
theorem flat_compose_finite {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f g : Symbol d} (hg : Holomorphic R g) (B x y : ℕ) (hy : y<d*B) :
    compose (flat a C f) (flat a C g) x y=
      ∑ z : Fin (d*B), flat a C f x z.val*flat a C g z.val y := by
  rw [compose,tsum_eq_sum (s := Finset.range (d*B)) (by
    intro z hz
    rw [flat_zero_of_cutoff hC hg B z y (by have := Finset.mem_range.not.mp hz; omega) hy,mul_zero])]
  exact (Fin.sum_univ_eq_sum_range (fun z => flat a C f x z*flat a C g z y) (d*B)).symm

/-- Lemma13.10 identifies the finite propagated initial matrix with the
chronological matrix-symbol product, entry by entry. -/
theorem finiteForward_eq_symbolPrefix {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M k : ℕ) (hf : HolomorphicPrefix R f k) :
    FiniteRowEynardMehta.forward (initialMatrix a C f N M) (transitionMatrix a C f N M) k=
      Matrix.of (fun i j => flat a C (symbolPrefix f k) i.val j.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hf' : HolomorphicPrefix R f k := fun r hr => hf r hr.step
    rw [FiniteRowEynardMehta.forward,ih hf']
    ext i j
    rw [Matrix.mul_apply]
    change (∑ z : Fin (cutoff d N M), flat a C (symbolPrefix f k) i.val z.val *
      flat a C (f (k+1)) z.val j.val)=flat a C (symbolPrefix f (k+1)) i.val j.val
    calc
      _ = compose (flat a C (symbolPrefix f k)) (flat a C (f (k+1))) i.val j.val := by
        simpa only [cutoff] using (flat_compose_finite (f := symbolPrefix f k) hC
          (hf (k+1) le_rfl) (M+N) i.val j.val j.isLt).symm
      _ = _ := flat_compose hR hC (holomorphic_symbolPrefix hf') (hf (k+1) le_rfl) _ _

/-- Lemma13.10 iterated in the literal unbounded flattened operator
coordinates, preserving the order f₀,…,f_k. -/
theorem kernelPrefix_eq_symbolPrefix {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (k : ℕ) (hf : HolomorphicPrefix R f k) :
    kernelPrefix a C f k=flat a C (symbolPrefix f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hf' : HolomorphicPrefix R f k := fun r hr => hf r hr.step
    rw [kernelPrefix,ih hf']
    funext x y
    exact flat_compose hR hC (holomorphic_symbolPrefix hf') (hf (k+1) le_rfl) x y

/-- Definition13.12's two equal expressions for G, equation (136). -/
theorem gram_eq_kernelPrefix {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1))
    (κ μ : Fin (d*N)) :
    gram a C f N M m κ μ=kernelPrefix a C f (m+1) κ.val (d*M+μ.val) := by
  rw [kernelPrefix_eq_symbolPrefix hR hC (m+1) hf]
  rfl

                                                                       
theorem finiteGram_eq_gram {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1)) :
    FiniteRowEynardMehta.forward (initialMatrix a C f N M) (transitionMatrix a C f N M) m *
      terminalMatrix a C f N M m=gram a C f N M m := by
  have hf' : HolomorphicPrefix R f m := fun r hr => hf r hr.step
  rw [finiteForward_eq_symbolPrefix hR hC N M m hf']
  ext i j
  rw [Matrix.mul_apply]
  change (∑ z : Fin (cutoff d N M), flat a C (symbolPrefix f m) i.val z.val *
    flat a C (f (m+1)) z.val (d*M+j.val))=flat a C (symbolPrefix f (m+1)) i.val (d*M+j.val)
  calc
    _ = compose (flat a C (symbolPrefix f m)) (flat a C (f (m+1))) i.val (d*M+j.val) := by
      simpa only [cutoff] using (flat_compose_finite (f := symbolPrefix f m) hC
        (hf (m+1) le_rfl) (M+N) i.val (d*M+j.val) (terminal_lt_cutoff d N M j)).symm
    _ = _ := flat_compose hR hC (holomorphic_symbolPrefix hf') (hf (m+1) le_rfl) _ _

/-- Equation (129)'s free-row partition is exactly det G, as asserted after
Definition13.12. The identity is complex algebra, independent of positivity. -/
theorem partition_eq_det_gram {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {d : ℕ} [NeZero d]
    {f : ℕ → Symbol d} (N M m : ℕ) (hf : HolomorphicPrefix R f (m+1)) :
    (∑' h : History (d*N) m, weight a C f N M m h)=(gram a C f N M m).det := by
  rw [← (historyLift_injective (d*N) (cutoff d N M) m).tsum_eq (weight_support hC N M m hf),tsum_fintype]
  simp_rw [weight_historyLift]
  rw [FiniteRowEynardMehta.sum_weight,finiteGram_eq_gram hR hC N M m hf]

end InhomogeneousModels.BlockToeplitzBridge
