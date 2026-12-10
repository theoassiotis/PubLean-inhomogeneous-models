module

public import InhomogeneousModels.AztecGeometryGauge

/-! The source paragraph preceding Lemma12.3 identifies a gauge transformation with a finite
sequence of changes at individual vertices. The explicit vertex factors
used in the checked gauge proofs are exactly such a finite sequence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecGeometry

attribute [local instance] Classical.propDecidable

def elementaryGauge {N : ℕ} (v : Vertex N) (c : ℝ) (W : Weighting N) : Weighting N :=
  fun e => if Incident e v then c * W e else W e

/-- Literal finite sequence of positive source elementary gauge moves. -/
inductive GaugeSequence {N : ℕ} (W : Weighting N) : Weighting N → Prop
  | refl : GaugeSequence W W
  | step {V : Weighting N} (h : GaugeSequence W V) (v : Vertex N) (c : ℝ)
      (hc : 0 < c) : GaugeSequence W (elementaryGauge v c V)

def finiteVertexGauge {N : ℕ} (g : Vertex N → ℝ) (S : Finset (Vertex N))
    (W : Weighting N) : Weighting N :=
  fun e => (∏ v ∈ S, if Incident e v then g v else 1) * W e

theorem finiteVertexGauge_empty {N : ℕ} (g : Vertex N → ℝ) (W : Weighting N) :
    finiteVertexGauge g ∅ W = W := by
  funext e
  simp [finiteVertexGauge]

theorem finiteVertexGauge_insert {N : ℕ} (g : Vertex N → ℝ) (W : Weighting N)
    (S : Finset (Vertex N)) (v : Vertex N) (hv : v ∉ S) :
    finiteVertexGauge g (insert v S) W = elementaryGauge v (g v) (finiteVertexGauge g S W) := by
  funext e
  rw [finiteVertexGauge,Finset.prod_insert hv]
  by_cases h : Incident e v <;> simp [elementaryGauge,finiteVertexGauge,h,mul_assoc]

theorem finiteVertexGauge_sequence {N : ℕ} (g : Vertex N → ℝ) (hg : ∀ v, 0 < g v)
    (W : Weighting N) (S : Finset (Vertex N)) : GaugeSequence W (finiteVertexGauge g S W) := by
  induction S using Finset.induction_on with
  | empty => rw [finiteVertexGauge_empty]; exact .refl
  | @insert v S hv ih =>
    rw [finiteVertexGauge_insert g W S v hv]
    exact .step ih v (g v) (hg v)

theorem finiteVertexGauge_univ {N : ℕ} (g : Vertex N → ℝ) (W : Weighting N) :
    finiteVertexGauge g Finset.univ W = vertexGauge g W := by
  funext e
  have hp : (∏ v : Vertex N, if Incident e v then g v else 1) =
      g (.inl (left e)) * g (.inr (right e)) := by
    rw [Finset.prod_eq_mul_of_mem (.inl (left e)) (.inr (right e))
      (Finset.mem_univ _) (Finset.mem_univ _) (by simp)]
    · simp [Incident]
    · intro v _ hv
      simp [Incident,hv.1,hv.2]
  exact congrArg (fun t => t*W e) hp

theorem vertexGauge_sequence {N : ℕ} (g : Vertex N → ℝ) (hg : ∀ v, 0 < g v)
    (W : Weighting N) : GaugeSequence W (vertexGauge g W) := by
  rw [← finiteVertexGauge_univ g W]
  exact finiteVertexGauge_sequence g hg W Finset.univ

                                                                     
                                                           
theorem GaugeEquivalent.sequence {N : ℕ} {W V : Weighting N} (h : GaugeEquivalent W V) :
    GaugeSequence W V := by
  obtain ⟨g,hg,rfl⟩ := h
  exact vertexGauge_sequence g hg W

end InhomogeneousModels.AztecGeometry
