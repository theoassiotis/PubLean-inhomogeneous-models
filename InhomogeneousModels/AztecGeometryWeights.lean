module

public import InhomogeneousModels.AztecGeometry

/-! Finite weighted dimer laws on the explicit medial-grid Aztec graph.
The opposite-cell placement is the one checked geometrically in
`AztecGeometry.embedEdge`; no Propp/shuffling theorem is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels.AztecGeometry

def canonicalTo {N : ℕ} (v : Vertical N) : Horizontal N :=
  if h : v.1.val ≤ v.2.val then
    (⟨v.1.val,by have := v.2.isLt; omega⟩,v.2.succ)
  else (⟨v.1.val-1,by have := v.1.isLt; omega⟩,v.2.castSucc)

def canonicalFrom {N : ℕ} (h : Horizontal N) : Vertical N :=
  if hi : h.1.val < h.2.val then
    (h.1.castSucc,⟨h.2.val-1,by have := h.2.isLt; omega⟩)
  else (h.1.succ,⟨h.2.val,by have := h.1.isLt; omega⟩)

theorem canonical_left {N : ℕ} (v : Vertical N) :
    canonicalFrom (canonicalTo v) = v := by
  rcases v with ⟨i,j⟩
  unfold canonicalTo
  dsimp only
  split_ifs with hij
  · simp only [canonicalFrom,Fin.val_succ,show i.val < j.val+1 by omega,↓reduceDIte]
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  · have hi : 0 < i.val := by omega
    simp only [canonicalFrom,Fin.val_castSucc,show ¬ i.val-1 < j.val by omega,↓reduceDIte]
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega

theorem canonical_right {N : ℕ} (h : Horizontal N) :
    canonicalTo (canonicalFrom h) = h := by
  rcases h with ⟨x,k⟩
  unfold canonicalFrom
  dsimp only
  split_ifs with hxk
  · simp only [canonicalTo,Fin.val_castSucc,show x.val ≤ k.val-1 by omega,↓reduceDIte]
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  · simp only [canonicalTo,Fin.val_succ,show ¬ x.val+1 ≤ k.val by omega,↓reduceDIte]
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega

/-- A concrete north/south covering. In source row j+1 its south dimers
occupy exactly the packed cells x=0,...,j. -/
def canonicalCover (N : ℕ) : DimerCover N :=
  ⟨⟨canonicalTo,canonicalFrom,canonical_left,canonical_right⟩,by
    rintro ⟨i,j⟩
    by_cases hij : i.val ≤ j.val
    · refine ⟨(.south,(⟨i.val,by have := j.isLt; omega⟩,j)),?_,?_⟩
      · apply Prod.ext <;> apply Fin.ext <;> rfl
      · change _ = canonicalTo (i,j)
        simp only [right,canonicalTo,hij,↓reduceDIte]
    · refine ⟨(.north,(⟨i.val-1,by have := i.isLt; omega⟩,j)),?_,?_⟩
      · apply Prod.ext <;> apply Fin.ext <;> simp only [left,Fin.val_succ,Fin.val_mk] <;> omega
      · change _ = canonicalTo (i,j)
        simp only [right,canonicalTo,hij,↓reduceDIte]⟩

instance (N : ℕ) : Nonempty (DimerCover N) := ⟨canonicalCover N⟩

/-- The unique source-labeled dimer incident to a vertex of the first color. -/
def coverEdge {N : ℕ} (d : DimerCover N) (v : Vertical N) : Edge N :=
  Classical.choose (d.property v)

theorem coverEdge_left {N : ℕ} (d : DimerCover N) (v : Vertical N) :
    left (coverEdge d v) = v := (Classical.choose_spec (d.property v)).1

theorem coverEdge_right {N : ℕ} (d : DimerCover N) (v : Vertical N) :
    right (coverEdge d v) = d.val v := (Classical.choose_spec (d.property v)).2

theorem coverEdge_eq_of_occupied {N : ℕ} (d : DimerCover N) (e : Edge N)
    (h : d.val (left e) = right e) : coverEdge d (left e) = e := by
  apply edge_endpoints_injective N
  exact Prod.ext (coverEdge_left d _) ((coverEdge_right d _).trans h)

abbrev Weighting (N : ℕ) := Edge N → ℝ
def Positive {N : ℕ} (W : Weighting N) : Prop := ∀ e, 0 < W e

/-- Product of the weights of the actual matching edges, each exactly once. -/
def coverWeight {N : ℕ} (W : Weighting N) (d : DimerCover N) : ℝ :=
  ∏ v : Vertical N, W (coverEdge d v)

def coveredEdges {N : ℕ} (d : DimerCover N) : Finset (Edge N) :=
  Finset.univ.filter (fun e => d.val (left e) = right e)

theorem coverWeight_eq_edge_product {N : ℕ} (W : Weighting N) (d : DimerCover N) :
    coverWeight W d = ∏ e ∈ coveredEdges d, W e := by
  unfold coverWeight
  apply Finset.prod_bij (fun v _ => coverEdge d v)
  · intro v _
    simp only [coveredEdges,Finset.mem_filter,Finset.mem_univ,true_and,coverEdge_left,coverEdge_right]
  · intro v _ w _ h
    simpa only [coverEdge_left] using congrArg left h
  · intro e he
    refine ⟨left e,Finset.mem_univ _,coverEdge_eq_of_occupied d e ?_⟩
    exact (Finset.mem_filter.mp he).2
  · intro _ _; rfl

theorem coverWeight_pos {N : ℕ} {W : Weighting N} (hW : Positive W) (d : DimerCover N) :
    0 < coverWeight W d := Finset.prod_pos (fun v _ => hW _)

def partition {N : ℕ} (W : Weighting N) : ℝ := ∑ d : DimerCover N, coverWeight W d

theorem partition_pos {N : ℕ} {W : Weighting N} (hW : Positive W) : 0 < partition W :=
  Finset.sum_pos (fun d _ => coverWeight_pos hW d) Finset.univ_nonempty

def normalizedMass {N : ℕ} (W : Weighting N) (d : DimerCover N) : ℝ :=
  coverWeight W d / partition W

theorem normalizedMass_pos {N : ℕ} {W : Weighting N} (hW : Positive W) (d : DimerCover N) :
    0 < normalizedMass W d := div_pos (coverWeight_pos hW d) (partition_pos hW)

theorem normalizedMass_sum {N : ℕ} {W : Weighting N} (hW : Positive W) :
    ∑ d, normalizedMass W d = 1 := by
  simp only [normalizedMass]
  rw [← Finset.sum_div]
  exact div_self (partition_pos hW).ne'

def vertexGauge {N : ℕ} (g : Vertex N → ℝ) (W : Weighting N) : Weighting N :=
  fun e => g (.inl (left e)) * g (.inr (right e)) * W e

def GaugeEquivalent {N : ℕ} (W V : Weighting N) : Prop :=
  ∃ g : Vertex N → ℝ, (∀ v, 0 < g v) ∧ V = vertexGauge g W

theorem coverWeight_vertexGauge {N : ℕ} (g : Vertex N → ℝ) (W : Weighting N)
    (d : DimerCover N) :
    coverWeight (vertexGauge g W) d =
      (∏ v : Vertex N, g v) * coverWeight W d := by
  simp only [coverWeight,vertexGauge,coverEdge_left,coverEdge_right,Finset.prod_mul_distrib]
  rw [Equiv.prod_comp d.val (fun h => g (.inr h)),Fintype.prod_sum_type]

theorem partition_vertexGauge {N : ℕ} (g : Vertex N → ℝ) (W : Weighting N) :
    partition (vertexGauge g W) = (∏ v : Vertex N, g v) * partition W := by
  simp only [partition,coverWeight_vertexGauge,Finset.mul_sum]

theorem normalizedMass_vertexGauge {N : ℕ} (g : Vertex N → ℝ)
    (hg : ∀ v, 0 < g v) (W : Weighting N) (d : DimerCover N) :
    normalizedMass (vertexGauge g W) d = normalizedMass W d := by
  rw [normalizedMass,normalizedMass,coverWeight_vertexGauge,partition_vertexGauge]
  exact mul_div_mul_left _ _ (Finset.prod_pos (fun v _ => hg v)).ne'

def squareSum {N : ℕ} (W : Weighting N) (q : Square N) : ℝ :=
  W (.east,q)*W (.west,q)+W (.south,q)*W (.north,q)

def squareProbability {N : ℕ} (W : Weighting N) (q : Square N) : ℝ :=
  W (.west,q)*W (.east,q) /
    (W (.west,q)*W (.east,q)+W (.north,q)*W (.south,q))

theorem squareSum_pos {N : ℕ} {W : Weighting N} (hW : Positive W) (q : Square N) :
    0 < squareSum W q := add_pos (mul_pos (hW _) (hW _)) (mul_pos (hW _) (hW _))

theorem squareProbability_mem {N : ℕ} {W : Weighting N} (hW : Positive W) (q : Square N) :
    0 < squareProbability W q ∧ squareProbability W q < 1 := by
  have he := mul_pos (hW (.west,q)) (hW (.east,q))
  have hn := mul_pos (hW (.north,q)) (hW (.south,q))
  exact ⟨div_pos he (add_pos he hn),(div_lt_one (add_pos he hn)).mpr (by linarith)⟩

theorem squareProbability_vertexGauge {N : ℕ} (g : Vertex N → ℝ)
    (hg : ∀ v, 0 < g v) (W : Weighting N) (q : Square N) :
    squareProbability (vertexGauge g W) q = squareProbability W q := by
  have hl := (hg (.inl (q.1.castSucc,q.2))).ne'
  have hr := (hg (.inl (q.1.succ,q.2))).ne'
  have hb := (hg (.inr (q.1,q.2.castSucc))).ne'
  have ht := (hg (.inr (q.1,q.2.succ))).ne'
  unfold squareProbability vertexGauge left right
  dsimp only
  have h₁ : (g (.inl (q.1.castSucc,q.2))*g (.inr (q.1,q.2.castSucc))*W (.west,q)) *
      (g (.inl (q.1.succ,q.2))*g (.inr (q.1,q.2.succ))*W (.east,q)) =
      (g (.inl (q.1.castSucc,q.2))*g (.inl (q.1.succ,q.2))*
        g (.inr (q.1,q.2.castSucc))*g (.inr (q.1,q.2.succ))) *
          (W (.west,q)*W (.east,q)) := by ring
  have h₂ : (g (.inl (q.1.succ,q.2))*g (.inr (q.1,q.2.castSucc))*W (.north,q)) *
      (g (.inl (q.1.castSucc,q.2))*g (.inr (q.1,q.2.succ))*W (.south,q)) =
      (g (.inl (q.1.castSucc,q.2))*g (.inl (q.1.succ,q.2))*
        g (.inr (q.1,q.2.castSucc))*g (.inr (q.1,q.2.succ))) *
          (W (.north,q)*W (.south,q)) := by ring
  rw [h₁,h₂,← mul_add]
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hl hr) hb) ht)

end InhomogeneousModels.AztecGeometry
