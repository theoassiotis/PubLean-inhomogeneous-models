module

public import InhomogeneousModels.AztecShuffleEncoding

                                                                       
                                                               
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.AztecShuffle
open AztecGeometry

def targetCells {N : ℕ} (W : Weighting N) (q : Square N) : CellWeight := fun s => W (s,q)

theorem targetCells_pos {N : ℕ} {W : Weighting N} (hW : Positive W) :
    ∀ q s, 0 < targetCells W q s := fun q s => hW (s,q)

theorem cellFactor_targetCells {N : ℕ} (W : Weighting N) (q : Square N) :
    cellFactor (targetCells W q) = squareSum W q := by
  simp only [cellFactor,pairWeight,targetCells,squareSum]
  ring

theorem correctedRenewal_eq_embed_renew {N : ℕ} (W : Weighting (N+1)) (e : Edge N) :
    correctedRenewal W e =
      renew (targetCells W (embedEdge e).2) (embedEdge e).1 := by
  rcases e with ⟨s,x,j⟩
  cases s <;> simp only [correctedRenewal,embedEdge,renew,opposite,
    cellFactor_targetCells,targetCells]

theorem newEncoding_weight {N : ℕ} (W : Weighting N) (d : DimerCover N) :
    (∏ q,localWeight (targetCells W q) (newEncoding d q)) = coverWeight W d := by
  simp_rw [localWeight_eq_side_product,newEncoding_hasSide]
  rw [coverWeight_eq_edge_product]
  simp only [coveredEdges,Finset.prod_filter,Occupied]
  rw [Finset.prod_comm]
  convert (Fintype.prod_prod_type (fun e : Edge N =>
    if d.val (left e) = right e then W e else 1)).symm using 1
  apply Finset.prod_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro q _
  split_ifs <;> rfl

private theorem prod_comp_of_support {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X → Y) (he : Function.Injective e) (f : Y → ℝ)
    (hs : ∀ y, f y ≠ 1 → ∃ x, e x = y) : (∏ x, f (e x)) = ∏ y, f y := by
  classical
  rw [← Finset.prod_image (fun x _ z _ hxz => he hxz)]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro y _ hy
  by_contra hf
  obtain ⟨x,hx⟩ := hs y hf
  exact hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,hx⟩)

theorem oldEncoding_weight {N : ℕ} (W : Weighting (N+1)) (d : DimerCover N) :
    (∏ q,localWeight (renew (targetCells W q)) (oldEncoding d q)) =
      coverWeight (correctedRenewal W) d := by
  let f (e : Edge (N+1)) : ℝ :=
    if EmbeddedOccupied d e then renew (targetCells W e.2) e.1 else 1
  have hs : ∀ e, f e ≠ 1 → ∃ u, embedEdge u = e := by
    intro e he
    by_cases hmem : EmbeddedOccupied d e
    · obtain ⟨u,_,hu⟩ := hmem
      exact ⟨u,hu⟩
    · exact (he (if_neg hmem)).elim
  have hp := prod_comp_of_support embedEdge (embedEdge_injective N) f hs
  have hm (u : Edge N) : EmbeddedOccupied d (embedEdge u) ↔ Occupied d u := by
    constructor
    · rintro ⟨v,hv,hvu⟩
      exact (embedEdge_injective N hvu) ▸ hv
    · exact fun hu => ⟨u,hu,rfl⟩
  calc
    _ = ∏ e : Edge (N+1), f e := by
      simp_rw [localWeight_eq_side_product,oldEncoding_hasSide]
      rw [Finset.prod_comm]
      exact (Fintype.prod_prod_type f).symm
    _ = ∏ u : Edge N, f (embedEdge u) := hp.symm
    _ = coverWeight (correctedRenewal W) d := by
      rw [coverWeight_eq_edge_product]
      simp only [coveredEdges,Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro u _
      simp only [f,hm,← correctedRenewal_eq_embed_renew,Occupied]

end InhomogeneousModels.AztecShuffle
