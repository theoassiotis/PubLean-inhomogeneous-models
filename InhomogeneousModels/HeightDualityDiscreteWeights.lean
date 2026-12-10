module

public import InhomogeneousModels.HeightDualityDiscreteFactors

/-! The finite weight-preserving bijection between the nontrivial
geometric and Bernoulli trials in one source column. -/
@[expose] public section

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.HeightDuality.FiniteColumn

/-- Every trial of a supported geometric column lies in this finite box.
Each site is recorded once, including an actual stop draw. -/
def geometricTrialSet (f l g : FiniteColumn) : Finset (ℕ × ℕ) :=
  ((Finset.range (f.cutoff 0 + 1)).product (Finset.range (g.value 0 + 1))).filter
    (fun q => GeometricYes f l g q.1 q.2 ∨ GeometricNo f g q.1 q.2)

def bernoulliTrialSet (f l g : FiniteColumn) : Finset ℕ :=
  (Finset.range (g.cutoff 0 + 1)).filter (BernoulliFree f l g)

theorem mem_bernoulliTrialSet {f l g : FiniteColumn} {c : ℕ} :
    c ∈ bernoulliTrialSet f l g ↔ BernoulliFree f l g c := by
  rw [bernoulliTrialSet, Finset.mem_filter]
  refine ⟨And.right, fun hc => ⟨Finset.mem_range.mpr ?_, hc⟩⟩
  rcases hc.2 with hzero | hcap
  · omega
  · have h := (g.lt_cutoff_iff 0 (c-1)).mpr (by omega)
    omega

theorem mem_geometricTrialSet {f l g : FiniteColumn} (h : GeometricSupport f l g) (q : ℕ × ℕ) :
    q ∈ geometricTrialSet f l g ↔
      GeometricYes f l g q.1 q.2 ∨ GeometricNo f g q.1 q.2 := by
  rcases q with ⟨r,c⟩
  rw [geometricTrialSet, Finset.mem_filter]
  refine ⟨And.right, fun hc => ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
    Finset.mem_range.mpr ?_⟩, hc⟩⟩
  · have hr : r = f.cutoff c := hc.elim
      (fun hs => ((geometricYes_iff_dualBernoulliYes h r c).mp hs).1)
      (fun hs => ((geometricNo_iff_dualBernoulliNo h r c).mp hs).1)
    have hbound := f.cutoff_antitone (Nat.zero_le c)
    omega
  · have hbound := g.antitone (Nat.zero_le r)
    rcases hc with hyes | hno
    · exact (hyes.2.trans_le hbound).trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_of_le (hno.1.trans_le hbound)

/-- The scalar factors use the site's and level's original indices.
The packed offset is restored by the caller. -/
def geometricColumnWeight (θ : ℕ → ℕ → ℝ) (f l g : FiniteColumn) : ℝ :=
  ∏ q ∈ geometricTrialSet f l g,
    if GeometricYes f l g q.1 q.2 then θ q.2 q.1 else 1 - θ q.2 q.1

def bernoulliColumnWeight (θ : ℕ → ℕ → ℝ) (f l g : FiniteColumn) : ℝ :=
  ∏ c ∈ bernoulliTrialSet f l g,
    if f.value c < g.value c then θ (f.value c) c else 1 - θ (f.value c) c

/-- The exact probability factors are preserved by transposition.
Each horizontal geometric trial is sent to its vertical Bernoulli
update, with the old location and level exchanged in the environment. -/
theorem geometricColumnWeight_eq_dualBernoulliWeight (θ : ℕ → ℕ → ℝ)
    {f l g : FiniteColumn} (h : GeometricSupport f l g) :
    geometricColumnWeight θ f l g =
      bernoulliColumnWeight (fun x n => θ n x) f.transpose l.transpose g.transpose := by
  have hfg (c : ℕ) := cutoff_mono (fun r => (le_max_left _ _).trans (h.floor r)) c
  have hm (r c : ℕ) : (r,c) ∈ geometricTrialSet f l g ↔
      r = f.cutoff c ∧ c ∈ bernoulliTrialSet f.transpose l.transpose g.transpose := by
    rw [mem_geometricTrialSet h, geometricYes_iff_dualBernoulliYes h,
      geometricNo_iff_dualBernoulliNo h, mem_bernoulliTrialSet]
    constructor
    · exact fun hh => hh.elim (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
    · intro hh
      rcases lt_or_eq_of_le (hfg c) with hs | hs
      · exact Or.inl ⟨hh.1,hh.2,hs⟩
      · exact Or.inr ⟨hh.1,hh.2,hs.symm⟩
  unfold geometricColumnWeight bernoulliColumnWeight
  refine Finset.prod_bij' (fun q _ => q.2) (fun c _ => (f.cutoff c,c)) ?_ ?_ ?_ ?_ ?_
  · exact fun q hq => ((hm q.1 q.2).mp hq).2
  · exact fun c hc => (hm _ c).mpr ⟨rfl,hc⟩
  · intro q hq
    exact Prod.ext ((hm q.1 q.2).mp hq).1.symm rfl
  · intro c _
    rfl
  · intro q hq
    obtain ⟨he,hfree⟩ := (hm q.1 q.2).mp hq
    have hy : GeometricYes f l g q.1 q.2 ↔ f.cutoff q.2 < g.cutoff q.2 := by
      rw [geometricYes_iff_dualBernoulliYes h]
      simp only [he, true_and, eq_self, mem_bernoulliTrialSet.mp hfree]
    change (if GeometricYes f l g q.1 q.2 then θ q.2 q.1 else 1 - θ q.2 q.1) =
      (if f.cutoff q.2 < g.cutoff q.2 then θ q.2 (f.cutoff q.2) else 1 - θ q.2 (f.cutoff q.2))
    exact if_congr hy (by rw [he]) (by rw [he])

end InhomogeneousModels.HeightDuality.FiniteColumn
