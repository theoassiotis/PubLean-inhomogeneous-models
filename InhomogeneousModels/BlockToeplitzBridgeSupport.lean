module

public import InhomogeneousModels.BlockToeplitzBridgeDefinitions

/-! Exact finite-support truncation of the free-row bridge (129). Flattened
residue coordinates need not move upwards, but their BLOCK indices do. The
cutoff d*(M+N) therefore follows from the final fixed row, backwards in time. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzBridge
open BlockToeplitz

theorem flat_zero_of_block_lt {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : Symbol d} (hf : Holomorphic R f) (x y : ℕ) (hxy : y/d<x/d) :
    flat a C f x y=0 := by
  apply toeplitz_eq_zero_of_lt hC (hf _ _) hxy

/-- A cutoff at a block boundary is respected even though individual flat
residues within the same block may decrease. -/
theorem flat_zero_of_cutoff {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : Symbol d} (hf : Holomorphic R f) (B x y : ℕ)
    (hx : d*B≤x) (hy : y<d*B) : flat a C f x y=0 := by
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hxl : B≤x/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hx)
  have hyl : y/d<B := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa only [Nat.mul_comm] using hy)
  exact flat_zero_of_block_lt hC hf x y (hyl.trans_le hxl)

/-- Nonzero determinant transport into a bounded row forces every old
coordinate to lie in the same finite block window. -/
theorem rowMinor_ne_zero_bounded {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : Symbol d} (hf : Holomorphic R f) {n B : ℕ} (x y : W n)
    (hy : ∀ j, y.val j<d*B) (hdet : rowMinor a C f x y≠0) : ∀ i, x.val i<d*B := by
  intro i
  by_contra hn
  apply hdet
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact flat_zero_of_cutoff hC hf B (x.val i) (y.val j) (Nat.le_of_not_gt hn) (hy j)

/-- Propagate the final block bound backwards through each nonzero
chronological determinant, retaining all free intermediate rows. -/
theorem prefixWeight_ne_zero_bounded {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → Symbol d} {n B : ℕ} (start : W n)
    (m : ℕ) (hf : HolomorphicPrefix R f m) (h : History n m)
    (hweight : prefixWeight a C f start m h≠0) (hlast : ∀ i, (h (Fin.last m)).val i<d*B) :
    ∀ r i, (h r).val i<d*B := by
  induction m with
  | zero =>
    intro r i
    have hr : r=Fin.last 0 := Fin.ext (by have := r.isLt; omega)
    simpa only [hr] using hlast i
  | succ m ih =>
    have hn := mul_ne_zero_iff.mp hweight
    have hb : ∀ i, (h (Fin.last m).castSucc).val i<d*B :=
      rowMinor_ne_zero_bounded hC (hf (m+1) le_rfl) _ _ hlast hn.2
    have hpref := ih (fun r hr => hf r hr.step) (h ∘ Fin.castSucc) hn.1 hb
    intro r i
    by_cases hr : r.val<m+1
    · let r' : Fin (m+1) := ⟨r.val,hr⟩
      have he : r'.castSucc=r := Fin.ext rfl
      simpa only [Function.comp_apply,he] using hpref r' i
    · have he : r=Fin.last (m+1) := Fin.ext (by
        change r.val=m+1
        have := r.isLt
        omega)
      simpa only [he] using hlast i

abbrev FiniteHistory (n K m : ℕ) := FiniteRowEynardMehta.History n K m

def historyLift {n K m : ℕ} (h : FiniteHistory n K m) : History n m := fun r => liftFiniteRow (h r)

theorem historyLift_injective (n K m : ℕ) : Function.Injective (@historyLift n K m) := by
  intro h g he
  funext r
  apply liftFiniteRow_injective
  exact congrFun he r

/-- Every nonzero bridge history lies in the fixed finite window forced by
its terminal row. No determinant sign or positivity hypothesis is used. -/
theorem weight_support {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → Symbol d} (N M m : ℕ)
    (hf : HolomorphicPrefix R f (m+1)) :
    Function.support (weight a C f N M m) ⊆ Set.range (@historyLift (d*N) (cutoff d N M) m) := by
  intro h hh
  have hn := mul_ne_zero_iff.mp hh
  have hb : ∀ i, (h (Fin.last m)).val i<cutoff d N M :=
    rowMinor_ne_zero_bounded hC (hf (m+1) le_rfl) _ _ (terminal_lt_cutoff d N M) hn.2
  have hall := prefixWeight_ne_zero_bounded hC (packedRow (d*N)) m
    (fun r hr => hf r hr.step) h hn.1 hb
  let g : FiniteHistory (d*N) (cutoff d N M) m := fun r =>
    ⟨fun i => ⟨(h r).val i,hall r i⟩,fun _ _ hij => (h r).property hij⟩
  exact ⟨g,funext (fun r => Subtype.ext rfl)⟩

/-- Literal coordinate form of the bridge truncation bound. -/
theorem weight_ne_zero_bounded {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → Symbol d} (N M m : ℕ)
    (hf : HolomorphicPrefix R f (m+1)) (h : History (d*N) m)
    (hn : weight a C f N M m h≠0) : ∀ r i, (h r).val i<d*(M+N) := by
  obtain ⟨g,rfl⟩ := weight_support hC N M m hf hn
  intro r i
  exact ((g r).val i).isLt

theorem weight_finiteSupport {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} [NeZero d] {f : ℕ → Symbol d} (N M m : ℕ)
    (hf : HolomorphicPrefix R f (m+1)) : (Function.support (weight a C f N M m)).Finite :=
  (Set.finite_range _).subset (weight_support hC N M m hf)

end InhomogeneousModels.BlockToeplitzBridge
