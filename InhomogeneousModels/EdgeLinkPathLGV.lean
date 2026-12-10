module

public import InhomogeneousModels.EdgeLinkPath
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

                                                                       
                                                                     
                                                                        
                                            

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace EdgeLinkPath

abbrev Trace (V : Type*) (T : ℕ) := Fin (T + 1) → V
abbrev Family (ι V : Type*) (T : ℕ) := ι → Trace V T

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {T : ℕ}

def pathWeight (w : Fin T → V → V → ℂ) (src dst : V) (p : Trace V T) : ℂ :=
  if p 0 = src ∧ p (Fin.last T) = dst then
    ∏ t : Fin T, w t (p t.castSucc) (p t.succ)
  else 0

def pathMatrix (w : Fin T → V → V → ℂ) (src dst : ι → V) : Matrix ι ι ℂ :=
  fun i j => ∑ p : Trace V T, pathWeight w (src i) (dst j) p

def layerDisjoint (p : Family ι V T) : Prop :=
  ∀ t, Function.Injective (fun i => p i t)

private def endpoints (src dst : ι → V) (σ : Equiv.Perm ι) (p : Family ι V T) : Prop :=
  ∀ i, p i 0 = src i ∧ p i (Fin.last T) = dst (σ i)

def familyWeight (w : Fin T → V → V → ℂ) (src dst : ι → V)
    (σ : Equiv.Perm ι) (p : Family ι V T) : ℂ :=
  ∏ i, pathWeight w (src i) (dst (σ i)) (p i)

omit [DecidableEq ι] [Fintype V] in
private theorem familyWeight_eq (w : Fin T → V → V → ℂ) (src dst : ι → V)
    (σ : Equiv.Perm ι) (p : Family ι V T) :
    familyWeight w src dst σ p = if endpoints src dst σ p then
      ∏ t : Fin T, ∏ i, w t (p i t.castSucc) (p i t.succ) else 0 := by
  classical
  by_cases he : endpoints src dst σ p
  · have hpoint (i : ι) := he i
    simp only [familyWeight, pathWeight, hpoint, he, and_self, ite_true]
    exact Finset.prod_comm (f := fun i t => w t (p i t.castSucc) (p i t.succ))
  · simp only [familyWeight, he, ite_false]
    have hh : ∃ i, ¬ (p i 0 = src i ∧ p i (Fin.last T) = dst (σ i)) := by
      simpa only [endpoints, not_forall] using he
    obtain ⟨i, hi⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pathWeight, hi])

private def crossingTimes (p : Family ι V T) : Finset (Fin (T + 1)) :=
  Finset.univ.filter fun t => ¬ Function.Injective fun i => p i t

omit [DecidableEq ι] [Fintype V] in
private theorem crossingTimes_nonempty {p : Family ι V T} (hp : ¬ layerDisjoint p) :
    (crossingTimes p).Nonempty := by
  obtain ⟨i, hi⟩ := not_forall.mp hp
  exact ⟨i, by simp [crossingTimes, hi]⟩

private def firstCrossing (p : Family ι V T) (hp : ¬ layerDisjoint p) : Fin (T + 1) :=
  (crossingTimes p).min' (crossingTimes_nonempty hp)

omit [DecidableEq ι] [Fintype V] in
private theorem firstCrossing_spec {p : Family ι V T} (hp : ¬ layerDisjoint p) :
    ¬ Function.Injective (fun i => p i (firstCrossing p hp)) := by
  simpa only [firstCrossing, crossingTimes, Finset.mem_filter, Finset.mem_univ, true_and] using
    Finset.min'_mem (crossingTimes p) (crossingTimes_nonempty hp)

omit [DecidableEq ι] [Fintype V] in
private theorem firstCrossing_min {p : Family ι V T} (hp : ¬ layerDisjoint p)
    {t : Fin (T + 1)} (ht : ¬ Function.Injective (fun i => p i t)) :
    firstCrossing p hp ≤ t :=
  Finset.min'_le _ _ (by simp [crossingTimes, ht])

omit [Fintype V] in
private theorem collision_exists (f : ι → V) (hf : ¬ Function.Injective f) :
    ∃ ij : ι × ι, ij.1 ≠ ij.2 ∧ f ij.1 = f ij.2 := by
  by_contra hn
  apply hf
  intro i j he
  by_contra hij
  exact hn ⟨(i, j), hij, he⟩

private def collisionPair (f : ι → V) (hf : ¬ Function.Injective f) : ι × ι :=
  Classical.choose (collision_exists f hf)

omit [Fintype V] in
private theorem collisionPair_spec (f : ι → V) (hf : ¬ Function.Injective f) :
    (collisionPair f hf).1 ≠ (collisionPair f hf).2 ∧
      f (collisionPair f hf).1 = f (collisionPair f hf).2 :=
  Classical.choose_spec (collision_exists f hf)

private def switchPerm (p : Family ι V T) (hp : ¬ layerDisjoint p) : Equiv.Perm ι :=
  let ij := collisionPair (fun i => p i (firstCrossing p hp)) (firstCrossing_spec hp)
  Equiv.swap ij.1 ij.2

omit [Fintype V] in
private theorem switchPerm_at_cut (p : Family ι V T) (hp : ¬ layerDisjoint p) (i : ι) :
    p (switchPerm p hp i) (firstCrossing p hp) = p i (firstCrossing p hp) := by
  let ij := collisionPair (fun i => p i (firstCrossing p hp)) (firstCrossing_spec hp)
  have he := (collisionPair_spec (fun i => p i (firstCrossing p hp)) (firstCrossing_spec hp)).2
  change p (Equiv.swap ij.1 ij.2 i) (firstCrossing p hp) = _
  rcases eq_or_ne i ij.1 with hi | hi
  · subst i
    simpa only [Equiv.swap_apply_left] using he.symm
  · rcases eq_or_ne i ij.2 with hj | hj
    · subst i
      simpa only [Equiv.swap_apply_right] using he
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

omit [Fintype V] in
private theorem switchPerm_involutive (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    Function.Involutive (switchPerm p hp) :=
  Equiv.swap_apply_self _ _

private def switchPaths (p : Family ι V T) (hp : ¬ layerDisjoint p) : Family ι V T :=
  fun i t => if t ≤ firstCrossing p hp then p i t else p (switchPerm p hp i) t

omit [Fintype V] in
private theorem switchPaths_up_to (p : Family ι V T) (hp : ¬ layerDisjoint p)
    (i : ι) {t : Fin (T + 1)} (ht : t ≤ firstCrossing p hp) :
    switchPaths p hp i t = p i t :=
  ite_eq_left ht

omit [Fintype V] in
private theorem switchPaths_from (p : Family ι V T) (hp : ¬ layerDisjoint p)
    (i : ι) {t : Fin (T + 1)} (ht : firstCrossing p hp ≤ t) :
    switchPaths p hp i t = p (switchPerm p hp i) t := by
  rcases eq_or_lt_of_le ht with he | hl
  · subst t
    rw [switchPaths_up_to p hp i le_rfl, switchPerm_at_cut p hp i]
  · exact ite_eq_right (not_le.mpr hl)

omit [Fintype V] in
private theorem switchPaths_cross (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    ¬ layerDisjoint (switchPaths p hp) := by
  intro hd
  exact firstCrossing_spec hp (by
    simpa only [switchPaths_up_to p hp _ le_rfl] using hd (firstCrossing p hp))

omit [Fintype V] in
private theorem switchPaths_firstCrossing (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    firstCrossing (switchPaths p hp) (switchPaths_cross p hp) = firstCrossing p hp := by
  have hcut : ¬ Function.Injective (fun i => switchPaths p hp i (firstCrossing p hp)) := by
    simpa only [switchPaths_up_to p hp _ le_rfl] using firstCrossing_spec hp
  have hle := firstCrossing_min (switchPaths_cross p hp) hcut
  refine le_antisymm hle (firstCrossing_min hp ?_)
  have hfirst := firstCrossing_spec (switchPaths_cross p hp)
  simpa only [switchPaths_up_to p hp _ hle] using hfirst

private theorem switchPaths_switchPerm (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    switchPerm (switchPaths p hp) (switchPaths_cross p hp) = switchPerm p hp := by
  have hcut := switchPaths_firstCrossing p hp
  have he : (fun i => switchPaths p hp i
      (firstCrossing (switchPaths p hp) (switchPaths_cross p hp))) =
      (fun i => p i (firstCrossing p hp)) := by
    funext i
    rw [hcut, switchPaths_up_to p hp i le_rfl]
  have hpair (f g : ι → V) (hf : ¬ Function.Injective f) (hg : ¬ Function.Injective g)
      (h : f = g) : collisionPair f hf = collisionPair g hg := by
    subst g
    rfl
  unfold switchPerm
  rw [hpair _ _ _ _ he]

private theorem switchPaths_twice (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    switchPaths (switchPaths p hp) (switchPaths_cross p hp) = p := by
  funext i t
  have hcut := switchPaths_firstCrossing p hp
  by_cases ht : t ≤ firstCrossing p hp
  · rw [switchPaths_up_to _ _ i (hcut.symm ▸ ht), switchPaths_up_to p hp i ht]
  · have hrev : firstCrossing p hp ≤ t := (not_le.mp ht).le
    rw [switchPaths_from _ _ i (hcut.symm ▸ hrev), switchPaths_switchPerm p hp,
      switchPaths_from p hp _ hrev, switchPerm_involutive p hp i]

omit [Fintype V] in
private theorem switchPaths_endpoints (src dst : ι → V)
    (σ : Equiv.Perm ι) (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    endpoints src dst (σ * switchPerm p hp) (switchPaths p hp) ↔ endpoints src dst σ p := by
  unfold endpoints
  simp only [switchPaths_up_to p hp _ (Fin.zero_le _),
    switchPaths_from p hp _ (Fin.le_last _), Equiv.Perm.mul_apply]
  constructor
  · intro hh i
    exact ⟨(hh i).1, by simpa only [switchPerm_involutive p hp i] using
      (hh (switchPerm p hp i)).2⟩
  · intro hh i
    exact ⟨(hh i).1, (hh (switchPerm p hp i)).2⟩

private theorem switchPaths_weight (w : Fin T → V → V → ℂ) (src dst : ι → V)
    (σ : Equiv.Perm ι) (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    familyWeight w src dst (σ * switchPerm p hp) (switchPaths p hp) =
      familyWeight w src dst σ p := by
  simp only [familyWeight_eq, switchPaths_endpoints src dst σ p hp]
  split_ifs with he
  · apply Finset.prod_congr rfl
    intro t _
    by_cases ht : t.succ ≤ firstCrossing p hp
    · simp only [switchPaths_up_to p hp _ ((Fin.castSucc_le_succ t).trans ht),
        switchPaths_up_to p hp _ ht]
    · have hlt : firstCrossing p hp ≤ t.castSucc := by
        have hh : (firstCrossing p hp).val < t.succ.val := Fin.lt_def.mp (not_le.mp ht)
        rw [Fin.val_succ] at hh
        simpa only [Fin.le_def, Fin.val_castSucc] using (Nat.le_of_lt_succ hh)
      simp only [switchPaths_from p hp _ hlt,
        switchPaths_from p hp _ (hlt.trans (Fin.castSucc_le_succ t))]
      exact Equiv.prod_comp (switchPerm p hp) (fun i => w t (p i t.castSucc) (p i t.succ))
  · rfl

def signedWeight (w : Fin T → V → V → ℂ) (src dst : ι → V)
    (f : Equiv.Perm ι × Family ι V T) : ℂ :=
  (↑(Equiv.Perm.sign f.1) : ℤ) * familyWeight w src dst f.1 f.2

omit [Fintype V] in
private theorem switchPerm_sign (p : Family ι V T) (hp : ¬ layerDisjoint p) :
    Equiv.Perm.sign (switchPerm p hp) = -1 := by
  unfold switchPerm
  exact Equiv.Perm.sign_swap (collisionPair_spec _ _).1

private def switchFamily (f : Equiv.Perm ι × Family ι V T)
    (hp : ¬ layerDisjoint f.2) : Equiv.Perm ι × Family ι V T :=
  (f.1 * switchPerm f.2 hp, switchPaths f.2 hp)

omit [Fintype V] in
private theorem switchFamily_cross (f : Equiv.Perm ι × Family ι V T)
    (hp : ¬ layerDisjoint f.2) : ¬ layerDisjoint (switchFamily f hp).2 :=
  switchPaths_cross f.2 hp

private theorem switchFamily_twice (f : Equiv.Perm ι × Family ι V T)
    (hp : ¬ layerDisjoint f.2) : switchFamily (switchFamily f hp) (switchFamily_cross f hp) = f := by
  refine Prod.ext ?_ (switchPaths_twice f.2 hp)
  change f.1 * switchPerm f.2 hp * switchPerm (switchPaths f.2 hp) (switchPaths_cross f.2 hp) = f.1
  rw [switchPaths_switchPerm, mul_assoc]
  have he : switchPerm f.2 hp * switchPerm f.2 hp = 1 :=
    Equiv.ext (switchPerm_involutive f.2 hp)
  rw [he, mul_one]

private theorem switchFamily_neg (w : Fin T → V → V → ℂ) (src dst : ι → V)
    (f : Equiv.Perm ι × Family ι V T) (hp : ¬ layerDisjoint f.2) :
    signedWeight w src dst (switchFamily f hp) = -(signedWeight w src dst f) := by
  simp [signedWeight, switchFamily, switchPaths_weight w src dst f.1 f.2 hp, map_mul,
    switchPerm_sign f.2 hp]

omit [Fintype V] in
private theorem switchFamily_ne (f : Equiv.Perm ι × Family ι V T)
    (hp : ¬ layerDisjoint f.2) : switchFamily f hp ≠ f := by
  intro h
  have he : f.1 * switchPerm f.2 hp = f.1 := congrArg Prod.fst h
  have hsign := congrArg Equiv.Perm.sign he
  rw [map_mul, switchPerm_sign] at hsign
  have hh : Equiv.Perm.sign f.1 * (-1) = Equiv.Perm.sign f.1 * 1 :=
    hsign.trans (mul_one _).symm
  exact (show (-1 : ℤˣ) ≠ 1 by decide) (mul_left_cancel hh)

/-- The finite LGV determinant, retaining endpoint signs before any order
compatibility argument about a particular graph. -/
theorem det_pathMatrix (w : Fin T → V → V → ℂ) (src dst : ι → V) :
    (pathMatrix w src dst).det =
      ∑ f : Equiv.Perm ι × Family ι V T,
        if layerDisjoint f.2 then signedWeight w src dst f else 0 := by
  classical
  have hdet : (pathMatrix w src dst).det =
      ∑ f : Equiv.Perm ι × Family ι V T, signedWeight w src dst f := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
    congr 1
    funext σ
    simp only [Matrix.transpose_apply, pathMatrix, signedWeight, familyWeight, ← Finset.mul_sum]
    rw [Fintype.prod_sum]
  rw [hdet]
  let Bad : Finset (Equiv.Perm ι × Family ι V T) := Finset.univ.filter fun f => ¬ layerDisjoint f.2
  have hmem (f : Equiv.Perm ι × Family ι V T) : f ∈ Bad ↔ ¬ layerDisjoint f.2 := by simp [Bad]
  have hcancel : ∑ f ∈ Bad, signedWeight w src dst f = 0 := by
    apply Finset.sum_involution (fun f hf => switchFamily f ((hmem f).mp hf))
    · intro f hf
      rw [switchFamily_neg w src dst f ((hmem f).mp hf), add_neg_cancel]
    · intro f hf _
      exact switchFamily_ne f ((hmem f).mp hf)
    · intro f hf
      exact switchFamily_twice f ((hmem f).mp hf)
    · intro f hf
      exact (hmem _).mpr (switchFamily_cross f ((hmem f).mp hf))
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm ι × Family ι V T)))
    (p := fun f => layerDisjoint f.2) (f := signedWeight w src dst)
  change (∑ f ∈ Finset.univ.filter (fun f : Equiv.Perm ι × Family ι V T => layerDisjoint f.2),
    signedWeight w src dst f) + (∑ f ∈ Bad, signedWeight w src dst f) = _ at hsplit
  rw [hcancel, add_zero] at hsplit
  rw [← hsplit, Finset.sum_filter]

end EdgeLinkPath
end InhomogeneousModels
