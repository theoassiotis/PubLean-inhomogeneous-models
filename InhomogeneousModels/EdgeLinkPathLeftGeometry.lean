module

public import InhomogeneousModels.EdgeLinkPathRight

/-! The left graph of Figure 12 follows a descending diagonal of the
array. A path goes horizontally to one site above its next landing,
then takes the diagonal edge. It has no horizontal segment after
its last descent. -/

@[expose] public section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace EdgeLinkPath

abbrev LeftChains (N : ℕ) := (i : Fin (N + 1)) → Fin (i.val + 1) → ℕ

def leftToChains {N : ℕ} (z : RawArray (N + 1)) : LeftChains N :=
  fun i d => z ⟨N - d.val, by omega⟩ ⟨i.val - d.val, by
    change i.val - d.val < N - d.val + 1
    have hi := i.isLt
    have hd := d.isLt
    omega⟩

def leftFromChains {N : ℕ} (c : LeftChains N) : RawArray (N + 1) :=
  fun r j => c ⟨j.val + (N - r.val), by
    have := j.isLt
    have := r.isLt
    omega⟩ ⟨N - r.val, by
    change N - r.val < j.val + (N - r.val) + 1
    omega⟩

theorem leftFrom_to {N : ℕ} (z : RawArray (N + 1)) :
    leftFromChains (leftToChains z) = z := by
  funext r j
  unfold leftFromChains leftToChains
  apply array_entry_congr z
  · apply Fin.ext
    change N - (N - r.val) = r.val
    have := r.isLt
    omega
  · change j.val + (N - r.val) - (N - r.val) = j.val
    omega

private theorem left_chain_entry_congr {N : ℕ} (c : LeftChains N) {k j : Fin (N + 1)}
    {p : Fin (k.val + 1)} {q : Fin (j.val + 1)}
    (h₁ : k.val = j.val) (h₂ : p.val = q.val) : c k p = c j q := by
  have hk : k = j := Fin.ext h₁
  subst j
  rw [Fin.ext h₂]

theorem leftTo_from {N : ℕ} (c : LeftChains N) :
    leftToChains (leftFromChains c) = c := by
  funext i d
  unfold leftFromChains leftToChains
  have hi := i.isLt
  have hd := d.isLt
  have e₁ : i.val - d.val + (N - (N - d.val)) = i.val := by omega
  have e₂ : N - (N - d.val) = d.val := by omega
  exact left_chain_entry_congr c e₁ e₂

def leftChainEquiv (N : ℕ) : RawArray (N + 1) ≃ LeftChains N where
  toFun := leftToChains
  invFun := leftFromChains
  left_inv := leftFrom_to
  right_inv := leftTo_from

def leftEntry {N : ℕ} (c : LeftChains N) (i : Fin (N + 1)) (d : ℕ)
    (h : d ≤ i.val) : ℕ :=
  c i ⟨d, by omega⟩

def leftExit {N : ℕ} (c : LeftChains N) (i : Fin (N + 1)) (d : ℕ)
    (h : d ≤ i.val) : ℕ :=
  if hd : d < i.val then leftEntry c i (d + 1) (by omega) + 1
  else leftEntry c i d h

/-- The diagonal step decreases the horizontal site by one. In particular
there is no descent from horizontal site zero. -/
def LeftChainMoves {N : ℕ} (c : LeftChains N) : Prop :=
  ∀ (i : Fin (N + 1)) (d : ℕ) (h : d < i.val),
    leftEntry c i (d + 1) (by omega) < leftEntry c i d h.le

/-- Intersections are tested in each row's occupied horizontal segment.
At a terminal layer the interval consists of its single endpoint. -/
def LeftChainsDisjoint {N : ℕ} (c : LeftChains N) : Prop :=
  ∀ (i j : Fin (N + 1)), i ≠ j → ∀ (d : ℕ)
    (hi : d ≤ i.val) (hj : d ≤ j.val),
    Disjoint (Set.Icc (leftExit c i d hi) (leftEntry c i d hi))
      (Set.Icc (leftExit c j d hj) (leftEntry c j d hj))

theorem leftEntry_to {N : ℕ} (z : RawArray (N + 1)) (i : Fin (N + 1)) (d : ℕ)
    (h : d ≤ i.val) :
    leftEntry (leftToChains z) i d h = z ⟨N - d, by omega⟩ ⟨i.val - d, by
      change i.val - d < N - d + 1
      have := i.isLt
      omega⟩ := rfl

theorem leftChain_start_to {N : ℕ} (z : Array (N + 1)) (i : Fin (N + 1)) :
    leftEntry (leftToChains z.val) i 0 (by omega) = (topRow z).val i := by
  simp only [leftEntry_to, Nat.sub_zero]
  rfl

theorem leftChain_end_to {N : ℕ} (z : Array (N + 1)) (i : Fin (N + 1)) :
    leftEntry (leftToChains z.val) i i.val le_rfl = leftEdge z i := by
  simp only [leftEntry_to, leftEdge, Nat.sub_self]
  rfl

theorem leftChainMoves_to {N : ℕ} (z : Array (N + 1)) :
    LeftChainMoves (leftToChains z.val) := by
  intro i d hd
  let n := N - (d + 1)
  have hn : n + 1 < N + 1 := by dsimp [n]; omega
  let j : Fin (n + 1) := ⟨i.val - (d + 1), by
    dsimp [n]
    have := i.isLt
    omega⟩
  have hi := (z.property.2 n hn j).2
  simp only [leftEntry_to]
  calc
    _ < z.val ⟨n + 1, hn⟩ j.succ := hi
    _ = _ := by
      apply array_entry_congr z.val
      · apply Fin.ext
        dsimp [n]
        omega
      · change i.val - (d + 1) + 1 = i.val - d
        omega

theorem leftChainsDisjoint_to {N : ℕ} (z : Array (N + 1)) :
    LeftChainsDisjoint (leftToChains z.val) := by
  suffices h : ∀ (i j : Fin (N + 1)), i < j → ∀ (d : ℕ)
      (hi : d ≤ i.val) (hj : d ≤ j.val),
      leftEntry (leftToChains z.val) i d hi < leftExit (leftToChains z.val) j d hj by
    intro i j hij d hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj =>
        (not_lt_of_ge (hxj.1.trans hxi.2)) (h i j hlt d hi hj)
    · exact Set.disjoint_right.mpr fun x hxj hxi =>
        (not_lt_of_ge (hxi.1.trans hxj.2)) (h j i hgt d hj hi)
  intro i j hij d hi hj
  have hij' := Fin.lt_def.mp hij
  have hd : d < j.val := by omega
  let n := N - (d + 1)
  have hn : n + 1 < N + 1 := by have := j.isLt; dsimp [n]; omega
  let j₀ : Fin (n + 1) := ⟨j.val - (d + 1), by
    dsimp [n]
    have := j.isLt
    omega⟩
  have hlink := (z.property.2 n hn j₀).1
  have hi₀ : i.val - d < n + 1 + 1 := by
    dsimp [n]
    have := j.isLt
    omega
  let i₀ : Fin (n + 1 + 1) := ⟨i.val - d, hi₀⟩
  have he₀ : leftEntry (leftToChains z.val) i d hi = z.val ⟨n + 1, hn⟩ i₀ := by
    rw [leftEntry_to]
    exact array_entry_congr z.val (Fin.ext (by dsimp [n]; omega)) rfl
  have hcol : i₀ ≤ j₀.castSucc := Fin.le_def.mpr (by
    change i.val - d ≤ j.val - (d + 1)
    omega)
  rw [he₀, leftExit, dite_eq_left hd, leftEntry_to]
  exact Nat.lt_succ_of_le (((z.property.1 _).monotone hcol).trans hlink)

theorem ordered_LeftChains {N : ℕ} (c : LeftChains N)
    (hm : LeftChainMoves c) (hd : LeftChainsDisjoint c)
    (hstart : StrictMono fun i : Fin (N + 1) => leftEntry c i 0 (by omega)) :
    ∀ (d : ℕ) (i j : Fin (N + 1)), i < j →
      ∀ (hi : d ≤ i.val) (hj : d ≤ j.val), leftEntry c i d hi < leftEntry c j d hj := by
  intro d
  induction d with
  | zero => intro i j hij hi hj; exact hstart hij
  | succ d ih =>
    intro i j hij hi hj
    have hi' : d < i.val := by omega
    have hj' : d < j.val := by omega
    have ho := ih i j hij hi'.le hj'.le
    have hiMove := hm i d hi'
    have hh : leftEntry c i d hi'.le < leftExit c j d hj'.le := by
      by_contra hnot
      have hxi : leftEntry c i d hi'.le ∈
          Set.Icc (leftExit c i d hi'.le) (leftEntry c i d hi'.le) := by
        simp only [leftExit, dite_eq_left hi']
        exact ⟨Nat.succ_le_of_lt hiMove, le_rfl⟩
      have hxj : leftEntry c i d hi'.le ∈
          Set.Icc (leftExit c j d hj'.le) (leftEntry c j d hj'.le) := ⟨not_lt.mp hnot, ho.le⟩
      exact Set.disjoint_left.mp (hd i j (ne_of_lt hij) d hi'.le hj'.le) hxi hxj
    rw [leftExit, dite_eq_left hj'] at hh
    exact hiMove.trans_le (Nat.le_of_lt_succ hh)

theorem leftFrom_legal {N : ℕ} (c : LeftChains N)
    (hm : LeftChainMoves c) (hd : LeftChainsDisjoint c)
    (hstart : StrictMono fun i : Fin (N + 1) => leftEntry c i 0 (by omega)) :
    Legal (leftFromChains c) := by
  have hord := ordered_LeftChains c hm hd hstart
  constructor
  · intro r i j hij
    let k : Fin (N + 1) := ⟨i.val + (N - r.val), by have := i.isLt; have := r.isLt; omega⟩
    let l : Fin (N + 1) := ⟨j.val + (N - r.val), by have := j.isLt; have := r.isLt; omega⟩
    exact hord (N - r.val) k l (Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hij) _))
      (by change N - r.val ≤ i.val + (N - r.val); omega)
      (by change N - r.val ≤ j.val + (N - r.val); omega)
  · intro r hr i
    let d := N - (r + 1)
    have hi : i.val < r + 1 := i.isLt
    let i₀ : Fin (N + 1) := ⟨i.val + d, by dsimp [d]; omega⟩
    let j₀ : Fin (N + 1) := ⟨i.val + d + 1, by dsimp [d]; omega⟩
    have hi₀ : d ≤ i₀.val := by dsimp [i₀]; omega
    have hj₀ : d < j₀.val := by dsimp [j₀]; omega
    have hij : i₀ < j₀ := Fin.lt_def.mpr (by dsimp [i₀, j₀]; omega)
    have hstep : d + 1 = N - r := by dsimp [d]; omega
    have hu := hm j₀ d hj₀
    have hor := hord d i₀ j₀ hij hi₀ hj₀.le
    have he : leftEntry c i₀ d hi₀ < leftExit c j₀ d hj₀.le := by
      by_contra hnot
      have hmem : leftEntry c i₀ d hi₀ ∈
          Set.Icc (leftExit c i₀ d hi₀) (leftEntry c i₀ d hi₀) := by
        refine ⟨?_, le_rfl⟩
        unfold leftExit
        split_ifs with h
        · exact Nat.succ_le_of_lt (hm i₀ d h)
        · exact le_rfl
      exact Set.disjoint_left.mp (hd i₀ j₀ (ne_of_lt hij) d hi₀ hj₀.le)
        hmem ⟨not_lt.mp hnot, hor.le⟩
    rw [leftExit, dite_eq_left hj₀] at he
    have hlow : leftEntry c j₀ (d + 1) (by omega) = leftFromChains c ⟨r, by omega⟩ i := by
      unfold leftEntry leftFromChains
      apply left_chain_entry_congr c
      · change i.val + d + 1 = i.val + (N - r)
        omega
      · exact hstep
    have hupper : leftEntry c j₀ d hj₀.le = leftFromChains c ⟨r + 1, hr⟩ i.succ := by
      unfold leftEntry leftFromChains
      apply left_chain_entry_congr c
      · change i.val + d + 1 = (i.val + 1) + d
        omega
      · rfl
    rw [hlow] at he hu
    rw [hupper] at hu
    exact ⟨Nat.le_of_lt_succ he, hu⟩

def leftLandingWeight {N : ℕ} (a : Rates) (c : LeftChains N) : ℂ :=
  ∏ i : Fin (N + 1), ∏ d : Fin i.val,
    (a.atSite (leftEntry c i (d.val + 1) (by have := d.isLt; omega)) : ℂ)⁻¹

private def leftLandingEquiv (N : ℕ) :
    (Σ i : Fin (N + 1), Fin i.val) ≃ (Σ r : Fin N, Fin (r.val + 1)) where
  toFun p := ⟨⟨N - (p.2.val + 1), by have := p.2.isLt; omega⟩,
    ⟨p.1.val - (p.2.val + 1), by
      change p.1.val - (p.2.val + 1) < N - (p.2.val + 1) + 1
      have := p.1.isLt
      omega⟩⟩
  invFun q := ⟨⟨q.2.val + (N - q.1.val), by have := q.2.isLt; have := q.1.isLt; omega⟩,
    ⟨N - (q.1.val + 1), by
      change N - (q.1.val + 1) < q.2.val + (N - q.1.val)
      have := q.1.isLt
      omega⟩⟩
  left_inv := by
    intro p
    have hd := p.2.isLt
    have hi := p.1.isLt
    apply sigma_fin_ext
    · change p.1.val - (p.2.val + 1) + (N - (N - (p.2.val + 1))) = p.1.val
      omega
    · change N - (N - (p.2.val + 1) + 1) = p.2.val
      omega
  right_inv := by
    intro q
    have hr := q.1.isLt
    apply sigma_fin_ext
    · change N - (N - (q.1.val + 1) + 1) = q.1.val
      omega
    · change q.2.val + (N - q.1.val) - (N - (q.1.val + 1) + 1) = q.2.val
      omega

theorem leftLandingWeight_gibbs {N : ℕ} (a : Rates) (z : Array (N + 1)) :
    leftLandingWeight a (leftToChains z.val) = gibbsWeight a z := by
  rw [gibbsWeight_eq_real]
  push_cast
  unfold leftLandingWeight
  simp_rw [leftEntry_to]
  rw [← Fintype.prod_sigma', ← Fintype.prod_sigma']
  exact Fintype.prod_equiv (leftLandingEquiv N) _ _ (fun _ => rfl)

/-- The prescribed fixed-endpoint paths in the left graph may have the
same spatial coordinate at different terminal levels. -/
abbrev LeftPathFibre {N : ℕ} (v : W (N + 1)) (y : WeakW (N + 1)) :=
  {c : LeftChains N // LeftChainMoves c ∧ LeftChainsDisjoint c ∧
    (∀ i, leftEntry c i 0 (by omega) = v.val i) ∧
    (∀ i, leftEntry c i i.val le_rfl = y.val i)}

def leftPathFibreEquiv {N : ℕ} (v : W (N + 1)) (y : WeakW (N + 1)) :
    {z : Array (N + 1) // topRow z = v ∧ leftEdge z = y.val} ≃ LeftPathFibre v y where
  toFun z :=
    ⟨leftToChains z.val.val, leftChainMoves_to z.val, leftChainsDisjoint_to z.val,
      fun i => by rw [leftChain_start_to, z.property.1],
      fun i => by rw [leftChain_end_to, z.property.2]⟩
  invFun c := by
    have hstart : StrictMono fun i : Fin (N + 1) => leftEntry c.val i 0 (by omega) := by
      intro i j hij
      change leftEntry c.val i 0 _ < leftEntry c.val j 0 _
      rw [c.property.2.2.1 i, c.property.2.2.1 j]
      exact v.property hij
    let z : Array (N + 1) :=
      ⟨leftFromChains c.val, leftFrom_legal c.val c.property.1 c.property.2.1 hstart⟩
    have hchain : leftToChains z.val = c.val := leftTo_from c.val
    refine ⟨z, Subtype.ext ?_, ?_⟩
    · funext i
      rw [← leftChain_start_to z i, hchain, c.property.2.2.1 i]
    · funext i
      rw [← leftChain_end_to z i, hchain, c.property.2.2.2 i]
  left_inv z := Subtype.ext (Subtype.ext (leftFrom_to z.val.val))
  right_inv c := Subtype.ext (leftTo_from c.val)

theorem leftPathFibre_finite {N : ℕ} (v : W (N + 1)) (y : WeakW (N + 1)) :
    Finite (LeftPathFibre v y) := by
  let B := v.val (Fin.last N) + 1
  have hbound (c : LeftPathFibre v y) (i : Fin (N + 1)) (d : Fin (i.val + 1)) :
      c.val i d < B := by
    have hmono (t : ℕ) (ht : t ≤ i.val) :
        leftEntry c.val i t ht ≤ leftEntry c.val i 0 (by omega) := by
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        have ht' : t < i.val := by omega
        exact (c.property.1 i t ht').le.trans (ih ht'.le)
    have h : c.val i d ≤ leftEntry c.val i 0 (by omega) :=
      hmono d.val (Nat.le_of_lt_succ d.isLt)
    rw [c.property.2.2.1 i] at h
    exact Nat.lt_succ_of_le (h.trans (v.property.monotone (Fin.le_last i)))
  let encode (c : LeftPathFibre v y) : (i : Fin (N + 1)) → Fin (i.val + 1) → Fin B :=
    fun i d => ⟨c.val i d, hbound c i d⟩
  apply Finite.of_injective encode
  intro c d he
  apply Subtype.ext
  funext i k
  exact congrArg Fin.val (congrFun (congrFun he i) k)

end EdgeLinkPath
end InhomogeneousModels
