module

public import InhomogeneousModels.EdgeLinkPathLGV
public import InhomogeneousModels.EdgeLinkPathTower
public import InhomogeneousModels.EdgeLinkInverseScalar
public import InhomogeneousModels.RowKilledDiscrete

/-! The right graph in Figure 12. Each path is encoded by the horizontal
positions immediately after descents. The horizontal segment in a layer
is reconstructed as the inclusive integer interval between successive
positions. A path at its terminal layer consists of its endpoint alone. -/

@[expose] public section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace EdgeLinkPath

abbrev RightChains (N : ℕ) := (i : Fin (N + 1)) → Fin (N - i.val + 1) → ℕ

/-- Follow a fixed column down the triangular array. -/
def rightToChains {N : ℕ} (z : RawArray (N + 1)) : RightChains N :=
  fun i d => z ⟨N - d.val, by omega⟩ ⟨i.val, by
    change i.val < N - d.val + 1
    have hi := i.isLt
    have hd := d.isLt
    omega⟩

/-- Recover a triangular array from the landing positions of the paths. -/
def rightFromChains {N : ℕ} (c : RightChains N) : RawArray (N + 1) :=
  fun r j => c ⟨j.val, by have := j.isLt; have := r.isLt; omega⟩ ⟨N - r.val, by
    change N - r.val < N - j.val + 1
    have := j.isLt
    have := r.isLt
    omega⟩

theorem array_entry_congr {N : ℕ} (z : RawArray N) {r s : Fin N}
    {i : Fin (r.val + 1)} {j : Fin (s.val + 1)} (hr : r = s) (hj : i.val = j.val) :
    z r i = z s j := by
  subst s
  rw [Fin.ext hj]

theorem rightFrom_to {N : ℕ} (z : RawArray (N + 1)) :
    rightFromChains (rightToChains z) = z := by
  funext r j
  unfold rightFromChains rightToChains
  apply array_entry_congr
  · apply Fin.ext
    change N - (N - r.val) = r.val
    have := r.isLt
    omega
  · rfl

theorem rightTo_from {N : ℕ} (c : RightChains N) :
    rightToChains (rightFromChains c) = c := by
  funext i d
  unfold rightFromChains rightToChains
  apply congrArg (c i)
  apply Fin.ext
  change N - (N - d.val) = d.val
  have := d.isLt
  omega

def rightChainEquiv (N : ℕ) : RawArray (N + 1) ≃ RightChains N where
  toFun := rightToChains
  invFun := rightFromChains
  left_inv := rightFrom_to
  right_inv := rightTo_from

def chainEntry {N : ℕ} (c : RightChains N) (i : Fin (N + 1)) (d : ℕ)
    (h : d ≤ N - i.val) : ℕ := c i ⟨d, by omega⟩

def chainExit {N : ℕ} (c : RightChains N) (i : Fin (N + 1)) (d : ℕ)
    (h : d ≤ N - i.val) : ℕ :=
  if hd : d < N - i.val then chainEntry c i (d + 1) (by omega)
  else chainEntry c i d h

/-- A source path makes arbitrary horizontal moves, then the single vertical
edge to its next landing. The last descent is the last edge of the path. -/
def RightChainMoves {N : ℕ} (c : RightChains N) : Prop :=
  ∀ (i : Fin (N + 1)) (d : ℕ) (h : d < N - i.val),
    chainEntry c i d (by omega) ≤ chainEntry c i (d + 1) (by omega)

/-- The actual sets of grid vertices occupied by distinct paths are disjoint.
Terminal vertices are included, with no terminal horizontal segment. -/
def RightChainsDisjoint {N : ℕ} (c : RightChains N) : Prop :=
  ∀ (i j : Fin (N + 1)), i ≠ j → ∀ (d : ℕ)
    (hi : d ≤ N - i.val) (hj : d ≤ N - j.val),
    Disjoint (Set.Icc (chainEntry c i d hi) (chainExit c i d hi))
      (Set.Icc (chainEntry c j d hj) (chainExit c j d hj))

theorem rightChain_entry_to {N : ℕ} (z : RawArray (N + 1)) (i : Fin (N + 1)) (d : ℕ)
    (h : d ≤ N - i.val) :
    chainEntry (rightToChains z) i d h = z ⟨N - d, by omega⟩ ⟨i.val, by
      change i.val < N - d + 1
      have := i.isLt
      omega⟩ := rfl

theorem rightChain_exit_to {N : ℕ} (z : RawArray (N + 1)) (i : Fin (N + 1)) (d : ℕ)
    (hd : d < N - i.val) :
    chainExit (rightToChains z) i d hd.le =
      z ⟨N - (d + 1), by omega⟩ ⟨i.val, by
        change i.val < N - (d + 1) + 1
        have := i.isLt
        omega⟩ := by
  simp only [chainExit, dite_eq_left hd, rightChain_entry_to]

theorem rightChainMoves_to {N : ℕ} (z : Array (N + 1)) :
    RightChainMoves (rightToChains z.val) := by
  intro i d hd
  let n := N - (d + 1)
  have h₁ : n + 1 < N + 1 := by dsimp [n]; omega
  have h₂ : i.val < n + 1 := by dsimp [n]; omega
  have hi := (z.property.2 n h₁ ⟨i.val, h₂⟩).1
  simp only [rightChain_entry_to]
  have hn : n + 1 = N - d := by dsimp [n]; omega
  have hrow : (⟨n + 1, h₁⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ := Fin.ext hn
  calc
    _ = z.val ⟨n + 1, h₁⟩ (⟨i.val, h₂⟩ : Fin (n + 1)).castSucc :=
      array_entry_congr z.val hrow.symm rfl
    _ ≤ _ := hi

theorem rightChain_start_to {N : ℕ} (z : Array (N + 1)) (i : Fin (N + 1)) :
    chainEntry (rightToChains z.val) i 0 (by omega) = (topRow z).val i := by
  simp only [rightChain_entry_to, Nat.sub_zero]
  rfl

theorem rightChain_end_to {N : ℕ} (z : Array (N + 1)) (i : Fin (N + 1)) :
    chainEntry (rightToChains z.val) i (N - i.val) le_rfl = rightEdge z i := by
  simp only [rightChain_entry_to]
  unfold rightEdge
  apply array_entry_congr z.val
  · apply Fin.ext
    change N - (N - i.val) = i.val
    have := i.isLt
    omega
  · rfl

theorem rightChainsDisjoint_to {N : ℕ} (z : Array (N + 1)) :
    RightChainsDisjoint (rightToChains z.val) := by
  suffices h : ∀ (i j : Fin (N + 1)), i < j → ∀ (d : ℕ)
      (hi : d ≤ N - i.val) (hj : d ≤ N - j.val),
      chainExit (rightToChains z.val) i d hi < chainEntry (rightToChains z.val) j d hj by
    intro i j hij d hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj =>
        (not_lt_of_ge (hxj.1.trans hxi.2)) (h i j hlt d hi hj)
    · exact Set.disjoint_right.mpr fun x hxj hxi =>
        (not_lt_of_ge (hxi.1.trans hxj.2)) (h j i hgt d hj hi)
  intro i j hij d hi hj
  have hij' := Fin.lt_def.mp hij
  have hlt : d < N - i.val := by omega
  let n := N - (d + 1)
  have h₁ : n + 1 < N + 1 := by dsimp [n]; omega
  have h₂ : i.val < n + 1 := by dsimp [n]; omega
  have hl := (z.property.2 n h₁ ⟨i.val, h₂⟩).2
  have hnn : n + 1 = N - d := by dsimp [n]; omega
  have hr : (⟨n + 1, h₁⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ := Fin.ext hnn
  have he : chainExit (rightToChains z.val) i d hi <
      z.val ⟨N - d, by omega⟩ ⟨i.val + 1, by
        change i.val + 1 < N - d + 1
        omega⟩ := by
    rw [rightChain_exit_to z.val i d hlt]
    exact hl.trans_le (le_of_eq (array_entry_congr z.val hr rfl))
  rw [rightChain_entry_to]
  exact he.trans_le ((z.property.1 _).monotone (Fin.le_def.mpr (by
    change i.val + 1 ≤ j.val
    omega)))

theorem ordered_RightChains {N : ℕ} (c : RightChains N)
    (hm : RightChainMoves c) (hd : RightChainsDisjoint c)
    (hstart : StrictMono fun i : Fin (N + 1) => chainEntry c i 0 (by omega)) :
    ∀ (d : ℕ) (i j : Fin (N + 1)), i < j →
      ∀ (hi : d ≤ N - i.val) (hj : d ≤ N - j.val),
        chainEntry c i d hi < chainEntry c j d hj := by
  intro d
  induction d with
  | zero => intro i j hij hi hj; exact hstart hij
  | succ d ih =>
    intro i j hij hi hj
    have hi' : d ≤ N - i.val := by omega
    have hj' : d ≤ N - j.val := by omega
    have h := ih i j hij hi' hj'
    have hs : d < N - i.val := by omega
    have ht : d < N - j.val := by omega
    have hh : chainExit c i d hi' < chainEntry c j d hj' := by
      by_contra hnot
      have hxi : chainEntry c j d hj' ∈
          Set.Icc (chainEntry c i d hi') (chainExit c i d hi') :=
        ⟨h.le, not_lt.mp hnot⟩
      have hxj : chainEntry c j d hj' ∈
          Set.Icc (chainEntry c j d hj') (chainExit c j d hj') := by
        exact ⟨le_rfl, by simp only [chainExit, dite_eq_left ht]; exact hm j d ht⟩
      exact Set.disjoint_left.mp (hd i j (ne_of_lt hij) d hi' hj') hxi hxj
    rw [chainExit, dite_eq_left hs] at hh
    exact hh.trans_le (hm j d ht)

theorem rightFrom_legal {N : ℕ} (c : RightChains N)
    (hm : RightChainMoves c) (hd : RightChainsDisjoint c)
    (hstart : StrictMono fun i : Fin (N + 1) => chainEntry c i 0 (by omega)) :
    Legal (rightFromChains c) := by
  have hord := ordered_RightChains c hm hd hstart
  constructor
  · intro r i j hij
    have hr := r.isLt
    have hi := i.isLt
    have hj := j.isLt
    exact hord (N - r.val) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      (Fin.lt_def.mpr (Fin.lt_def.mp hij)) (by change N - r.val ≤ N - i.val; omega)
      (by change N - r.val ≤ N - j.val; omega)
  · intro r hr i
    let d := N - (r + 1)
    let i₀ : Fin (N + 1) := ⟨i.val, by
      have h := i.isLt
      change i.val < r + 1 at h
      omega⟩
    let j₀ : Fin (N + 1) := ⟨i.val + 1, by
      have h := i.isLt
      change i.val < r + 1 at h
      omega⟩
    have hi : d < N - i₀.val := by dsimp [d, i₀]; omega
    have hj : d ≤ N - j₀.val := by dsimp [d, j₀]; omega
    have hij : i₀ < j₀ := Fin.lt_def.mpr (by dsimp [i₀, j₀]; omega)
    have hstep : d + 1 = N - r := by dsimp [d]; omega
    have hb := hm i₀ d hi
    have he : chainExit c i₀ d hi.le < chainEntry c j₀ d hj := by
      by_contra hnot
      have hlo := hord d i₀ j₀ hij hi.le hj
      have hmem : chainEntry c j₀ d hj ∈
          Set.Icc (chainEntry c j₀ d hj) (chainExit c j₀ d hj) := by
        constructor
        · exact le_rfl
        · unfold chainExit
          split_ifs with h
          · exact hm j₀ d h
          · exact le_rfl
      exact Set.disjoint_left.mp (hd i₀ j₀ (ne_of_lt hij) d hi.le hj)
        ⟨hlo.le, not_lt.mp hnot⟩ hmem
    rw [chainExit, dite_eq_left hi] at he
    have hs (k : Fin (N + 1)) (h : d + 1 ≤ N - k.val) :
        chainEntry c k (d + 1) h =
          chainEntry c k (N - r) (by omega) := by
      unfold chainEntry
      congr 1
      exact Fin.ext hstep
    rw [hs] at hb he
    exact ⟨hb, he⟩

/-- All landing weights in the right graph, with a separate weight on each
depth so that a depth shift of horizontal coordinates can also be used. -/
def rightLandingWeight {N : ℕ} (ω : ℕ → ℕ → ℂ) (c : RightChains N) : ℂ :=
  ∏ i : Fin (N + 1), ∏ d : Fin (N - i.val),
    ω (d.val + 1) (chainEntry c i (d.val + 1) (by have := d.isLt; omega))

theorem sigma_fin_ext {n : ℕ} {F : Fin n → ℕ}
    {p q : Σ i : Fin n, Fin (F i)} (h₁ : p.1.val = q.1.val) (h₂ : p.2.val = q.2.val) :
    p = q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  have he : i = k := Fin.ext h₁
  subst k
  have he : j = l := Fin.ext h₂
  subst l
  rfl

private def rightLandingEquiv (N : ℕ) :
    (Σ i : Fin (N + 1), Fin (N - i.val)) ≃ (Σ r : Fin N, Fin (r.val + 1)) where
  toFun p := ⟨⟨N - (p.2.val + 1), by have := p.2.isLt; omega⟩,
    ⟨p.1.val, by
      change p.1.val < N - (p.2.val + 1) + 1
      have := p.1.isLt
      have := p.2.isLt
      omega⟩⟩
  invFun q := ⟨⟨q.2.val, by have := q.2.isLt; have := q.1.isLt; omega⟩,
    ⟨N - (q.1.val + 1), by
      change N - (q.1.val + 1) < N - q.2.val
      have := q.2.isLt
      have := q.1.isLt
      omega⟩⟩
  left_inv := by
    intro p
    apply sigma_fin_ext
    · rfl
    · change N - (N - (p.2.val + 1) + 1) = p.2.val
      have := p.2.isLt
      omega
  right_inv := by
    intro q
    apply sigma_fin_ext
    · change N - (N - (q.1.val + 1) + 1) = q.1.val
      have := q.1.isLt
      omega
    · rfl

theorem rightLandingWeight_gibbs {N : ℕ} (a : Rates) (z : Array (N + 1)) :
    rightLandingWeight (fun _ x => (a.atSite x : ℂ)⁻¹) (rightToChains z.val) =
      gibbsWeight a z := by
  rw [gibbsWeight_eq_real]
  push_cast
  unfold rightLandingWeight
  simp_rw [rightChain_entry_to]
  rw [← Fintype.prod_sigma', ← Fintype.prod_sigma']
  exact Fintype.prod_equiv (rightLandingEquiv N) _ _ (fun _ => rfl)

/-- The fixed-endpoint families in the right graph, with source and target
labels paired as in (107). -/
abbrev RightPathFibre {N : ℕ} (v y : W (N + 1)) :=
  {c : RightChains N // RightChainMoves c ∧ RightChainsDisjoint c ∧
    (∀ i, chainEntry c i 0 (by omega) = v.val i) ∧
    (∀ i, chainEntry c i (N - i.val) le_rfl = y.val i)}

def rightPathFibreEquiv {N : ℕ} (v y : W (N + 1)) :
    {z : Array (N + 1) // topRow z = v ∧ rightEdge z = y.val} ≃ RightPathFibre v y where
  toFun z :=
    ⟨rightToChains z.val.val, rightChainMoves_to z.val, rightChainsDisjoint_to z.val,
      fun i => by rw [rightChain_start_to, z.property.1],
      fun i => by rw [rightChain_end_to, z.property.2]⟩
  invFun c := by
    have hstart : StrictMono fun i : Fin (N + 1) => chainEntry c.val i 0 (by omega) := by
      intro i j hij
      change chainEntry c.val i 0 _ < chainEntry c.val j 0 _
      rw [c.property.2.2.1 i, c.property.2.2.1 j]
      exact v.property hij
    let z : Array (N + 1) :=
      ⟨rightFromChains c.val, rightFrom_legal c.val c.property.1 c.property.2.1 hstart⟩
    have hchain : rightToChains z.val = c.val := rightTo_from c.val
    refine ⟨z, Subtype.ext ?_, ?_⟩
    · funext i
      rw [← rightChain_start_to z i, hchain, c.property.2.2.1 i]
    · funext i
      rw [← rightChain_end_to z i, hchain, c.property.2.2.2 i]
  left_inv z := Subtype.ext (Subtype.ext (rightFrom_to z.val.val))
  right_inv c := Subtype.ext (rightTo_from c.val)

theorem rightPathFibre_finite {N : ℕ} (v y : W (N + 1)) : Finite (RightPathFibre v y) := by
  let B := y.val (Fin.last N) + 1
  have hbound (c : RightPathFibre v y) (i : Fin (N + 1)) (d : Fin (N - i.val + 1)) :
      c.val i d < B := by
    have hmono : Monotone (c.val i) := Fin.monotone_iff_le_succ.mpr (fun k =>
      c.property.1 i k.val k.isLt)
    have h := hmono (Fin.le_last d)
    change c.val i d ≤ chainEntry c.val i (N - i.val) le_rfl at h
    rw [c.property.2.2.2 i] at h
    exact Nat.lt_succ_of_le (h.trans (y.property.monotone (Fin.le_last i)))
  let encode (c : RightPathFibre v y) : (i : Fin (N + 1)) → Fin (N - i.val + 1) → Fin B :=
    fun i d => ⟨c.val i d, hbound c i d⟩
  apply Finite.of_injective encode
  intro c d he
  apply Subtype.ext
  funext i k
  exact congrArg Fin.val (congrFun (congrFun he i) k)

/-- One horizontal segment followed by its vertical landing. The weighted
minor counts just the mutually disjoint closed horizontal segments. -/
theorem right_descent_minor (a : Rates) {n : ℕ} (x z : W n) :
    (Matrix.det fun i j : Fin n => psiRight a (x.val i) (z.val j)) =
      if KilledDiscrete.GeometricInterlaces x.val z.val then
        ∏ j, (a.atSite (z.val j) : ℂ)⁻¹ else 0 := by
  let U := KilledDiscrete.indicatorMatrix x.val z.val
  let V : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  have hV : V.det =
      (if KilledDiscrete.GeometricInterlaces x.val z.val then 1 else 0 : ℂ) := by
    have hmap : ((U.det : ℝ) : ℂ) = V.det := RingHom.map_det Complex.ofRealHom U
    rw [← hmap]
    have hU : U.det = if KilledDiscrete.GeometricInterlaces x.val z.val then 1 else 0 :=
      KilledDiscrete.det_indicator x.val z.val x.property z.property
    rw [hU]
    split_ifs <;> simp
  have he : (fun i j : Fin n => psiRight a (x.val i) (z.val j)) =
      Matrix.of (fun i j => (a.atSite (z.val j) : ℂ)⁻¹ * V i j) := by
    funext i j
    change (if x.val i ≤ z.val j then (a.atSite (z.val j) : ℂ)⁻¹ else 0) =
      (a.atSite (z.val j) : ℂ)⁻¹ * (((if x.val i ≤ z.val j then 1 else 0) : ℝ) : ℂ)
    split_ifs <;> simp
  rw [he, Matrix.det_mul_row, hV]
  split_ifs <;> simp

theorem forwardRightHat_zero_of_source_high (a : Rates) {N : ℕ} (v y : W (N + 1))
    (i : Fin (N + 1)) (hi : ∀ j, y.val j < v.val i) :
    forwardRightHat a v y = 0 := by
  unfold forwardRightHat
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j =>
    EdgeLinkInverse.rightPower_zero_of_lt a (N - j.val) _ _ (hi j))

/-- The zero-descent endpoint is the stationary top-right vertex. -/
theorem forwardRightHat_zero_of_mismatched_last (a : Rates) {N : ℕ} (v y : W (N + 1))
    (h : v.val (Fin.last N) ≠ y.val (Fin.last N)) :
    forwardRightHat a v y = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · unfold forwardRightHat
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last N)
    intro i
    have hn : v.val i ≠ y.val (Fin.last N) :=
      ((v.property.monotone (Fin.le_last i)).trans_lt hlt).ne
    simp [kernelPower, delta, hn]
  · exact forwardRightHat_zero_of_source_high a v y (Fin.last N)
      (fun j => (y.property.monotone (Fin.le_last j)).trans_lt hgt)

/-- Peel the stationary path. Each remaining entry makes its first descent
strictly before the terminal layer and then follows the lower graph. -/
theorem forwardRightHat_first_descent_matrix (a : Rates) {N : ℕ} (v y : W (N + 1 + 1))
    (h : v.val (Fin.last (N + 1)) = y.val (Fin.last (N + 1))) :
    forwardRightHat a v y =
      Matrix.det (fun i j : Fin (N + 1) => ∑' u,
        psiRight a ((prefixRight v).val i) u *
          kernelPower (psiRight a) (N - j.val) u ((prefixRight y).val j)) := by
  let M : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℂ :=
    fun i j => kernelPower (psiRight a) (N + 1 - j.val) (v.val i) (y.val j)
  let last := Fin.last (N + 1)
  change M.det = _
  rw [Matrix.det_succ_column M last, Finset.sum_eq_single last]
  · have ha : M last last = 1 := by simp [M, last, kernelPower, delta, h]
    have hs : (-1 : ℂ) ^ (last.val + last.val) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hs, ha, mul_one, one_mul]
    congr 1
    funext i j
    simp only [last, Fin.succAbove_last]
    change kernelPower (psiRight a) (N + 1 - j.val) (v.val i.castSucc) (y.val j.castSucc) = _
    have hpow : N + 1 - j.val = (N - j.val) + 1 := by have := j.isLt; omega
    rw [hpow]
    rfl
  · intro i _ hi
    have hval : v.val i ≠ y.val last := by
      rw [← h]
      exact fun he => hi (v.property.injective he)
    have hm : M i last = 0 := by simp [M, last, kernelPower, delta, hval]
    rw [hm, mul_zero, zero_mul]
  · simp

private theorem right_layer_interlaces {N : ℕ} (v : W (N + 1 + 1)) (w : W (N + 1))
    (hw : ∀ i, w.val i < v.val (Fin.last (N + 1))) :
    KilledDiscrete.GeometricInterlaces (prefixRight v).val w.val ↔ Interlaces w.val v.val := by
  constructor
  · rintro ⟨hl, hr⟩ i
    refine ⟨hl i, ?_⟩
    by_cases hi : i.val + 1 < N + 1
    · exact hr i ⟨i.val + 1, hi⟩ (show i.val < i.val + 1 by omega)
    · have he : i.succ = Fin.last (N + 1) := by
        apply Fin.ext
        change i.val + 1 = N + 1
        have := i.isLt
        omega
      rw [he]
      exact hw i
  · intro h
    refine ⟨fun i => (h i).1, ?_⟩
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (h i).2.trans_le (v.property.monotone hij')

/-- Weighted Figure 12 right path factorization across the first descent.
The outgoing path endpoints bound the remaining first-level landings
strictly below the stationary rightmost vertex. -/
theorem forwardRightHat_peel (a : Rates) {N : ℕ} (v y : W (N + 1 + 1))
    (h : v.val (Fin.last (N + 1)) = y.val (Fin.last (N + 1))) :
    forwardRightHat a v y =
      ∑' w : W (N + 1), (weightedLink a v w : ℂ) * forwardRightHat a w (prefixRight y) := by
  let M := v.val (Fin.last (N + 1))
  let A (i : Fin (N + 1)) (u : ℕ) := psiRight a ((prefixRight v).val i) u
  let B (u : ℕ) (j : Fin (N + 1)) :=
    kernelPower (psiRight a) (N - j.val) u ((prefixRight y).val j)
  have hb (u : ℕ) (hu : M ≤ u) (j : Fin (N + 1)) : B u j = 0 := by
    apply EdgeLinkInverse.rightPower_zero_of_lt
    have hj : j.castSucc < Fin.last (N + 1) := j.isLt
    exact ((y.property hj).trans_le (by simpa [M, h] using hu))
  rw [forwardRightHat_first_descent_matrix a v y h,
    det_descent_layer (M := M) A B (fun u hu => Or.inr (hb u hu))]
  apply tsum_congr
  intro w
  change (Matrix.det fun i j : Fin (N + 1) => psiRight a ((prefixRight v).val i) (w.val j)) *
      forwardRightHat a w (prefixRight y) = _
  by_cases hw : ∀ i, w.val i < M
  · rw [right_descent_minor, right_layer_interlaces v w hw, weightedLink]
    split_ifs <;> push_cast <;> simp
  · obtain ⟨i, hi⟩ := not_forall.mp hw
    have hf : forwardRightHat a w (prefixRight y) = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i (hb (w.val i) (Nat.le_of_not_gt hi))
    rw [hf, mul_zero, mul_zero]

theorem right_fibre_eq_forwardRightHat (a : Rates) (N : ℕ) (v y : W (N + 1)) :
    (∑' z, fibreWeight a rightEdge v y.val z) = forwardRightHat a v y := by
  induction N with
  | zero =>
    rw [fibreWeight_one_tsum a v rightEdge (fun z => rightEdge_top z)]
    change delta (v.val 0) (y.val 0) =
      (Matrix.of (fun i j : Fin 1 => delta (v.val i) (y.val j))).det
    rw [Matrix.det_fin_one]
    rfl
  | succ N ih =>
    by_cases h : v.val (Fin.last (N + 1)) = y.val (Fin.last (N + 1))
    · rw [right_fibre_peel a v y h, forwardRightHat_peel a v y h]
      exact tsum_congr (fun w => congrArg (fun b => (weightedLink a v w : ℂ) * b)
        (ih w (prefixRight y)))
    · rw [forwardRightHat_zero_of_mismatched_last a v y h]
      simp only [fibreWeight_eq_zero_of_right_top_ne a v y h, tsum_zero]

end EdgeLinkPath

/-- Proposition 9.2, right-edge graph, equation (107). -/
theorem proposition92_right : EdgeLinkPath.RightHatPathIdentity := by
  intro a N v y
  exact EdgeLinkPath.right_fibre_eq_forwardRightHat a N v y ▸
    (EdgeLinkPath.fibreWeight_summable a rightEdge v y.val).hasSum

/-- The determinant also sums the actual right-graph landing weights over
the source path families. -/
theorem proposition92_right_paths (a : Rates) {N : ℕ} (v y : W (N + 1)) :
    HasSum (fun c : EdgeLinkPath.RightPathFibre v y =>
      EdgeLinkPath.rightLandingWeight (fun _ x => (a.atSite x : ℂ)⁻¹) c.val)
      (forwardRightHat a v y) := by
  have h := EdgeLinkPath.fibreWeight_hasSum_on_projection a rightEdge v y.val
    (proposition92_right a N v y)
  let e := EdgeLinkPath.rightPathFibreEquiv v y
  have hh := e.symm.hasSum_iff.mpr h
  apply hh.congr_fun
  intro c
  have he : EdgeLinkPath.rightToChains (e.symm c).val.val = c.val :=
    congrArg Subtype.val (e.apply_symm_apply c)
  rw [← he, EdgeLinkPath.rightLandingWeight_gibbs]
  rfl

end InhomogeneousModels
