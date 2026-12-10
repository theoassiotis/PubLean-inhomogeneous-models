module

public import InhomogeneousModels.BernoulliCouplingBackward

/-! Deterministic resolution of the independent-coordinate recursion by the
blocking, pushing and killing boundaries (71)--(73). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace BernoulliCoupling

/-- The two boundary values allowed by (71) and (72), in either direction. -/
def BoundaryEquivalent {n : ℕ} (x : Row n) (u v : ℕ) : Prop :=
  u = v ∨ ∃ i, (u = x i ∧ v = x i + 1) ∨ (v = x i ∧ u = x i + 1)

theorem blockKernel_boundary_congr {a : Rates} {K : ℕ → ℕ → ℝ} (hK : PrefixDual a K)
    {n : ℕ} (x x' : Row n) (y z y' : Row (n + 1))
    (h : ∀ j, BoundaryEquivalent x (y j) (z j)) :
    blockKernel a K x x' y y' = blockKernel a K x x' z y' := by
  have local_eq (v : Row (n + 1)) (j : Fin (n + 1)) (u : ℕ)
      (hh : BoundaryEquivalent x (v j) u) :
      blockKernel a K x x' v y' = blockKernel a K x x' (Function.update v j u) y' := by
    rcases hh with he | ⟨i, he | he⟩
    · rw [← he, Function.update_eq_self]
    · have hb := blockKernel_upper_boundary hK x x' v y' i j he.1
      simpa [rowJump, he.1, he.2] using hb.symm
    · let w := Function.update v j (x i)
      have hw : w j = x i := by simp [w]
      have hb := blockKernel_upper_boundary hK x x' w y' i j hw
      have hv : rowJump w j = v := by
        ext k
        by_cases hk : k = j
        · subst k; simpa [rowJump, hw] using he.2.symm
        · simp [rowJump, w, hk]
      rw [hv] at hb
      simpa [w, he.1] using hb
  have hs (s : Finset (Fin (n + 1))) :
      blockKernel a K x x' y y' = blockKernel a K x x' (s.piecewise z y) y' := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.piecewise_insert]
      exact ih.trans (local_eq _ j _ (by simpa [Finset.piecewise, hj] using h j))
  simpa using hs Finset.univ

/-- The clipping rule changes a free upper draw only at one of the two
source boundaries. This is precisely the deterministic content of (71),(72). -/
theorem clipped_boundaryEquivalent {n : ℕ} (x : W n) (y : W (n + 1))
    (hint : Interlaces x.val y.val) (lower : W n)
    (hmoves : BernoulliRowMoves x.val lower.val) (j : Fin (n + 1)) (b : Bool) :
    BoundaryEquivalent lower.val (y.val j + if b then 1 else 0)
      (capAt (rowCap lower.val j)
        (max (y.val j + if b then 1 else 0) (rowFloor lower.val j))) := by
  let u := y.val j + if b then 1 else 0
  have hu : y.val j ≤ u ∧ u ≤ y.val j + 1 := by dsimp [u]; split <;> omega
  have hf : rowFloor lower.val j ≤ y.val j + 1 := by
    refine Fin.cases (by simp) (fun i => ?_) j
    rw [rowFloor_succ]
    have hm := hmoves i
    have hi := (hint i).2
    omega
  have hc : ∀ stop, rowCap lower.val j = some stop → y.val j ≤ stop := by
    intro stop hs
    unfold rowCap at hs
    split_ifs at hs with hj
    have he := Option.some.inj hs
    have hi := (hint ⟨j.val, hj⟩).1
    have hm := hmoves ⟨j.val, hj⟩
    change y.val j ≤ stop
    simpa only [Fin.castSucc_mk, he] using hi.trans hm.1
  by_cases hfloor : u < rowFloor lower.val j
  · have huf : u = y.val j := by omega
    have hff : rowFloor lower.val j = y.val j + 1 := by omega
    have hj : 0 < j.val := by
      by_contra hh
      have hj0 : j.val = 0 := by omega
      simp [rowFloor, hj0] at hfloor
    let i : Fin n := ⟨j.val - 1, by omega⟩
    have hfi : rowFloor lower.val j = lower.val i + 1 := by simp [rowFloor, hj, i]
    have hu' : u = lower.val i := by omega
    have hcap : capAt (rowCap lower.val j) (max u (rowFloor lower.val j)) = lower.val i + 1 := by
      rw [max_eq_right hfloor.le, hfi]
      cases hs : rowCap lower.val j with
      | none => rfl
      | some stop =>
        have hh : lower.val i + 1 ≤ stop := by
          have h := rowFloor_le_cap lower j stop hs
          omega
        change min stop (lower.val i + 1) = lower.val i + 1
        exact min_eq_right hh
    exact Or.inr ⟨i, Or.inl ⟨hu', hcap⟩⟩
  · have hm : max u (rowFloor lower.val j) = u := max_eq_left (by omega)
    rw [hm]
    cases hs : rowCap lower.val j with
    | none => exact Or.inl rfl
    | some stop =>
      by_cases hstop : u ≤ stop
      · exact Or.inl (by change u = min stop u; exact (min_eq_right hstop).symm)
      · have hs' := hc stop hs
        have hu' : u = stop + 1 := by omega
        have hj : j.val < n := by
          unfold rowCap at hs
          split_ifs at hs with hj
          exact hj
        let i : Fin n := ⟨j.val, hj⟩
        have hsi : stop = lower.val i := by
          have hh : some (lower.val i) = some stop := by simpa [rowCap, hj, i] using hs
          exact (Option.some.inj hh).symm
        exact Or.inr ⟨i, Or.inr ⟨by change min stop u = lower.val i; omega, by omega⟩⟩

/-- Unit forward moves from a chamber can lose strictness only by a
collision; particles cannot reverse their order in one Bernoulli step. -/
theorem bernoulli_not_strict_collision {n : ℕ} (x : W n) (z : Row n)
    (hm : BernoulliRowMoves x.val z) (hz : ¬ StrictMono z) :
    ∃ i j, i ≠ j ∧ z i = z j := by
  by_contra hn
  push Not at hn
  apply hz
  intro i j hij
  have hx := x.property hij
  have hi := hm i
  have hj := hm j
  have hne : z i ≠ z j := hn i j (ne_of_lt hij)
  omega

theorem drawnLower_moves {n : ℕ} (x : Row n) (draw : Index n → Bool) :
    BernoulliRowMoves x (drawnLower x draw) := by
  intro i
  simp only [drawnLower]
  split <;> omega

/-- Free upper draws and the literal clipped update have the same Q value.
All blocking and pushing corrections are finite applications of (71),(72). -/
theorem blockKernel_resolve {a : Rates} {K : ℕ → ℕ → ℝ} (hK : PrefixDual a K)
    {n : ℕ} (x : W n) (y : W (n + 1)) (hint : Interlaces x.val y.val)
    (draw : Index n → Bool) (hlower : StrictMono (drawnLower x.val draw))
    (x' : Row n) (y' : Row (n + 1)) :
    blockKernel a K (drawnLower x.val draw) x' (drawnUpper y.val draw) y' =
      blockKernel a K (drawnLower x.val draw) x'
        (bernoulliRowUpdate y.val (drawnLower x.val draw)
          (fun j => if draw (Sum.inl j) then 1 else 0)) y' := by
  apply blockKernel_boundary_congr hK
  intro j
  exact clipped_boundaryEquivalent x y hint ⟨_, hlower⟩ (drawnLower_moves _ _) j _

/-- The complete one-step boundary/terminal calculation. A colliding lower
row is killed by (73); otherwise clipping yields a legal terminal state and
the terminal determinant is the delta mass. -/
theorem Q_nil_resolve (a : Rates) {n : ℕ} (x x' : W n) (y y' : W (n + 1))
    (hint : Interlaces x.val y.val) (hint' : Interlaces x'.val y'.val)
    (draw : Index n → Bool) :
    Q a [] (drawnLower x.val draw) x'.val (drawnUpper y.val draw) y'.val =
      (delta (drawnLower x.val draw) x'.val : ℝ) *
        delta (bernoulliRowUpdate y.val (drawnLower x.val draw)
          (fun j => if draw (Sum.inl j) then 1 else 0)) y'.val := by
  by_cases hlower : StrictMono (drawnLower x.val draw)
  · let z : W n := ⟨_, hlower⟩
    let upper := bernoulliRowUpdate y.val z.val (fun j => if draw (Sum.inl j) then 1 else 0)
    have hdraw (j : Fin (n + 1)) : (if draw (Sum.inl j) then 1 else 0) ≤ (1 : ℕ) := by
      split <;> omega
    have hlegal := bernoulliRowUpdate_legal y x z hint (drawnLower_moves _ _) _ hdraw
    let v : W (n + 1) := ⟨upper, hlegal.2.2⟩
    have hb := blockKernel_resolve (scalarKernel_prefixDual a []) x y hint draw hlower x'.val y'.val
    change Q a [] z.val x'.val (drawnUpper y.val draw) y'.val =
      Q a [] z.val x'.val v.val y'.val at hb
    rw [hb, Q_nil a z x' v y' hlegal.2.1 hint']
    simp only [delta]
    congr 1 <;> simp only [Subtype.ext_iff] <;> rfl
  · obtain ⟨i, j, hij, he⟩ := bernoulli_not_strict_collision x _ (drawnLower_moves _ _) hlower
    rw [Q_lower_collision a [] _ _ _ _ i j hij he]
    have hne : drawnLower x.val draw ≠ x'.val := by
      intro hh
      exact hlower (hh.symm ▸ x'.property)
    simp [delta, hne]

end BernoulliCoupling
end InhomogeneousModels
