module

public import InhomogeneousModels.EdgeLinkPath
public import InhomogeneousModels.DiscreteGibbs
public import InhomogeneousModels.EdgeCoordinates

/-! The literal fixed-top array sums can be peeled one level at a time.
This is the array side of the weighted Figure 12 layer factorization. -/

@[expose] public section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace EdgeLinkPath

theorem hatTower_eq_gibbsWeight {N : ℕ} (a : Rates) (z : Array (N + 1)) :
    hatTower a (topRow z) z = gibbsWeight a z := by simp [hatTower]

theorem gibbsWeight_peel {N : ℕ} (a : Rates) (z : Array (N + 1 + 1)) :
    gibbsWeight a z =
      (weightedLink a (topRow z) (topRow (arrayPrefix z)) : ℂ) *
        gibbsWeight a (arrayPrefix z) := by
  rw [gibbsWeight_eq_real, gibbsWeight_eq_real,
    weightedLink, ite_eq_left (topRow_arrayPrefix_interlaces z)]
  push_cast
  rw [Fin.prod_univ_castSucc]
  exact mul_comm _ _

private def topFibreEquiv {N : ℕ} (v : W (N + 1 + 1)) :
    {z : Array (N + 1) // Interlaces (topRow z).val v.val} ≃
      {z : Array (N + 1 + 1) // topRow z = v} where
  toFun z := ⟨arraySnoc z.val v z.property, topRow_arraySnoc _ _ _⟩
  invFun z := ⟨arrayPrefix z.val, by
    have he := congrArg (fun w : W (N + 1 + 1) => w.val) z.property
    rw [← he]
    exact topRow_arrayPrefix_interlaces z.val⟩
  left_inv z := Subtype.ext (arrayPrefix_arraySnoc z.val v z.property)
  right_inv z := by
    obtain ⟨z, hz⟩ := z
    subst v
    exact Subtype.ext (arraySnoc_prefix_topRow z)

theorem weightedLink_eq_zero_of_not_interlaces {N : ℕ} (a : Rates) (v : W (N + 1))
    (w : W N) (h : ¬ Interlaces w.val v.val) : weightedLink a v w = 0 := by
  simp [weightedLink, h]

theorem fibreWeight_peel {N : ℕ} (a : Rates) (v : W (N + 1 + 1))
    (edgeHigh : Array (N + 1 + 1) → Fin (N + 1 + 1) → ℕ)
    (edgeLow : Array (N + 1) → Fin (N + 1) → ℕ)
    (yHigh : Fin (N + 1 + 1) → ℕ) (yLow : Fin (N + 1) → ℕ)
    (hmatch : ∀ z, topRow z = v → (edgeHigh z = yHigh ↔ edgeLow (arrayPrefix z) = yLow)) :
    (∑' z, fibreWeight a edgeHigh v yHigh z) =
      ∑' w : W (N + 1), (weightedLink a v w : ℂ) *
        ∑' z, fibreWeight a edgeLow w yLow z := by
  let F := fibreWeight a edgeHigh v yHigh
  let G (q : Array (N + 1)) :=
    (weightedLink a v (topRow q) : ℂ) * fibreWeight a edgeLow (topRow q) yLow q
  let e := topFibreEquiv v
  have he (q : {z : Array (N + 1) // Interlaces (topRow z).val v.val}) :
      F (e q).val = G q.val := by
    let z := arraySnoc q.val v q.property
    have hz : topRow z = v := topRow_arraySnoc _ _ _
    have hp : arrayPrefix z = q.val := arrayPrefix_arraySnoc _ _ _
    have hf := hmatch z hz
    rw [hp] at hf
    change fibreWeight a edgeHigh v yHigh z = _
    simp only [fibreWeight, hf, hatTower, hz, ite_true, G]
    rw [gibbsWeight_peel, hz, hp]
    split_ifs <;> simp
  have hF (q : Array (N + 1 + 1)) (hq : topRow q ≠ v) : F q = 0 := by
    simp [F, fibreWeight, hatTower, Ne.symm hq]
  have hG (q : Array (N + 1)) (hq : ¬ Interlaces (topRow q).val v.val) : G q = 0 := by
    simp [G, weightedLink, hq]
  have hsum : (∑' q, F q) = ∑' q, G q := by
    rw [← tsum_subtype_eq_of_support_subset (s := {q | topRow q = v})
      (fun q hq => by by_contra hn; exact hq (hF q hn))]
    change (∑' q : {q : Array (N + 1 + 1) // topRow q = v}, F q.val) = _
    rw [← e.tsum_eq (fun q => F q.val)]
    simp only [he]
    exact tsum_subtype_eq_of_support_subset (s := {q | Interlaces (topRow q).val v.val})
      (fun q hq => by by_contra hn; exact hq (hG q hn))
  have hsG : Summable G := by
    have hsF : Summable F := fibreWeight_summable a edgeHigh v yHigh
    have hfibre := hsF.comp_injective (Subtype.val_injective (p := fun q => topRow q = v))
    have hgsub := (e.summable_iff.mpr hfibre).congr he
    let down (q : {q : Array (N + 1) // Interlaces (topRow q).val v.val}) := q.val
    have hi : Function.Injective down := Subtype.val_injective
    exact ((hi.hasSum_iff (f := G)
      (fun q hq => hG q (fun h => hq ⟨⟨q, h⟩, rfl⟩))).mp hgsub.hasSum).summable
  have heach (w : W (N + 1)) :
      (∑' q : {q : Array (N + 1) // topRow q = w}, G q.val) =
        (weightedLink a v w : ℂ) * ∑' q, fibreWeight a edgeLow w yLow q := by
    have hterm (q : {q : Array (N + 1) // topRow q = w}) :
        G q.val = (weightedLink a v w : ℂ) * fibreWeight a edgeLow w yLow q.val := by
      simp only [G, q.property]
    simp only [hterm, tsum_mul_left]
    congr 1
    exact tsum_subtype_eq_of_support_subset (s := {q | topRow q = w})
      (fun q hq => by by_contra hn; exact hq (by
        simp [fibreWeight, hatTower, Ne.symm (show topRow q ≠ w from hn)]))
  change (∑' q, F q) = _
  rw [hsum]
  let split := Equiv.sigmaFiberEquiv (@topRow N)
  rw [← split.tsum_eq G]
  exact (split.summable_iff.mpr hsG).tsum_sigma.trans (tsum_congr heach)

theorem rightEdge_prefix {N : ℕ} (z : Array (N + 1 + 1)) (i : Fin (N + 1)) :
    rightEdge (arrayPrefix z) i = rightEdge z i.castSucc := rfl

theorem rightEdge_top {N : ℕ} (z : Array (N + 1)) :
    rightEdge z (Fin.last N) = (topRow z).val (Fin.last N) := rfl

theorem leftEdge_prefix {N : ℕ} (z : Array (N + 1 + 1)) (i : Fin (N + 1)) :
    leftEdge (arrayPrefix z) i = leftEdge z i.succ := by
  unfold leftEdge arrayPrefix rawArrayPrefix
  simp only [Fin.val_succ, Fin.castSucc_mk]
  apply congrArg (fun k : Fin (N + 1 + 1) => z.val k 0)
  apply Fin.ext
  change N + 1 - 1 - i.val = N + 1 + 1 - 1 - (i.val + 1)
  omega

theorem leftEdge_top {N : ℕ} (z : Array (N + 1)) :
    leftEdge z 0 = (topRow z).val 0 := by
  unfold leftEdge topRow
  apply congrArg (fun k : Fin (N + 1) => z.val k 0)
  apply Fin.ext
  simp

theorem fibreWeight_eq_zero_of_right_top_ne {N : ℕ} (a : Rates) (v y : W (N + 1))
    (h : v.val (Fin.last N) ≠ y.val (Fin.last N)) (z : Array (N + 1)) :
    fibreWeight a rightEdge v y.val z = 0 := by
  by_cases hz : topRow z = v
  · by_cases he : rightEdge z = y.val
    · exact (h (by simpa only [rightEdge_top, hz] using congrFun he (Fin.last N))).elim
    · simp [fibreWeight, he]
  · simp [fibreWeight, hatTower, Ne.symm hz]

theorem fibreWeight_eq_zero_of_left_top_ne {N : ℕ} (a : Rates) (v : W (N + 1))
    (y : WeakW (N + 1)) (h : v.val 0 ≠ y.val 0) (z : Array (N + 1)) :
    fibreWeight a leftEdge v y.val z = 0 := by
  by_cases hz : topRow z = v
  · by_cases he : leftEdge z = y.val
    · exact (h (by simpa only [leftEdge_top, hz] using congrFun he 0)).elim
    · simp [fibreWeight, he]
  · simp [fibreWeight, hatTower, Ne.symm hz]

def prefixRight {N : ℕ} (y : W (N + 1)) : W N :=
  ⟨fun i => y.val i.castSucc, fun _ _ hij => y.property hij⟩

def tailLeft {N : ℕ} (y : WeakW (N + 1)) : WeakW N :=
  ⟨fun i => y.val i.succ, fun _ _ hij => y.property (Fin.succ_le_succ_iff.mpr hij)⟩

theorem right_fibre_peel {N : ℕ} (a : Rates) (v y : W (N + 1 + 1))
    (h : v.val (Fin.last (N + 1)) = y.val (Fin.last (N + 1))) :
    (∑' z, fibreWeight a rightEdge v y.val z) =
      ∑' w : W (N + 1), (weightedLink a v w : ℂ) *
        ∑' z, fibreWeight a rightEdge w (prefixRight y).val z := by
  apply fibreWeight_peel
  intro z hz
  constructor
  · intro he
    funext i
    exact (rightEdge_prefix z i).trans (congrFun he i.castSucc)
  · intro he
    funext i
    induction i using Fin.lastCases with
    | last => rw [rightEdge_top, hz, h]
    | cast i => exact (rightEdge_prefix z i).symm.trans (congrFun he i)

theorem left_fibre_peel {N : ℕ} (a : Rates) (v : W (N + 1 + 1))
    (y : WeakW (N + 1 + 1)) (h : v.val 0 = y.val 0) :
    (∑' z, fibreWeight a leftEdge v y.val z) =
      ∑' w : W (N + 1), (weightedLink a v w : ℂ) *
        ∑' z, fibreWeight a leftEdge w (tailLeft y).val z := by
  apply fibreWeight_peel
  intro z hz
  constructor
  · intro he
    funext i
    exact (leftEdge_prefix z i).trans (congrFun he i.succ)
  · intro he
    funext i
    induction i using Fin.cases with
    | zero => rw [leftEdge_top, hz, h]
    | succ i => exact (leftEdge_prefix z i).symm.trans (congrFun he i)

theorem topRow_one_injective : Function.Injective (topRow (N := 0)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp)
  subst i
  exact congrArg Subtype.val h

theorem fibreWeight_one_tsum (a : Rates) (v : W 1) (edge : Array 1 → Fin 1 → ℕ)
    (he : ∀ z, edge z 0 = (topRow z).val 0) (y : Fin 1 → ℕ) :
    (∑' z, fibreWeight a edge v y z) = delta (v.val 0) (y 0) := by
  let z₀ := rightEdgeLift v
  have hz : topRow z₀ = v := Subtype.ext (by funext i; have hi : i = 0 := Fin.ext (by have := i.isLt; simp); subst i; rfl)
  rw [tsum_eq_single z₀]
  · have hy : edge z₀ = y ↔ v.val 0 = y 0 := by
      constructor
      · intro h
        simpa only [he, hz] using congrFun h 0
      · intro h
        funext i
        have hi : i = 0 := Fin.ext (by have := i.isLt; simp)
        subst i
        rw [he, hz, h]
    simp [fibreWeight, hatTower, hz, gibbsWeight, hy, delta]
  · intro z hne
    have h : v ≠ topRow z := by
      intro hh
      exact hne (topRow_one_injective (hh.symm.trans hz.symm))
    simp [fibreWeight, hatTower, h]

/-- Restrict the exact edge sum to arrays with the specified top and edge. -/
theorem fibreWeight_hasSum_on_projection {N : ℕ} (a : Rates)
    (edge : Array (N + 1) → Fin (N + 1) → ℕ)
    (v : W (N + 1)) (y : Fin (N + 1) → ℕ) {r : ℂ}
    (h : HasSum (fibreWeight a edge v y) r) :
    HasSum (fun z : {z : Array (N + 1) // topRow z = v ∧ edge z = y} =>
      gibbsWeight a z.val) r := by
  let inc (z : {z : Array (N + 1) // topRow z = v ∧ edge z = y}) := z.val
  have hi : Function.Injective inc := Subtype.val_injective
  have hzero (z : Array (N + 1)) (hz : z ∉ Set.range inc) : fibreWeight a edge v y z = 0 := by
    by_cases htop : topRow z = v
    · have hedge : edge z ≠ y := fun he => hz ⟨⟨z, htop, he⟩, rfl⟩
      simp [fibreWeight, hedge]
    · simp [fibreWeight, hatTower, Ne.symm htop]
  have hsub := (hi.hasSum_iff hzero).mpr h
  apply hsub.congr_fun
  intro z
  simp [inc, fibreWeight, hatTower, z.property.1, z.property.2]

/-- Finite layer factorization of the path matrix. The cutoff is exact if
every excluded vertex has either a zero incoming column or a zero outgoing
row. The sorted intermediate row records the disjoint path positions. -/
theorem det_descent_layer {n M : ℕ} (A : Fin n → ℕ → ℂ) (B : ℕ → Fin n → ℂ)
    (hout : ∀ k, M ≤ k → (∀ i, A i k = 0) ∨ (∀ j, B k j = 0)) :
    (Matrix.det fun i j : Fin n => ∑' k, A i k * B k j) =
      ∑' w : W n, (Matrix.det fun i j : Fin n => A i (w.val j)) *
        (Matrix.det fun i j : Fin n => B (w.val i) j) := by
  let f (w : W n) :=
    (Matrix.det fun i j : Fin n => A i (w.val j)) *
      (Matrix.det fun i j : Fin n => B (w.val i) j)
  have hs : Function.support f ⊆ Set.range (@liftFiniteRow n M) := by
    intro w hw
    have hb : ∀ j, w.val j < M := by
      by_contra h
      obtain ⟨j, hj⟩ := not_forall.mp h
      rcases hout (w.val j) (Nat.le_of_not_gt hj) with hA | hB
      · exact hw (by
          unfold f
          rw [Matrix.det_eq_zero_of_column_eq_zero j hA, zero_mul])
      · exact hw (by
          unfold f
          have hz : (Matrix.det fun i j : Fin n => B (w.val i) j) = 0 :=
            Matrix.det_eq_zero_of_row_eq_zero j hB
          rw [hz, mul_zero])
    let w' : DetStructures.KM.FiniteCauchyBinet.Increasing n M :=
      ⟨fun j => ⟨w.val j, hb j⟩, fun _ _ hij => w.property hij⟩
    exact ⟨w', Subtype.ext rfl⟩
  change _ = ∑' w, f w
  rw [← liftFiniteRow_injective.tsum_eq hs, tsum_fintype]
  have hfinite := DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp
    (fun i (k : Fin M) => A i k.val) (fun (k : Fin M) j => B k.val j)
  have he (i j : Fin n) :
      (∑' k, A i k * B k j) = ∑ k : Fin M, A i k.val * B k.val j := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => A i k * B k j) M,
      tsum_eq_sum (s := Finset.range M)]
    intro k hk
    rcases hout k (Nat.le_of_not_gt (Finset.mem_range.not.mp hk)) with hA | hB
    · rw [hA, zero_mul]
    · rw [hB, mul_zero]
  simp only [he]
  exact hfinite

end EdgeLinkPath
end InhomogeneousModels
