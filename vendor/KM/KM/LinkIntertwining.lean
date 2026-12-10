module

public import KM.Reversibility
public import KM.BoundedKarlinMcGregor
public import DetStructures.Intertwining.CauchyBinet

/-! Weighted one-particle links and the same-size link determinant.
The full unbounded source intertwining is not assumed here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
namespace KM.LinkIntertwining

/-- Weighted Siegmund order kernel, retaining arbitrary ENNReal mass. -/
def weightedOrder (R : Rates) (x y : Site R.lattice) : ℝ≥0∞ :=
  ENNReal.ofReal (weight R y.val) * if y ≤ x then 1 else 0

/-- Reversibility and source Siegmund duality imply the one-particle link
identity. No finiteness or totalized real sum is used. -/
theorem oneParticle_link (R : Rates) (hR : PositiveRates R) (hS : SiegmundDuality R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site R.lattice) :
    (∑' z, transitionMass R true t x z * weightedOrder R z y) =
      ∑' z, weightedOrder R x z * transitionMass R false t z y := by
  calc
    _ = ENNReal.ofReal (weight R y.val) *
        ∑' z, if y ≤ z then transitionMass R true t x z else 0 := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      by_cases h : y ≤ z <;> simp [weightedOrder, h, mul_comm]
    _ = ENNReal.ofReal (weight R y.val) *
        ∑' z, if z ≤ x then transitionMass R false t y z else 0 := by rw [hS t ht y x]
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      by_cases h : z ≤ x
      · simp only [ite_eq_left h, weightedOrder, mul_one]
        exact Reversibility.transitionMass_balance R hR false t y z
      · simp [weightedOrder, h]

theorem bounded_oneParticle_link (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (x y : Site E.rates.lattice) :
    (∑' z, transitionMass E.rates true t x z * weightedOrder E.rates z y) =
      ∑' z, weightedOrder E.rates x z * transitionMass E.rates false t z y :=
  oneParticle_link E.rates E.positive (FiniteBoxComparison.siegmund_duality E) t ht x y

def oneChamber {L : Lattice} (x : Site L) : Chamber L 1 :=
  ⟨fun _ => x, by
    intro i j hij
    exact False.elim (hij.ne (Subsingleton.elim i j))⟩

def oneEquiv (L : Lattice) : Site L ≃ Chamber L 1 where
  toFun := oneChamber
  invFun x := x.val 0
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    exact congrArg x.val (Subsingleton.elim 0 i)

theorem kmDet_one (R : Rates) (dual : Bool) (t : ℝ)
    (x y : Chamber R.lattice 1) :
    kmDet R dual t x y = transition R dual t (x.val 0) (y.val 0) := by
  simp [kmDet]

theorem ofReal_kmDet_one (R : Rates) (hf : TransitionFinite R) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice 1) :
    ENNReal.ofReal (kmDet R dual t x y) =
      transitionMass R dual t (x.val 0) (y.val 0) := by
  rw [kmDet_one, transition, ENNReal.ofReal_toReal (hf dual t ht _ _)]

theorem linkSame_one (R : Rates) (x y : Chamber R.lattice 1) :
    ENNReal.ofReal (linkSame R x y) = weightedOrder R (x.val 0) (y.val 0) := by
  have hi : InterlacesSame y x ↔ y.val 0 ≤ x.val 0 := by
    simp [InterlacesSame, Fin.forall_fin_one]
  by_cases h : y.val 0 ≤ x.val 0
  · simp [linkSame, hi.mpr h, weightedOrder, h]
  · simp [linkSame, mt hi.mp h, weightedOrder, h]

/-- The source same-size intertwining at level n=1. The finiteness premise
is supplied by the actual bounded path/minimal-kernel comparison below. -/
theorem intertwiningSame_one (R : Rates) (hR : PositiveRates R)
    (hS : SiegmundDuality R) (hf : TransitionFinite R)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber R.lattice 1) :
    compose (fun a b => ENNReal.ofReal (kmDet R true t a b))
      (fun a b => ENNReal.ofReal (linkSame R a b)) x y =
    compose (fun a b => ENNReal.ofReal (linkSame R a b))
      (fun a b => ENNReal.ofReal (kmDet R false t a b)) x y := by
  unfold compose
  rw [← (oneEquiv R.lattice).tsum_eq, ← (oneEquiv R.lattice).tsum_eq]
  simp_rw [ofReal_kmDet_one R hf _ t ht, linkSame_one]
  exact oneParticle_link R hR hS t ht (x.val 0) (y.val 0)

theorem bounded_intertwiningSame_one (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice 1) :
    compose (fun a b => ENNReal.ofReal (kmDet E.rates true t a b))
      (fun a b => ENNReal.ofReal (linkSame E.rates a b)) x y =
    compose (fun a b => ENNReal.ofReal (linkSame E.rates a b))
      (fun a b => ENNReal.ofReal (kmDet E.rates false t a b)) x y :=
  intertwiningSame_one E.rates E.positive (FiniteBoxComparison.siegmund_duality E)
    (FiniteBoxComparison.transition_finite E) t ht x y

/-- Cumulative step matrix before adjacent row differences. -/
def stepMatrix {n : ℕ} (x y : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if y j ≤ x i then 1 else 0

def GapCondition {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (z : ℤ) : Prop :=
  z ≤ x i ∧ ∀ k : Fin n, k < i → x k < z

def gapMatrix {n : ℕ} (x y : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if GapCondition x i (y j) then 1 else 0

theorem gapCondition_zero {n : ℕ} (x : Fin (n + 1) → ℤ) (z : ℤ) :
    GapCondition x 0 z ↔ z ≤ x 0 := by
  simp [GapCondition]

theorem gapCondition_succ {n : ℕ} (x : Fin (n + 1) → ℤ) (hx : StrictMono x)
    (i : Fin n) (z : ℤ) :
    GapCondition x i.succ z ↔ z ≤ x i.succ ∧ x i.castSucc < z := by
  constructor
  · rintro ⟨hz, hprev⟩
    exact ⟨hz, hprev i.castSucc i.castSucc_lt_succ⟩
  · rintro ⟨hz, hprev⟩
    refine ⟨hz, fun k hk => ?_⟩
    have hki : k ≤ i.castSucc := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hk ⊢
      omega
    exact (hx.monotone hki).trans_lt hprev

/-- Adjacent row differences turn cumulative steps into disjoint ordered gaps. -/
theorem stepMatrix_det_eq_gap {n : ℕ} (x y : Fin n → ℤ) (hx : StrictMono x) :
    (stepMatrix x y).det = (gapMatrix x y).det := by
  cases n with
  | zero => simp
  | succ n =>
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j
      simp [stepMatrix, gapMatrix, gapCondition_zero]
    · intro i j
      simp only [stepMatrix, gapMatrix, gapCondition_succ x hx, one_mul]
      by_cases hp : y j ≤ x i.castSucc
      · have hs : y j ≤ x i.succ := hp.trans (hx i.castSucc_lt_succ).le
        simp [hp, hs, not_lt_of_ge hp]
      · simp [hp, lt_of_not_ge hp]

/-- An ordered-gap determinant has only the identity permutation term. -/
theorem gapMatrix_det {n : ℕ} (x y : Fin n → ℤ) (hy : StrictMono y) :
    (gapMatrix x y).det = if ∀ i, GapCondition x i (y i) then 1 else 0 := by
  rw [Matrix.det_apply']
  have hzero (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
      (∏ i, gapMatrix x y (σ i) i) = 0 := by
    by_contra hprod
    have hgap (i : Fin n) : GapCondition x (σ i) (y i) := by
      by_contra hn
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gapMatrix, hn]))
    have hm : StrictMono σ := by
      intro i j hij
      by_contra hle
      have hne : σ j ≠ σ i := fun h => hij.ne (σ.injective h.symm)
      have hji : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hle) hne
      have hi := (hgap i).2 (σ j) hji
      have hj := (hgap j).1
      have hyy := hy hij
      omega
    exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
      Equiv.Perm.one_apply]
    by_cases h : ∀ i, GapCondition x i (y i)
    · simp [gapMatrix, h]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gapMatrix, hi])
  · intro σ _ hσ
    rw [hzero σ hσ, mul_zero]
  · simp

theorem gaps_iff_interlacesSame {L : Lattice} {n : ℕ} (x y : Chamber L n) :
    (∀ i, GapCondition (fun k => (x.val k).val) i (y.val i).val) ↔ InterlacesSame y x := by
  constructor
  · intro h
    refine ⟨fun i => (h i).1, fun i j hij => ?_⟩
    exact (h j).2 i (by show i.val < j.val; omega)
  · rintro ⟨hdiag, hadj⟩ i
    refine ⟨hdiag i, fun k hki => ?_⟩
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    have hkj : k ≤ j := by show k.val ≤ j.val; dsimp [j]; omega
    exact (x.property.monotone hkj).trans_lt (hadj j i hj)

theorem stepMatrix_det_interlacesSame {L : Lattice} {n : ℕ}
    (x y : Chamber L n) :
    (stepMatrix (fun k => (x.val k).val) (fun k => (y.val k).val)).det =
      if InterlacesSame y x then 1 else 0 := by
  have hx : StrictMono (fun k => (x.val k).val) := x.property
  have hy : StrictMono (fun k => (y.val k).val) := y.property
  rw [stepMatrix_det_eq_gap _ _ hx, gapMatrix_det _ _ hy]
  simp only [gaps_iff_interlacesSame]

                                                                           
                                                                    
theorem linkSame_eq_det (R : Rates) {n : ℕ} (x y : Chamber R.lattice n) :
    linkSame R x y = Matrix.det (fun i j =>
      weight R (y.val j).val * if y.val j ≤ x.val i then 1 else 0) := by
  have he : (fun i j : Fin n => weight R (y.val j).val *
      if y.val j ≤ x.val i then (1 : ℝ) else 0) =
      Matrix.of (fun i j => weight R (y.val j).val *
        stepMatrix (fun k => (x.val k).val) (fun k => (y.val k).val) i j) := rfl
  rw [he, Matrix.det_mul_row, stepMatrix_det_interlacesSame]
  by_cases h : InterlacesSame y x <;> simp [linkSame, h]

def orderLink (R : Rates) (x y : Site R.lattice) : ℝ :=
  weight R y.val * if y ≤ x then 1 else 0

theorem orderLink_nonneg (R : Rates) (hR : PositiveRates R) (x y : Site R.lattice) :
    0 ≤ orderLink R x y := by
  by_cases h : y ≤ x <;> simp [orderLink, h, (hR.weight_pos y.property).le]

theorem ofReal_orderLink (R : Rates) (x y : Site R.lattice) :
    ENNReal.ofReal (orderLink R x y) = weightedOrder R x y := by
  by_cases h : y ≤ x <;> simp [orderLink, weightedOrder, h]

theorem bounded_transition_nonneg (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site E.rates.lattice) :
    0 ≤ transition E.rates dual t x y := by
  obtain ⟨n, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 x
  obtain ⟨m, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 y
  rw [FiniteBoxComparison.transition_eq_kernel E dual t ht]
  exact (BoundedDuality.kernel_countingProbability E dual t ht _).1 _

theorem bounded_transition_summable (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : Site E.rates.lattice) :
    Summable (fun k : ℕ => transition E.rates dual t x (BoundedPaths.liveSite E k)) := by
  obtain ⟨n, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 x
  simp_rw [FiniteBoxComparison.transition_eq_kernel E dual t ht]
  exact (BoundedDuality.kernel_countingProbability E dual t ht (some n)).2.1.comp_injective
    (Option.some_injective ℕ)

theorem bounded_left_entry_summable (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site E.rates.lattice) :
    Summable (fun k : ℕ => transition E.rates true t x (BoundedPaths.liveSite E k) *
      orderLink E.rates (BoundedPaths.liveSite E k) y) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (bounded_transition_nonneg E true t ht _ _)
      (orderLink_nonneg E.rates E.positive _ _))
    (fun k => ?_)
    ((bounded_transition_summable E true t ht x).mul_right (weight E.rates y.val))
  by_cases h : y ≤ BoundedPaths.liveSite E k
  · simp [orderLink, h]
  · simp only [orderLink, ite_eq_right h, mul_zero]
    exact mul_nonneg (bounded_transition_nonneg E true t ht _ _)
      (E.positive.weight_pos y.property).le

theorem bounded_right_entry_summable (E : BoundedPaths.Environment)
    (t : ℝ) (x y : Site E.rates.lattice) :
    Summable (fun k : ℕ => orderLink E.rates x (BoundedPaths.liveSite E k) *
      transition E.rates false t (BoundedPaths.liveSite E k) y) := by
  obtain ⟨n, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 x
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro k hk
  have hkn : ¬ BoundedPaths.liveSite E k ≤ BoundedPaths.liveSite E n := by
    change ¬ (k : ℤ) ≤ (n : ℤ)
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [orderLink, hkn]

/-- The common one-particle convolution entry, with explicit convergence on
both sides rather than equality of divergent totalized real sums. -/
theorem bounded_oneParticle_hasSum (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : Site E.rates.lattice) :
    HasSum (fun k : ℕ => orderLink E.rates x (BoundedPaths.liveSite E k) *
      transition E.rates false t (BoundedPaths.liveSite E k) y)
      (∑' k : ℕ, transition E.rates true t x (BoundedPaths.liveSite E k) *
        orderLink E.rates (BoundedPaths.liveSite E k) y) := by
  have hL := bounded_left_entry_summable E t ht x y
  have hR := bounded_right_entry_summable E t x y
  have hnL (k : ℕ) : 0 ≤ transition E.rates true t x (BoundedPaths.liveSite E k) *
      orderLink E.rates (BoundedPaths.liveSite E k) y :=
    mul_nonneg (bounded_transition_nonneg E true t ht _ _)
      (orderLink_nonneg E.rates E.positive _ _)
  have hnR (k : ℕ) : 0 ≤ orderLink E.rates x (BoundedPaths.liveSite E k) *
      transition E.rates false t (BoundedPaths.liveSite E k) y :=
    mul_nonneg (orderLink_nonneg E.rates E.positive _ _)
      (bounded_transition_nonneg E false t ht _ _)
  apply hR.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnR) (tsum_nonneg hnL)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hnR hR, ENNReal.ofReal_tsum_of_nonneg hnL hL]
  simp_rw [ENNReal.ofReal_mul (orderLink_nonneg E.rates E.positive _ _),
    ENNReal.ofReal_mul (bounded_transition_nonneg E true t ht _ _), ofReal_orderLink]
  have hfinite := FiniteBoxComparison.transition_finite E
  simp_rw [transition, ENNReal.ofReal_toReal (hfinite false t ht _ _),
    ENNReal.ofReal_toReal (hfinite true t ht _ _)]
  have h := bounded_oneParticle_link E t ht x y
  rw [← (FiniteBoxComparison.liveEquiv E).tsum_eq,
    ← (FiniteBoxComparison.liveEquiv E).tsum_eq] at h
  exact h.symm

abbrev NatOrdered (n : ℕ) := DetStructures.KM.CountableCauchyBinet.Ordered n

def sourceOrdered (E : BoundedPaths.Environment) {n : ℕ} (z : NatOrdered n) :
    Chamber E.rates.lattice n :=
  ⟨fun i => BoundedPaths.liveSite E (z.val i), by
    intro i j hij
    change (z.val i : ℤ) < (z.val j : ℤ)
    exact_mod_cast z.property hij⟩

theorem sourceOrdered_bijective (E : BoundedPaths.Environment) (n : ℕ) :
    Function.Bijective (@sourceOrdered E n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun z : Chamber E.rates.lattice n => (z.val i).val) h
    change (x.val i : ℤ) = (y.val i : ℤ) at hi
    exact_mod_cast hi
  · intro x
    have hnon (i : Fin n) : 0 ≤ (x.val i).val := by
      simpa [InLattice, E.halfLine] using (x.val i).property
    let z : NatOrdered n := ⟨fun i => (x.val i).val.toNat, by
      intro i j hij
      have hx : (x.val i).val < (x.val j).val := x.property hij
      have hi := hnon i
      have hj := hnon j
      dsimp
      omega⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact Int.toNat_of_nonneg (hnon i)

def sourceOrderedEquiv (E : BoundedPaths.Environment) (n : ℕ) :
    NatOrdered n ≃ Chamber E.rates.lattice n :=
  Equiv.ofBijective (sourceOrdered E) (sourceOrdered_bijective E n)

theorem det_orderLink (R : Rates) {n : ℕ} (x y : Chamber R.lattice n) :
    (Matrix.of (fun i j => orderLink R (x.val i) (y.val j))).det = linkSame R x y :=
  (linkSame_eq_det R x y).symm

theorem linkSame_nonneg (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (x y : Chamber R.lattice n) : 0 ≤ linkSame R x y := by
  unfold linkSame
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => (hR.weight_pos (y.val i).property).le)
  · exact le_rfl

theorem bounded_kmDet_nonneg (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice n) :
    0 ≤ kmDet E.rates dual t x y :=
  (BoundedKarlinMcGregor.killedKMIdentity E dual n t ht x y).1

/-- Both same-size chamber convolutions converge to the same finite
one-particle convolution determinant. Nonnegative countable Cauchy--Binet
supplies all chamber summability; no limit or determinant adapter is assumed. -/
theorem bounded_same_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x y : Chamber E.rates.lattice n) :
    ∃ c : ℝ,
      HasSum (fun z : NatOrdered n => kmDet E.rates true t x (sourceOrdered E z) *
        linkSame E.rates (sourceOrdered E z) y) c ∧
      HasSum (fun z : NatOrdered n => linkSame E.rates x (sourceOrdered E z) *
        kmDet E.rates false t (sourceOrdered E z) y) c := by
  let A : Matrix (Fin n) ℕ ℝ :=
    fun i k => transition E.rates true t (x.val i) (BoundedPaths.liveSite E k)
  let B : Matrix ℕ (Fin n) ℝ :=
    fun k j => orderLink E.rates (BoundedPaths.liveSite E k) (y.val j)
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑' k, A i k * B k j
  let D : Matrix (Fin n) ℕ ℝ :=
    fun i k => orderLink E.rates (x.val i) (BoundedPaths.liveSite E k)
  let F : Matrix ℕ (Fin n) ℝ :=
    fun k j => transition E.rates false t (BoundedPaths.liveSite E k) (y.val j)
  have hentryL (i j : Fin n) : HasSum (fun k => A i k * B k j) (C i j) :=
    (bounded_left_entry_summable E t ht (x.val i) (y.val j)).hasSum
  have hentryR (i j : Fin n) : HasSum (fun k => D i k * F k j) (C i j) :=
    bounded_oneParticle_hasSum E t ht (x.val i) (y.val j)
  have hnL (z : NatOrdered n) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det := by
    change 0 ≤ kmDet E.rates true t x (sourceOrdered E z) *
      (Matrix.of fun i j => orderLink E.rates ((sourceOrdered E z).val i) (y.val j)).det
    rw [det_orderLink]
    exact mul_nonneg (bounded_kmDet_nonneg E true n t ht _ _) (linkSame_nonneg E.rates E.positive _ _)
  have hnR (z : NatOrdered n) :
      0 ≤ (Matrix.of fun i j => D i (z.val j)).det *
        (Matrix.of fun i j => F (z.val i) j).det := by
    change 0 ≤ (Matrix.of fun i j => orderLink E.rates (x.val i)
      ((sourceOrdered E z).val j)).det * kmDet E.rates false t (sourceOrdered E z) y
    rw [det_orderLink]
    exact mul_nonneg (linkSame_nonneg E.rates E.positive _ _)
      (bounded_kmDet_nonneg E false n t ht _ _)
  have hL := DetStructures.KM.CountableCauchyBinet.determinant_comp A B C hentryL hnL
  have hR := DetStructures.KM.CountableCauchyBinet.determinant_comp D F C hentryR hnR
  refine ⟨C.det, ?_, ?_⟩
  · convert hL using 1
    funext z
    change _ = kmDet E.rates true t x (sourceOrdered E z) *
      (Matrix.of fun i j => orderLink E.rates ((sourceOrdered E z).val i) (y.val j)).det
    rw [det_orderLink]
  · convert hR using 1
    funext z
    change _ = (Matrix.of fun i j => orderLink E.rates (x.val i)
      ((sourceOrdered E z).val j)).det * kmDet E.rates false t (sourceOrdered E z) y
    rw [det_orderLink]

/-- The full same-size half of source Theorem 1.1 for the explicitly named
bounded half-line special case. The full natural-boundary target is unchanged. -/
theorem bounded_intertwiningSame (E : BoundedPaths.Environment) : IntertwiningSame E.rates := by
  intro n t ht x y
  obtain ⟨c, hL, hR⟩ := bounded_same_hasSum E n t ht x y
  unfold compose
  rw [← (sourceOrderedEquiv E n).tsum_eq, ← (sourceOrderedEquiv E n).tsum_eq]
  have hnL (z : NatOrdered n) :
      0 ≤ kmDet E.rates true t x (sourceOrdered E z) * linkSame E.rates (sourceOrdered E z) y :=
    mul_nonneg (bounded_kmDet_nonneg E true n t ht _ _) (linkSame_nonneg E.rates E.positive _ _)
  have hnR (z : NatOrdered n) :
      0 ≤ linkSame E.rates x (sourceOrdered E z) * kmDet E.rates false t (sourceOrdered E z) y :=
    mul_nonneg (linkSame_nonneg E.rates E.positive _ _) (bounded_kmDet_nonneg E false n t ht _ _)
  have heL := ENNReal.ofReal_tsum_of_nonneg hnL hL.summable
  have heR := ENNReal.ofReal_tsum_of_nonneg hnR hR.summable
  rw [hL.tsum_eq] at heL
  rw [hR.tsum_eq] at heR
  simp_rw [ENNReal.ofReal_mul (bounded_kmDet_nonneg E true n t ht _ _)] at heL
  simp_rw [ENNReal.ofReal_mul (linkSame_nonneg E.rates E.positive _ _)] at heR
  exact heL.symm.trans heR

/-- Conservation of the source original one-particle minimal kernel in the
bounded half-line case, supplied by the actual nonabsorbing path law. -/
theorem bounded_original_mass_sum (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (x : Site E.rates.lattice) :
    (∑' z : Site E.rates.lattice, transitionMass E.rates false t x z) = 1 := by
  obtain ⟨n, rfl⟩ := (FiniteBoxComparison.liveSite_bijective E).2 x
  rw [← (FiniteBoxComparison.liveEquiv E).tsum_eq]
  change (∑' k : ℕ, transitionMass E.rates false t
    (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E k)) = 1
  simp_rw [← FiniteBoxComparison.kernel_matches_minimal E false t ht n]
  have h := FiniteBoxComparison.pathLaw_live_event E false t ht (some n) (fun _ => True)
  simp only [ite_eq_left True.intro] at h
  rw [← h]
  have he : {ω : BoundedPaths.Sample | ∃ k : ℕ,
      BoundedPaths.process t ω = some k ∧ True} =ᵐ[BoundedPaths.pathLaw E false (some n)]
        Set.univ := by
    filter_upwards [BoundedPaths.pathLaw_original_ae_live E n] with ω hω
    cases hz : BoundedPaths.process t ω with
    | none => exact False.elim (hω t hz)
    | some k => simp
  rw [MeasureTheory.measure_congr he, MeasureTheory.measure_univ]

theorem linkUp_zero (R : Rates) (x : Chamber R.lattice 1) (y : Chamber R.lattice 0) :
    linkUp R x y = 1 := by
  have h : InterlacesUp y x := by intro i; exact Fin.elim0 i
  simp [linkUp, h]

theorem kmDet_zero (R : Rates) (dual : Bool) (t : ℝ)
    (x y : Chamber R.lattice 0) : kmDet R dual t x y = 1 := by simp [kmDet]

/-- The n=0 source Up intertwining is the original process's conservation
edge, with the empty determinant/link conventions proved explicitly. -/
theorem bounded_intertwiningUp_zero (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (x : Chamber E.rates.lattice 1) (y : Chamber E.rates.lattice 0) :
    compose (fun a b => ENNReal.ofReal (kmDet E.rates false t a b))
      (fun a b => ENNReal.ofReal (linkUp E.rates a b)) x y =
    compose (fun a b => ENNReal.ofReal (linkUp E.rates a b))
      (fun a b => ENNReal.ofReal (kmDet E.rates true t a b)) x y := by
  unfold compose
  simp only [linkUp_zero, kmDet_zero, ENNReal.ofReal_one, mul_one]
  rw [← (oneEquiv E.rates.lattice).tsum_eq]
  simp_rw [ofReal_kmDet_one E.rates (FiniteBoxComparison.transition_finite E) false t ht]
  change (∑' z : Site E.rates.lattice, transitionMass E.rates false t (x.val 0) z) =
    ∑' z : Chamber E.rates.lattice 0, (1 : ℝ≥0∞)
  rw [bounded_original_mass_sum E t ht (x.val 0)]
  symm
  rw [tsum_eq_single y]
  intro z hzy
  exact False.elim (hzy (Subsingleton.elim z y))

#print axioms oneParticle_link
#print axioms bounded_oneParticle_link
#print axioms bounded_intertwiningSame_one
#print axioms linkSame_eq_det
#print axioms bounded_same_hasSum
#print axioms bounded_intertwiningSame
#print axioms bounded_intertwiningUp_zero
end KM.LinkIntertwining
