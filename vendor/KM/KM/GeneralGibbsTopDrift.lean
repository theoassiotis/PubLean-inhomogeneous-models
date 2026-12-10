module

public import KM.GeneralGibbsTopGeometry
public import KM.GeneralGibbsOneSitePotentials

/-! A fixed lower box admits a uniform upper drift bound on the new top row.
The test is flat in the region affected by lower pushes. Outside the
region the two top-clock terms retain the one-site drift cancellation. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open scoped BigOperators
namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- Flatten the potential on the central band that may be pushed from below. -/
def flatValue (D : ℕ) (V : ℤ → ℝ) (x : ℤ) : ℝ :=
  if |x| ≤ (D : ℤ)+2 then 0 else V x

def topPotential (D : ℕ) (V : ℤ → ℝ) (a : LegalState L A (d+1)) : ℝ :=
  ∑ i : Fin (d+1), flatValue D V (a.val (Fin.last d) i)

theorem topPotential_nonneg (D : ℕ) (V : ℤ → ℝ) (hV : ∀ x, 0 ≤ V x)
    (a : LegalState L A (d+1)) : 0 ≤ topPotential D V a := by
  apply Finset.sum_nonneg
  intro i _
  unfold flatValue
  split_ifs <;> first | exact le_rfl | exact hV _

private theorem lowerClock_topPotential (D : ℕ) (V : ℤ → ℝ) (a : LegalState L A (d+1))
    (c : Clock (d+1)) (hc : c.1.val < d) (hP : prefixBox D a)
    (hP' : prefixBox D (legalMove a c)) :
    topPotential D V (legalMove a c) = topPotential D V a := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hfar : (D : ℤ)+1 < |a.val (Fin.last d) i|
  · rw [lowerClock_top_entry_far D a c hc hP hP' i hfar]
  · have h := abs_le.mp (le_of_not_gt hfar)
    have hm := clockMove_displacement a.prop c (Fin.last d) i
    change a.val (Fin.last d) i-1 ≤ (legalMove a c).val (Fin.last d) i ∧
      (legalMove a c).val (Fin.last d) i ≤ a.val (Fin.last d) i+1 at hm
    have h' : |(legalMove a c).val (Fin.last d) i| ≤ (D : ℤ)+2 := abs_le.mpr ⟨by omega,by omega⟩
    have h'' : |a.val (Fin.last d) i| ≤ (D : ℤ)+2 := (le_of_not_gt hfar).trans (by omega)
    simp only [flatValue, h', h'', ite_true]

private theorem topClock_keeps_prefix (D : ℕ) (a : LegalState L A (d+1))
    (i : Fin (d+1)) (δ : Direction) (ha : prefixBox D a) :
    prefixBox D (legalMove a (Fin.last d,i,δ)) := by
  have h : restrictLegal (Nat.le_succ d) (legalMove a (Fin.last d,i,δ)) =
      restrictLegal (Nat.le_succ d) a := by
    apply Subtype.ext
    exact restrictGrid_clockMove_of_above (Nat.le_succ d) a.prop (Fin.last d,i,δ) (by simp)
  unfold prefixBox at *
  rwa [h]

private theorem topClock_topPotential_diff (D : ℕ) (V : ℤ → ℝ)
    (a : LegalState L A (d+1)) (i : Fin (d+1)) (δ : Direction) :
    topPotential D V (legalMove a (Fin.last d,i,δ)) - topPotential D V a =
      if Enabled L A a.val (Fin.last d) i δ then
        flatValue D V (match δ with
          | .right => a.val (Fin.last d) i+1
          | .left => a.val (Fin.last d) i-1) - flatValue D V (a.val (Fin.last d) i)
      else 0 := by
  unfold topPotential
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [topClock_entry]
    by_cases h : Enabled L A a.val (Fin.last d) i δ <;> cases δ <;> simp [h]
  · intro j _ hj
    rw [topClock_entry]
    simp [hj]
  · simp

/-- Absolute drift bound for the finitely many sites where the one-site
potential was modified or a top clock can still be blocked by the prefix. -/
def centralDrift (D : ℕ) (Q : Rates) (V : ℤ → ℝ) : ℝ :=
  ∑ x ∈ Finset.Icc (-(D : ℤ)-3) ((D : ℤ)+3),
    (|Q.birth x| * |flatValue D V (x+1)-flatValue D V x| +
      |Q.death x| * |flatValue D V (x-1)-flatValue D V x|)

theorem centralDrift_nonneg (D : ℕ) (Q : Rates) (V : ℤ → ℝ) :
    0 ≤ centralDrift D Q V := by
  unfold centralDrift
  exact Finset.sum_nonneg fun x _ => by positivity

def topDriftBound {Q : Rates} (D d : ℕ) (P : SitePotential L Q) : ℝ :=
  (d+1 : ℝ) * (P.bound + centralDrift D Q P.value)

theorem topDriftBound_nonneg {Q : Rates} (D d : ℕ) (P : SitePotential L Q) :
    0 ≤ topDriftBound D d P := by
  apply mul_nonneg (by positivity)
  exact add_nonneg P.bound_nonneg (centralDrift_nonneg D Q P.value)

private theorem topClock_pair_drift (D : ℕ) (R : Fin (d+1) → Rates)
    (P : SitePotential L (R (Fin.last d))) (a : LegalState L A (d+1))
    (ha : prefixBox D a) (i : Fin (d+1)) :
    let V := topPotential (L := L) (A := A) (d := d) D P.value
    let f (δ : Direction) := clockRate A R a.val (Fin.last d,i,δ) *
      (V (legalMove a (Fin.last d,i,δ)) - V a)
    f .right + f .left ≤ P.bound + centralDrift D (R (Fin.last d)) P.value := by
  dsimp only
  have hz := centralDrift_nonneg D (R (Fin.last d)) P.value
  by_cases hi : i.val < A.size d
  · have hra : clockRate A R a.val (Fin.last d,i,.right) =
        (R (Fin.last d)).birth (a.val (Fin.last d) i) := by simp [clockRate, hi]
    have hla : clockRate A R a.val (Fin.last d,i,.left) =
        (R (Fin.last d)).death (a.val (Fin.last d) i) := by simp [clockRate, hi]
    rw [hra,hla,topClock_topPotential_diff,topClock_topPotential_diff]
    let x := a.val (Fin.last d) i
    let Q := R (Fin.last d)
    have hins : InLattice L x := by
      have h := a.prop.2.1 (Fin.last d) i.val hi
      rw [atCoord_fin] at h
      exact h
    by_cases hf : (D : ℤ)+3 < |x|
    · have hfr : (D : ℤ)+1 < |x| := by omega
      have h₀ : ¬ |x| ≤ (D : ℤ)+2 := by omega
      have hpflat : ¬ |x+1| ≤ (D : ℤ)+2 := by
        intro h
        have hb := abs_le.mp h
        exact hf.not_ge (abs_le.mpr ⟨by omega,by omega⟩)
      have hmflat : ¬ |x-1| ≤ (D : ℤ)+2 := by
        intro h
        have hb := abs_le.mp h
        exact hf.not_ge (abs_le.mpr ⟨by omega,by omega⟩)
      have hv : InLattice L (x+1) := hins.elim Or.inl (fun h => Or.inr (by omega))
      have hre := topClock_enabled_far D a ha i .right hi hfr hv
      have hde := P.drift_le x hins
      by_cases hl : InLattice L (x-1)
      · have hle := topClock_enabled_far D a ha i .left hi hfr hl
        simp only [hre, hle, hl, ite_true,
          flatValue, h₀, hpflat, hmflat, ite_false, x] at *
        exact le_trans hde (le_add_of_nonneg_right hz)
      · have hle : ¬ Enabled L A a.val (Fin.last d) i .left := by
          intro h
          apply hl
          have hh := h.2.1
          unfold attempted at hh
          rw [Function.update_self, atCoord_fin] at hh
          exact hh
        simp only [hre, hle, ite_true,
          flatValue, h₀, hpflat, ite_false, mul_zero, add_zero, x] at *
        rw [ite_eq_right hl, add_zero] at hde
        exact le_trans hde (le_add_of_nonneg_right hz)
    · have hm : x ∈ Finset.Icc (-(D : ℤ)-3) ((D : ℤ)+3) := by
        have hb := abs_le.mp (le_of_not_gt hf)
        exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
      have hsum : |Q.birth x| * |flatValue D P.value (x+1)-flatValue D P.value x| +
          |Q.death x| * |flatValue D P.value (x-1)-flatValue D P.value x| ≤
          centralDrift D Q P.value :=
        Finset.single_le_sum (f := fun x =>
          |Q.birth x| * |flatValue D P.value (x+1)-flatValue D P.value x| +
          |Q.death x| * |flatValue D P.value (x-1)-flatValue D P.value x|)
          (fun _ _ => by positivity) hm
      have hr : Q.birth x * (if Enabled L A a.val (Fin.last d) i .right then
            flatValue D P.value (x+1)-flatValue D P.value x else 0) ≤
            |Q.birth x| * |flatValue D P.value (x+1)-flatValue D P.value x| := by
        split_ifs
        · rw [← abs_mul]
          exact le_abs_self _
        · simp only [mul_zero]
          positivity
      have hl : Q.death x * (if Enabled L A a.val (Fin.last d) i .left then
            flatValue D P.value (x-1)-flatValue D P.value x else 0) ≤
            |Q.death x| * |flatValue D P.value (x-1)-flatValue D P.value x| := by
        split_ifs
        · rw [← abs_mul]
          exact le_abs_self _
        · simp only [mul_zero]
          positivity
      exact (add_le_add hr hl).trans (hsum.trans (le_add_of_nonneg_left P.bound_nonneg))
  · have hr : clockRate A R a.val (Fin.last d,i,.right) = 0 := by simp [clockRate,hi]
    have hl : clockRate A R a.val (Fin.last d,i,.left) = 0 := by simp [clockRate,hi]
    rw [hr,hl,zero_mul,zero_mul,zero_add]
    exact add_nonneg P.bound_nonneg hz

private theorem sum_direction (f : Direction → ℝ) : (∑ δ : Direction, f δ) =
    f .right + f .left := by
  change (∑ δ ∈ ({Direction.right, Direction.left} : Finset Direction), f δ) = _
  simp

/-- The generator inequality while the lower prefix is safe. Send the test
to zero at a prefix exit. This is the drift for the stopped escape estimate. -/
theorem box_topPotential_masked_drift (D B : ℕ) (R : Fin (d+1) → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) (P : SitePotential L (R (Fin.last d)))
    (a : LegalState L A (d+1)) (ha : prefixBox D a) (hB : boxSafe B a) :
    let E : BoundedArrayRates L A (d+1) := boxEnvironment R hR B
    let V := topPotential (L := L) (A := A) (d := d) D P.value
    (∑ c : Clock (d+1), clockRate A E.rates a.val c *
      ((if prefixBox D (legalMove a c) then V (legalMove a c) else 0) - V a)) ≤
      topDriftBound D d P := by
  let E : BoundedArrayRates L A (d+1) := boxEnvironment R hR B
  let V := topPotential (L := L) (A := A) (d := d) D P.value
  let F (c : Clock (d+1)) := clockRate A E.rates a.val c *
    ((if prefixBox D (legalMove a c) then V (legalMove a c) else 0) - V a)
  change (∑ c, F c) ≤ _
  have hclock (c : Clock (d+1)) : clockRate A E.rates a.val c = clockRate A R a.val c := by
    have h := hB c.1 c.2.1
    simp only [clockRate, E, boxEnvironment, BoundedArrayRates.ofSiteBound, truncateRates,
      ite_eq_left h]
  have hlow (j : Fin d) (i : Fin (d+1)) (δ : Direction) : F (j.castSucc,i,δ) ≤ 0 := by
    let c : Clock (d+1) := (j.castSucc,i,δ)
    change F c ≤ 0
    unfold F
    by_cases h : prefixBox D (legalMove a c)
    · have hc : c.1.val < d := j.isLt
      have hV : V (legalMove a c) = V a := lowerClock_topPotential D P.value a c hc ha h
      rw [ite_eq_left h, hV, sub_self, mul_zero]
    · rw [ite_eq_right h]
      exact mul_nonpos_of_nonneg_of_nonpos (E.nonnegative a c)
        (sub_nonpos.2 (topPotential_nonneg D P.value P.nonneg a))
  have htop (i : Fin (d+1)) : (∑ δ : Direction, F (Fin.last d,i,δ)) ≤
      P.bound + centralDrift D (R (Fin.last d)) P.value := by
    rw [sum_direction]
    unfold F
    rw [ite_eq_left (topClock_keeps_prefix D a i .right ha),
        ite_eq_left (topClock_keeps_prefix D a i .left ha), hclock, hclock]
    exact topClock_pair_drift D R P a ha i
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp_rw [Fintype.sum_prod_type]
  have hl : (∑ j : Fin d, ∑ i : Fin (d+1), ∑ δ : Direction, F (j.castSucc,i,δ)) ≤ 0 :=
    Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun δ _ => hlow j i δ
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (d+1)))) (fun i _ => htop i)
  calc
    _ ≤ ∑ i : Fin (d+1), ∑ δ : Direction, F (Fin.last d,i,δ) := add_le_of_nonpos_left hl
    _ ≤ _ := by simpa only [topDriftBound, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using ht

/-- With the prefix safe, exit from a sufficiently large full box forces
the top-row test above any prescribed threshold. -/
theorem topPotential_large_at_exit (D : ℕ) {Q : Rates} (P : SitePotential L Q) (M : ℝ) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ a : LegalState L A (d+1), prefixBox D a → ¬ boxSafe B a →
      M ≤ topPotential D P.value a := by
  obtain ⟨C,hC⟩ := P.proper M
  refine ⟨max (D+2) C, fun B hB a hp he => ?_⟩
  have hD : D+2 ≤ B := (le_max_left _ _).trans hB
  have hCB : C ≤ B := (le_max_right _ _).trans hB
  have hw : ∃ i : Fin (d+1), i.val < A.size d ∧ (B : ℤ) < |a.val (Fin.last d) i| := by
    by_contra h
    apply he
    apply boxSafe_of_prefixBox_top (by omega : D ≤ B) hp
    intro i hi
    exact le_of_not_gt fun hgt => h ⟨i,hi,hgt⟩
  obtain ⟨i,hi,hI⟩ := hw
  have hf : ¬ |a.val (Fin.last d) i| ≤ (D : ℤ)+2 := by omega
  have hins : InLattice L (a.val (Fin.last d) i) := by
    have h := a.prop.2.1 (Fin.last d) i.val hi
    rwa [atCoord_fin] at h
  have hv := hC _ hins (by omega)
  have hterm : M ≤ flatValue D P.value (a.val (Fin.last d) i) := by
    simpa only [flatValue, hf, ite_false] using hv
  exact hterm.trans (Finset.single_le_sum (f := fun j => flatValue D P.value (a.val (Fin.last d) j))
    (fun j _ => by
      unfold flatValue
      split_ifs <;> first | exact le_rfl | exact P.nonneg _) (Finset.mem_univ i))

end KM.GeneralGibbs
