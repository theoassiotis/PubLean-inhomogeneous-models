module
public import DetStructures.TwoLevel.InitialDeterminant
public import DetStructures.TwoLevel.Backward
public import DetStructures.TwoLevel.FiniteODE
public import DetStructures.TwoLevel.FiniteTruncation
public import DetStructures.TwoLevel.Support

                                                                          
                                                                             
                                                                      
                                                          
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.TwoDynamics

def stateOfRaw {n : ℕ} (a : Raw n) (ha : Legal a) : TwoLevel n :=
  ⟨(⟨a.1, ha.1⟩, ⟨a.2, ha.2.1⟩), ha.2.2⟩

@[simp] theorem rawState_stateOfRaw {n : ℕ} (a : Raw n) (ha : Legal a) :
    rawState (stateOfRaw a ha) = a := rfl

def finiteDeterminant (E : Environment) (n B : ℕ) (t : ℝ) :
    Matrix (FiniteTwo n B) (FiniteTwo n B) ℝ :=
  fun q r => twoKernel E n t (lowerRow q.val) (lowerRow r.val) (upperRow q.val) (upperRow r.val)

theorem finite_rawState_injective (n B : ℕ) :
    Function.Injective (fun q : FiniteTwo n B => rawState q.val) :=
  (rawState_injective n).comp Subtype.val_injective

theorem sum_delta_finite (E : Environment) (n B : ℕ) (t : ℝ) (q r : FiniteTwo n B) :
    (∑ z : FiniteTwo n B, delta (rawState q.val) (rawState z.val) * finiteDeterminant E n B t z r) =
      finiteDeterminant E n B t q r := by
  rw [Finset.sum_eq_single q]
  · simp [delta]
  · intro z _ hne
    have hh : rawState q.val ≠ rawState z.val := fun h => hne ((finite_rawState_injective n B) h).symm
    simp [delta, hh]
  · intro h
    exact (h (Finset.mem_univ q)).elim

theorem sum_delta_move_finite (E : Environment) (n B : ℕ) (t : ℝ)
    (q r : FiniteTwo n B) (c : Clock n) :
    (∑ z : FiniteTwo n B, delta (move (rawState q.val) c) (rawState z.val) *
      finiteDeterminant E n B t z r) =
      twoKernel E n t (move (rawState q.val) c).1 (lowerRow r.val)
        (move (rawState q.val) c).2 (upperRow r.val) := by
  let a := move (rawState q.val) c
  change (∑ z : FiniteTwo n B, delta a (rawState z.val) * finiteDeterminant E n B t z r) =
    twoKernel E n t a.1 (lowerRow r.val) a.2 (upperRow r.val)
  by_cases ha : Legal a
  · let qa : TwoLevel n := stateOfRaw a ha
    by_cases hb : ∀ j, upperRow qa j < B
    · let z₀ : FiniteTwo n B := ⟨qa, hb⟩
      have haeq : a = rawState z₀.val := rfl
      rw [haeq]
      have hs := sum_delta_finite E n B t z₀ r
      exact hs
    · have hzero : twoKernel E n t a.1 (lowerRow r.val) a.2 (upperRow r.val) = 0 := by
        push Not at hb
        obtain ⟨j, hj⟩ := hb
        have hmax : B ≤ upperRow qa (Fin.last n) :=
          hj.trans (qa.val.2.property.monotone (Fin.le_last j))
        exact Continuation.twoKernel_eq_zero_of_upper_last_lt E n t qa r.val
          ((r.property (Fin.last n)).trans_le hmax)
      change (∑ z : FiniteTwo n B, delta a (rawState z.val) * finiteDeterminant E n B t z r) = _
      rw [hzero]
      apply Finset.sum_eq_zero
      intro z _
      have hne : a ≠ rawState z.val := by
        intro he
        apply hb
        intro j
        have hh := congrArg (fun p : Raw n => p.2 j) he
        change a.2 j < B
        rw [hh]
        exact z.property j
      simp [delta, hne]
  · have hzero := Backward.twoKernel_move_eq_zero_of_illegal E n t
      (rawState q.val) (rawState r.val) (rawState_legal q.val) c ha
    change (∑ z : FiniteTwo n B, delta a (rawState z.val) * finiteDeterminant E n B t z r) = _
    change twoKernel E n t a.1 (lowerRow r.val) a.2 (upperRow r.val) = 0 at hzero
    rw [hzero]
    apply Finset.sum_eq_zero
    intro z _
    have hne : a ≠ rawState z.val := fun he => ha (he.symm ▸ rawState_legal z.val)
    simp [delta, hne]

theorem finiteGenerator_entry (E : Environment) (n B : ℕ) (q z : FiniteTwo n B) :
    finiteGenerator E n B q z = ∑ c : Clock n, rate E (rawState q.val) c *
      (delta (move (rawState q.val) c) (rawState z.val) - delta (rawState q.val) (rawState z.val)) := by
  simp only [finiteGenerator, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, finiteStep]
  have hg := raw_generator E (rawState q.val) (rawState z.val)
  by_cases he : q = z
  · subst z
    simpa only [delta, ite_true, step] using hg
  · have hraw : rawState q.val ≠ rawState z.val := fun h => he ((finite_rawState_injective n B) h)
    simpa only [delta, he, hraw, ite_false, step] using hg

theorem finiteGenerator_action (E : Environment) (n B : ℕ) (t : ℝ) (q r : FiniteTwo n B) :
    (finiteGenerator E n B * finiteDeterminant E n B t) q r =
      ∑ c : Clock n, rate E (rawState q.val) c *
        (twoKernel E n t (move (rawState q.val) c).1 (lowerRow r.val)
          (move (rawState q.val) c).2 (upperRow r.val) - finiteDeterminant E n B t q r) := by
  rw [Matrix.mul_apply]
  simp_rw [finiteGenerator_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have he (z : FiniteTwo n B) :
      rate E (rawState q.val) c *
          (delta (move (rawState q.val) c) (rawState z.val) - delta (rawState q.val) (rawState z.val)) *
        finiteDeterminant E n B t z r =
      rate E (rawState q.val) c *
        (delta (move (rawState q.val) c) (rawState z.val) * finiteDeterminant E n B t z r -
          delta (rawState q.val) (rawState z.val) * finiteDeterminant E n B t z r) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_delta_move_finite, sum_delta_finite]

theorem finiteDeterminant_zero (E : Environment) (n B : ℕ) :
    finiteDeterminant E n B 0 = 1 := by
  ext q r
  change twoKernel E n 0 (lowerRow q.val) (lowerRow r.val) (upperRow q.val) (upperRow r.val) = _
  rw [twoKernel_zero]
  simp [delta, Matrix.one_apply, Subtype.val_injective.eq_iff]

theorem finiteDeterminant_hasDerivAt (E : Environment) (n B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (finiteDeterminant E n B)
      (finiteGenerator E n B * finiteDeterminant E n B t) t := by
  apply hasDerivAt_pi.mpr
  intro q
  apply hasDerivAt_pi.mpr
  intro r
  rw [finiteGenerator_action]
  exact Backward.twoKernel_hasDerivAt E n t ht (rawState q.val) (rawState r.val)

theorem finiteDeterminant_eq_exp (E : Environment) (n B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    finiteDeterminant E n B t = NormedSpace.exp (t • finiteGenerator E n B) :=
  eq_exp_of_backward_nonneg (finiteDeterminant E n B) (finiteGenerator E n B)
    (finiteDeterminant_zero E n B) (finiteDeterminant_hasDerivAt E n B) t ht

/-- The source block determinant is the independently constructed killed
push/block clock transition kernel, with no added mathematical hypotheses. -/
theorem twoKernel_eq_clockKernel (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (q r : TwoLevel n) :
    twoKernel E n t (lowerRow q) (lowerRow r) (upperRow q) (upperRow r) = kernel E n t q r := by
  let B := max (upperRow q (Fin.last n)) (upperRow r (Fin.last n)) + 1
  have hq (j : Fin (n + 1)) : upperRow q j < B :=
    lt_of_le_of_lt ((q.val.2.property.monotone (Fin.le_last j)).trans (Nat.le_max_left _ _))
      (Nat.lt_succ_self _)
  have hr (j : Fin (n + 1)) : upperRow r j < B :=
    lt_of_le_of_lt ((r.val.2.property.monotone (Fin.le_last j)).trans (Nat.le_max_right _ _))
      (Nat.lt_succ_self _)
  let q' : FiniteTwo n B := ⟨q, hq⟩
  let r' : FiniteTwo n B := ⟨r, hr⟩
  change finiteDeterminant E n B t q' r' = kernel E n t q'.val r'.val
  rw [finiteDeterminant_eq_exp E n B t ht, kernel_eq_finite_exp]

end DetStructures.TwoDynamics
