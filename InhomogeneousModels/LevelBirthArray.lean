module

public import InhomogeneousModels.LevelBirthArrayProjection

/-! The literal finite-depth level-inhomogeneous push-block birth law.
Definition2.23 uses the same legal update geometry as Definition2.4, with
the ringing rate on level n supplied by b n. No Gibbs identity is assumed. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels
namespace LevelBirthArray

/-- The source clock attempts on the legal triangular carrier. -/
def holding {N : ℕ} (b : ℕ → Rates) (x y : Array N) : ℝ :=
  (1-∑ q : Slot N, (b q.1.val).atSite (x.val q.1 q.2)/clock b N) * delta x y +
    ∑ q : Slot N, (b q.1.val).atSite (x.val q.1 q.2)/clock b N * delta (birthArray x q) y

/-- The actual continuous-time clock semigroup, specified by the normalized
one-attempt law and its finite-depth auxiliary clock. -/
def birth {N : ℕ} (b : ℕ → Rates) (t : ℝ) : Array N → Array N → ℝ :=
  uniformized (holding b) (clock b N) t

private def slotSquare {N : ℕ} (q : Slot N) : Fin N × Fin N := (q.1,detClockIndex q)

private theorem slotSquare_injective (N : ℕ) : Function.Injective (@slotSquare N) := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  have hnm : n=m := congrArg Prod.fst h
  subst m
  have hij : i=j := Fin.ext (congrArg (fun q : Fin N × Fin N => q.2.val) h)
  subst j
  rfl

private theorem slotSquare_range_iff {N : ℕ} (q : Fin N × Fin N) :
    q ∈ Set.range (@slotSquare N) ↔ q.2≤q.1 := by
  constructor
  · rintro ⟨r,rfl⟩
    exact Nat.le_of_lt_succ r.2.isLt
  · intro h
    exact ⟨⟨q.1,⟨q.2.val,Nat.lt_succ_of_le h⟩⟩,rfl⟩

private theorem sum_square_active {N : ℕ} (f : Fin N × Fin N → ℝ)
    (hf : ∀ q, ¬q.2≤q.1 → f q = 0) :
    (∑ q : Fin N × Fin N, f q) = ∑ q : Slot N, f (slotSquare q) := by
  symm
  exact Fintype.sum_of_injective slotSquare (slotSquare_injective N) _ _
    (fun q hq => hf q (by simpa only [slotSquare_range_iff] using hq)) (fun _ => rfl)

private theorem clockRate_slot {N : ℕ} (b : ℕ → Rates) (x : Array N) (q : Slot N) :
    clockRate b (toDetState x.val) (slotSquare q) = (b q.1.val).atSite (x.val q.1 q.2) := by
  have hq : detClockIndex q ≤ q.1 := Nat.le_of_lt_succ q.2.isLt
  simp only [slotSquare,clockRate,hq,ite_true]
  congr 1
  simp [toDetState,detClockIndex,q.2.isLt]

private theorem toDetArray_injective (N : ℕ) :
    Function.Injective (fun x : Array N => toDetState x.val) := by
  intro x y h
  exact Subtype.ext (toDetState_injective h)

/-- The square-clock realization has exactly the prescribed level-dependent
physical rates, including every blocked and propagated update. -/
theorem holding_eq_squareStep (b : ℕ → Rates) (N : ℕ) (x y : Array N) :
    holding b x y = squareStep b N (clock b N) (toDetState x.val) (toDetState y.val) := by
  have hsum : (∑ q : Fin N × Fin N, clockRate b (toDetState x.val) q) =
      ∑ q : Slot N, (b q.1.val).atSite (x.val q.1 q.2) := by
    rw [sum_square_active _ (fun q hq => by simp [clockRate,hq])]
    simp only [clockRate_slot]
  have hdelta : DetStructures.delta (toDetState x.val) (toDetState y.val) = (delta x y : ℝ) := by
    simp only [DetStructures.delta,delta,(toDetArray_injective N).eq_iff]
  have hjumps : (∑ q : Fin N × Fin N, clockRate b (toDetState x.val) q/clock b N *
      DetStructures.delta (DetStructures.jump (toDetState x.val) q.1 q.2) (toDetState y.val)) =
      ∑ q : Slot N, (b q.1.val).atSite (x.val q.1 q.2)/clock b N * delta (birthArray x q) y := by
    rw [sum_square_active _ (fun q hq => by simp [clockRate,hq])]
    apply Finset.sum_congr rfl
    intro q _
    rw [clockRate_slot]
    change _ * DetStructures.delta
      (DetStructures.jump (toDetState x.val) q.1 (detClockIndex q)) (toDetState y.val) = _
    rw [← toDetState_birthUpdate]
    simp only [DetStructures.delta,delta,birthArray,Subtype.ext_iff,toDetState_injective.eq_iff]
  unfold holding squareStep
  rw [hsum,hjumps,hdelta,Finset.sum_div]

theorem squareStep_admissible_support (b : ℕ → Rates) (N : ℕ) (c : ℝ)
    (x y : DetStructures.State N) (hx : DetStructures.Admissible x) (hy : ¬DetStructures.Admissible y) :
    squareStep b N c x y = 0 := by
  have hne : x≠y := by rintro rfl; exact hy hx
  have hj (q : Fin N × Fin N) : DetStructures.jump x q.1 q.2 ≠ y := by
    intro he
    exact hy (he ▸ DetStructures.jump_admissible x hx q.1 q.2)
  simp [squareStep,DetStructures.delta,hne,hj]

theorem squareBirth_admissible_support (b : ℕ → Rates) (N : ℕ) (t : ℝ)
    (x y : DetStructures.State N) (hx : DetStructures.Admissible x) (hy : ¬DetStructures.Admissible y) :
    squareBirth b N t x y = 0 :=
  DetStructures.poissonEvolution_invariant_support (fun x y => squareStep_admissible_support b N (clock b N) x y)
    (clock b N) t x y hx hy

private theorem not_admissible_of_not_range {N : ℕ} (z : DetStructures.State N)
    (hz : z ∉ Set.range (fun x : Array N => toDetState x.val)) : ¬DetStructures.Admissible z := by
  intro had
  exact hz ⟨⟨fromDetState z,fromDetState_legal had⟩,toDetState_fromDetState had⟩

/-- The literal level-dependent clock is a probability row on legal arrays. -/
theorem holding_countingProbability (b : ℕ → Rates) {N : ℕ} (x : Array N) :
    DetStructures.CountingProbability (holding b x) := by
  have hp := squareStep_countingProbability b N _ (clock_pos b N) (bound_le_clock b N) (toDetState x.val)
  have hs := ((toDetArray_injective N).hasSum_iff (fun z hz =>
    squareStep_admissible_support b N (clock b N) (toDetState x.val) z
      (toDetState_admissible x.property) (not_admissible_of_not_range z hz))).mpr
        (hp.2.1.hasSum_iff.mpr hp.2.2)
  have he : HasSum (holding b x) 1 := by
    convert hs using 1
    funext y
    exact holding_eq_squareStep b N x y
  exact ⟨fun y => by rw [holding_eq_squareStep]; exact hp.1 _,he.summable,he.tsum_eq⟩

private theorem holding_power_eq_square (b : ℕ → Rates) (N n : ℕ) (x y : Array N) :
    DetStructures.matrixPower (holding b) n x y =
      DetStructures.matrixPower (squareStep b N (clock b N)) n (toDetState x.val) (toDetState y.val) := by
  induction n generalizing x with
  | zero => simp [DetStructures.matrixPower,DetStructures.delta,(toDetArray_injective N).eq_iff]
  | succ n ih =>
    rw [DetStructures.matrixPower,DetStructures.matrixPower]
    calc
      _ = ∑' z : Array N, squareStep b N (clock b N) (toDetState x.val) (toDetState z.val) *
          DetStructures.matrixPower (squareStep b N (clock b N)) n (toDetState z.val) (toDetState y.val) := by
        apply tsum_congr
        intro z
        rw [holding_eq_squareStep,ih]
      _ = _ := (toDetArray_injective N).tsum_eq (f := fun z : DetStructures.State N =>
          squareStep b N (clock b N) (toDetState x.val) z *
            DetStructures.matrixPower (squareStep b N (clock b N)) n z (toDetState y.val)) (by
        intro z hz
        by_contra hn
        exact hz (by
          dsimp only
          rw [squareStep_admissible_support b N (clock b N) _ z
            (toDetState_admissible x.property) (not_admissible_of_not_range z hn),zero_mul]))

/-- The actual legal-array clock series equals its square realization. -/
theorem birth_eq_squareBirth (b : ℕ → Rates) (N : ℕ) (t : ℝ) (x y : Array N) :
    birth b t x y = squareBirth b N t (toDetState x.val) (toDetState y.val) := by
  unfold birth squareBirth
  rw [uniformized_eq_countingPoisson]
  simp_rw [DetStructures.poissonEvolution,holding_power_eq_square]

/-- Normalization is valid for every finite depth and arbitrary level family. -/
theorem birth_countingProbability (b : ℕ → Rates) {N : ℕ} (t : ℝ) (ht : 0≤t) (x : Array N) :
    DetStructures.CountingProbability (birth b t x) := by
  unfold birth
  rw [uniformized_eq_countingPoisson]
  exact DetStructures.poissonEvolution_countingProbability (holding_countingProbability b) _ _
    (mul_nonneg (clock_pos b N).le ht) x

theorem birth_zero (b : ℕ → Rates) {N : ℕ} (x y : Array N) : birth b 0 x y = (delta x y : ℝ) := by
  unfold birth
  rw [uniformized_eq_countingPoisson,DetStructures.poissonEvolution_zero]
  by_cases h : x=y <;> simp [delta,DetStructures.delta,h]

/-- The actual chronological semigroup law, with normalized convergent sums. -/
theorem birth_add (b : ℕ → Rates) {N : ℕ} (s t : ℝ) (hs : 0≤s) (ht : 0≤t) (x y : Array N) :
    birth b (s+t) x y = compose (birth b s) (birth b t) x y := by
  simp only [birth,uniformized_eq_countingPoisson,compose]
  exact DetStructures.poissonEvolution_add (holding_countingProbability b) (clock b N) s t
    (mul_nonneg (clock_pos b N).le hs) (mul_nonneg (clock_pos b N).le ht) x y

/-- Adjacent-prefix projectivity of the actual level-dependent birth law. -/
theorem birth_prefix_hasSum (b : ℕ → Rates) (t : ℝ) (ht : 0≤t) (N : ℕ)
    (x : Array (N+1)) (y : Array N) :
    HasSum (fun z : Array (N+1) => if arrayPrefix z=y then birth b t x z else 0)
      (birth b t (arrayPrefix x) y) := by
  let f : DetStructures.State (N+1) → ℝ := fun z =>
    if DetStructures.project N z=toDetState y.val then squareBirth b (N+1) t (toDetState x.val) z else 0
  have hp := squareBirth_countingProbability b (N+1) t ht (toDetState x.val)
  have hs : Summable f := Summable.of_nonneg_of_le
    (fun z => by dsimp [f]; split_ifs <;> first | exact hp.1 _ | exact le_rfl)
    (fun z => by dsimp [f]; split_ifs <;> first | exact le_rfl | exact hp.1 _) hp.2.1
  have hsum : HasSum f (squareBirth b N t (DetStructures.project N (toDetState x.val)) (toDetState y.val)) := by
    convert hs.hasSum using 1
    calc
      _ = DetStructures.countingPushforward (DetStructures.project N)
          (squareBirth b (N+1) t (toDetState x.val)) (toDetState y.val) :=
        (squareBirth_projection (show N≤N+1 by omega) b t ht (toDetState x.val) (toDetState y.val)).symm
      _ = ∑' z, f z := by
        unfold DetStructures.countingPushforward
        apply tsum_congr
        intro z
        by_cases hz : DetStructures.project N z=toDetState y.val <;> simp [f,hz]
  have hz (z : DetStructures.State (N+1))
      (hz : z ∉ Set.range (fun z : Array (N+1) => toDetState z.val)) : f z=0 := by
    have h := squareBirth_admissible_support b (N+1) t (toDetState x.val) z
      (toDetState_admissible x.property) (not_admissible_of_not_range z hz)
    simp [f,h]
  have hr := ((toDetArray_injective (N+1)).hasSum_iff hz).mpr hsum
  have hiff (z : Array (N+1)) : DetStructures.project N (toDetState z.val)=toDetState y.val ↔ arrayPrefix z=y := by
    rw [← MixedPackedLaw.toDetState_arrayPrefix]
    exact ⟨fun h => Subtype.ext (toDetState_injective h),fun h => congrArg (fun w : Array N => toDetState w.val) h⟩
  convert hr using 1
  · funext z
    by_cases hz : arrayPrefix z=y <;> simp [f,hiff,hz,birth_eq_squareBirth]
  · rw [← MixedPackedLaw.toDetState_arrayPrefix,← birth_eq_squareBirth]

theorem birth_prefix_tsum (b : ℕ → Rates) (t : ℝ) (ht : 0≤t) (N : ℕ)
    (x : Array (N+1)) (y : Array N) :
    DetStructures.countingPushforward arrayPrefix (birth b t x) y = birth b t (arrayPrefix x) y := by
  unfold DetStructures.countingPushforward
  convert (birth_prefix_hasSum b t ht N x y).tsum_eq using 1
  apply tsum_congr
  intro z
  by_cases hz : arrayPrefix z=y <;> simp [hz]


/-- The literal finite-depth generator: blocked clocks contribute zero. -/
def generator {N : ℕ} (b : ℕ → Rates) (x y : Array N) : ℝ :=
  ∑ q : Slot N, (b q.1.val).atSite (x.val q.1 q.2) *
    (delta (birthArray x q) y-delta x y)

theorem holding_generator (b : ℕ → Rates) {N : ℕ} (x y : Array N) :
    clock b N * (holding b x y-delta x y) = generator b x y := by
  have hc : clock b N ≠ 0 := (clock_pos b N).ne'
  unfold holding generator
  have hs : clock b N * (∑ q : Slot N,
      (b q.1.val).atSite (x.val q.1 q.2)/clock b N * delta (birthArray x q) y) =
      ∑ q : Slot N, (b q.1.val).atSite (x.val q.1 q.2) * delta (birthArray x q) y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by field_simp)
  rw [← Finset.sum_div]
  have hh : clock b N * ((1-(∑ q : Slot N,
      (b q.1.val).atSite (x.val q.1 q.2))/clock b N)*delta x y-delta x y) =
      -(∑ q : Slot N, (b q.1.val).atSite (x.val q.1 q.2))*delta x y := by
    field_simp
    ring
  rw [add_sub_right_comm,mul_add,hh,hs]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

                                                                         
                                                              
theorem birth_hasDerivAt_zero (b : ℕ → Rates) {N : ℕ} (x y : Array N) :
    HasDerivAt (fun t => birth b t x y) (generator b x y) 0 := by
  have h := DetStructures.poissonEvolution_hasDerivAt_zero (holding_countingProbability b) (clock b N) x y
  have hd : DetStructures.delta x y = (delta x y : ℝ) := by
    by_cases hxy : x=y <;> simp [DetStructures.delta,delta,hxy]
  rw [hd,holding_generator] at h
  simpa only [birth,uniformized_eq_countingPoisson] using h

                                                                            
                                                                                 
theorem birth_constant (a : Rates) {N : ℕ} (t : ℝ) (x y : Array N) :
    birth (fun _ => a) t x y = arrayBirth a t x y := by
  rw [birth_eq_squareBirth,arrayBirth_eq_pushBlock]
  unfold squareBirth
  have hs : squareStep (fun _ => a) N (clock (fun _ => a) N) =
      InhomogeneousModels.squareStep a N (clock (fun _ => a) N) := by
    funext u v
    simp only [squareStep,InhomogeneousModels.squareStep,clockRate,DetStructures.clockRate,
      Rates.toDetEnvironment]
  rw [hs]
  exact squareStep_poisson_eq_pushBlock a N _ (clock_pos (fun _ => a) N).ne' t _ _

end LevelBirthArray
end InhomogeneousModels
