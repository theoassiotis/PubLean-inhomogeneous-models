module

public import InhomogeneousModels.LevelTiltScalarBirth
public import InhomogeneousModels.LevelBirthReference
public import DetStructures.Path.Survival
public import DetStructures.KarlinMcGregor.Truncation

/-! arXiv:2310.18055v2, §8, the independently specified continuous
particle-specific birth process and its actual chamber-exit killing.
The jump clock is independent of any determinant or survival formula. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels.ConditionedBirth

/-- One shared uniformization bound for the independent particle clocks. -/
def bound {n : ℕ} (b : Fin n → Rates) : ℝ := 1+∑ i, (b i).upper

theorem bound_pos {n : ℕ} (b : Fin n → Rates) : 0 < bound b := by
  have h : 0 ≤ ∑ i, (b i).upper := Finset.sum_nonneg (fun i _ => (b i).upper_pos.le)
  unfold bound
  linarith

theorem rate_le_bound {n : ℕ} (b : Fin n → Rates) (i : Fin n) (x : ℕ) :
    (b i).atSite x ≤ bound b := by
  have h := Finset.single_le_sum (fun j _ => (b j).upper_pos.le) (Finset.mem_univ i)
  exact ((b i).atSite_le_upper x).trans (by dsimp [bound]; linarith)

/-- A scan chooses the idle channel or a single particle. Its clock has
rate `(n+1)*bound`, so physical particle `i` jumps at exactly `b_i(x_i)`. -/
def scanStep {n : ℕ} (b : Fin n → Rates) (x y : Fin n → ℕ) : ℝ :=
  (delta x y + ∑ i, ((1-(b i).atSite (x i)*(bound b)⁻¹)*delta x y +
    ((b i).atSite (x i)*(bound b)⁻¹)*delta (DetStructures.KM.rowJump x i) y)) / (n+1:ℕ)

def clock {n : ℕ} (b : Fin n → Rates) : ℝ := (n+1:ℕ)*bound b

theorem clock_pos {n : ℕ} (b : Fin n → Rates) : 0 < clock b :=
  mul_pos (by positivity) (bound_pos b)

theorem scanStep_nonneg {n : ℕ} (b : Fin n → Rates) (x y : Fin n → ℕ) :
    0 ≤ scanStep b x y := by
  have hd (x y : Fin n → ℕ) : 0 ≤ (delta x y : ℝ) := by unfold delta; split_ifs <;> norm_num
  unfold scanStep
  apply div_nonneg
  · apply add_nonneg (hd x y)
    apply Finset.sum_nonneg
    intro i _
    have hp : (b i).atSite (x i)*(bound b)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (bound_pos b)).mpr (by simpa only [one_mul] using rate_le_bound b i (x i))
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (hd x y))
      (mul_nonneg (mul_nonneg ((b i).atSite_pos _).le (inv_nonneg.mpr (bound_pos b).le))
        (hd (DetStructures.KM.rowJump x i) y))
  · positivity

theorem scanStep_hasSum {n : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ) :
    HasSum (scanStep b x) 1 := by
  have hd (x : Fin n → ℕ) : HasSum (fun y => (delta x y : ℝ)) 1 := by
    simpa only [delta,eq_comm] using (hasSum_ite_eq x (1:ℝ))
  have hi (i : Fin n) := ((hd x).mul_left (1-(b i).atSite (x i)*(bound b)⁻¹)).add
    ((hd (DetStructures.KM.rowJump x i)).mul_left ((b i).atSite (x i)*(bound b)⁻¹))
  have h := ((hd x).add (hasSum_sum (s:=Finset.univ) (fun i _ => hi i))).div_const (n+1:ℕ)
  convert h using 1
  · rfl
  · have hn : (n:ℝ)+1 ≠ 0 := by positivity
    simp [add_comm,hn]

theorem scanStep_countingProbability {n : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ) :
    DetStructures.CountingProbability (scanStep b x) :=
  ⟨scanStep_nonneg b x,(scanStep_hasSum b x).summable,(scanStep_hasSum b x).tsum_eq⟩

/-- Generator of the actual independent clock process, on unrestricted rows. -/
def rawGenerator {n : ℕ} (b : Fin n → Rates) (x y : Fin n → ℕ) : ℝ :=
  ∑ i, (b i).atSite (x i)*
    (delta (DetStructures.KM.rowJump x i) y-delta x y)

theorem scan_generator {n : ℕ} (b : Fin n → Rates) (x y : Fin n → ℕ) :
    clock b * (scanStep b x y-delta x y) = rawGenerator b x y := by
  have hc := (bound_pos b).ne'
  have hN : (n:ℝ)+1 ≠ 0 := by positivity
  have hi (i : Fin n) :
      (1-(b i).atSite (x i)*(bound b)⁻¹)*delta x y +
        (b i).atSite (x i)*(bound b)⁻¹*delta (DetStructures.KM.rowJump x i) y =
      delta x y + (b i).atSite (x i)*
        (delta (DetStructures.KM.rowJump x i) y-delta x y)/bound b := by ring
  simp only [scanStep,hi,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
  unfold clock rawGenerator
  push_cast
  field_simp
  ring

/-- Restriction kills a trajectory immediately on leaving the strict chamber. -/
def killedStep {n : ℕ} (b : Fin n → Rates) (x y : W n) : ℝ := scanStep b x.val y.val

def killedMass {n : ℕ} (b : Fin n → Rates) (t : ℝ) (x y : W n) : ℝ :=
  DetStructures.poissonEvolution (clock b) (killedStep b) t x y

                                                                         
                                                                         
theorem killedMass_eq_path_probability {n : ℕ} (b : Fin n → Rates)
    (t : ℝ) (ht : 0≤t) (x y : W n) :
    (DetStructures.Path.pathMeasure (clock b) (scanStep b)
      (scanStep_countingProbability b) x.val).real
        (DetStructures.Path.JointEvent StrictMono t y.val) = killedMass b t x y :=
  DetStructures.Path.jointEvent_real_eq_poisson (clock_pos b)
    (scanStep b) (scanStep_countingProbability b) StrictMono t ht x y

/-- Pure births never decrease a coordinate. -/
theorem scanStep_mono {n : ℕ} (b : Fin n → Rates) (x y : Fin n → ℕ)
    (h : scanStep b x y ≠ 0) : x ≤ y := by
  by_cases he : x=y
  · exact he.le
  by_cases hj : ∃ i, DetStructures.KM.rowJump x i=y
  · obtain ⟨i,rfl⟩ := hj
    intro j
    by_cases hji : j=i <;> simp [DetStructures.KM.rowJump,hji]
  · push Not at hj
    exact (h (by simp [scanStep,delta,he,hj])).elim

def chamberStep {n : ℕ} (b : Fin n → Rates) (B : ℕ) :
    Matrix (DetStructures.KM.Chamber n B) (DetStructures.KM.Chamber n B) ℝ :=
  fun x y => scanStep b (DetStructures.KM.natConfig x) (DetStructures.KM.natConfig y)

/-- Exact finite truncation of the killed actual chain. -/
theorem killed_power_eq_finite {n : ℕ} (b : Fin n → Rates) (B m : ℕ)
    (x y : DetStructures.KM.Chamber n B) :
    DetStructures.matrixPower (killedStep b) m (DetStructures.KM.chamberEmbed x) (DetStructures.KM.chamberEmbed y) =
      (chamberStep b B^m) x y := by
  induction m generalizing x with
  | zero =>
    by_cases hxy : x=y <;> simp [DetStructures.matrixPower,DetStructures.delta,Matrix.one_apply,
      (DetStructures.KM.chamberEmbed_injective n B).eq_iff,hxy]
  | succ m ih =>
    rw [DetStructures.matrixPower,pow_succ',Matrix.mul_apply]
    have hz (z : W n) (hn : z ∉ Set.range (@DetStructures.KM.chamberEmbed n B)) :
        killedStep b (DetStructures.KM.chamberEmbed x) z *
          DetStructures.matrixPower (killedStep b) m z (DetStructures.KM.chamberEmbed y) = 0 := by
      have hzy : ¬z.val≤(DetStructures.KM.chamberEmbed y).val := by
        intro hzy
        apply hn
        let z' : DetStructures.KM.Chamber n B :=
          ⟨fun i => ⟨z.val i,(hzy i).trans_lt (y.val i).isLt⟩,fun _ _ hij => z.property hij⟩
        exact ⟨z',rfl⟩
      have hm := DetStructures.matrixPower_eq_zero_of_not_le
        (p:=killedStep b) (fun q r hqr => by
          by_contra h
          exact hqr (scanStep_mono b _ _ h)) m z (DetStructures.KM.chamberEmbed y) hzy
      rw [hm,mul_zero]
    have hs := ((DetStructures.KM.chamberEmbed_injective n B).hasSum_iff hz).mp
      (hasSum_fintype (fun z : DetStructures.KM.Chamber n B =>
        killedStep b (DetStructures.KM.chamberEmbed x) (DetStructures.KM.chamberEmbed z) *
        DetStructures.matrixPower (killedStep b) m (DetStructures.KM.chamberEmbed z) (DetStructures.KM.chamberEmbed y)))
    change (∑' z : W n, killedStep b (DetStructures.KM.chamberEmbed x) z *
      DetStructures.matrixPower (killedStep b) m z (DetStructures.KM.chamberEmbed y)) = _
    rw [hs.tsum_eq]
    exact Finset.sum_congr rfl (fun z _ => by rw [ih]; rfl)

end InhomogeneousModels.ConditionedBirth
