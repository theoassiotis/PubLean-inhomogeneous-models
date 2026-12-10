module

public import InhomogeneousModels.ConditionedBirthSeparationEndpoints
public import DetStructures.Path.IndependentTransitions

                                                                   
                                                                            
                                                                                  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator Topology NNReal ENNReal
open Set Filter MeasureTheory
namespace InhomogeneousModels.ConditionedBirthSeparation

/-- A finite product of possibly different single-particle matrices. -/
def familyProduct {n B : ℕ} (A : Fin n → Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Fin n → Fin B) (Fin n → Fin B) ℝ := fun x y => ∏ i, A i (x i) (y i)

def familyGenerator {n B : ℕ} (Q : Fin n → Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Fin n → Fin B) (Fin n → Fin B) ℝ := fun x y =>
  ∑ i, (∏ j ∈ Finset.univ.erase i, (if x j = y j then (1:ℝ) else 0)) * Q i (x i) (y i)

theorem familyProduct_mul {n B : ℕ} (A D : Fin n → Matrix (Fin B) (Fin B) ℝ) :
    familyProduct (fun i => A i * D i) = familyProduct A * familyProduct D := by
  ext x y
  simp only [familyProduct, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

@[simp] theorem familyProduct_one (n B : ℕ) :
    familyProduct (fun _ : Fin n => (1 : Matrix (Fin B) (Fin B) ℝ)) = 1 := by
  exact DetStructures.Path.ProductSemigroup.product_one n B

theorem familyProduct_exp {n B : ℕ} (Q : Fin n → Matrix (Fin B) (Fin B) ℝ) (t : ℝ) :
    familyProduct (fun i => NormedSpace.exp (t • Q i)) = NormedSpace.exp (t • familyGenerator Q) := by
  let F : ℝ → Matrix (Fin n → Fin B) (Fin n → Fin B) ℝ :=
    fun s => familyProduct (fun i => NormedSpace.exp (s • Q i))
  apply DetStructures.KM.FiniteSemigroup.eq_exp F (familyGenerator Q) ?_ ?_ ?_ t
  · simp [F]
  · intro s u
    have hc (i : Fin n) := ((Commute.refl (Q i)).smul_left s).smul_right u
    simp only [F, add_smul, NormedSpace.exp_add_of_commute (hc _), familyProduct_mul]
  · apply hasDerivAt_pi.mpr
    intro x
    apply hasDerivAt_pi.mpr
    intro y
    have hQ (i : Fin n) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Q i)) (Q i) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const (Q i) (0:ℝ)
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hQ i) (x i)) (y i))
    convert! h using 1
    simp only [familyGenerator, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, smul_eq_mul]

def fullStep {n : ℕ} (b : Fin n → Rates) (B : ℕ) :
    Matrix (Fin n → Fin B) (Fin n → Fin B) ℝ :=
  fun x y => ConditionedBirth.scanStep b (DetStructures.Path.embedRow x) (DetStructures.Path.embedRow y)

theorem delta_eq_detDelta {S : Type*} [DecidableEq S] (x y : S) :
    (delta x y : ℝ) = DetStructures.delta x y := by
  by_cases he : x = y <;> simp [delta, DetStructures.delta, he]

/-- The independent-coordinate finite generator is exactly the frozen raw
scan generator, including losses at the finite spatial boundary. -/
theorem familyGenerator_eq_scan {n : ℕ} (b : Fin n → Rates) (B : ℕ) :
    familyGenerator (fun i => DetStructures.KM.generatorMatrix (b i).toDetEnvironment B) =
      ConditionedBirth.clock b • (fullStep b B - 1) := by
  ext x y
  let u : Fin n → ℕ := DetStructures.Path.embedRow x
  let v : Fin n → ℕ := DetStructures.Path.embedRow y
  have heq : u = v ↔ x = y :=
    ⟨fun h => DetStructures.Path.embedRow_injective n B h, fun h => congrArg DetStructures.Path.embedRow h⟩
  have hd : DetStructures.delta u v = if x = y then 1 else 0 := by simp only [DetStructures.delta, heq]
  have hp (i : Fin n) : (∏ k ∈ Finset.univ.erase i, if x k = y k then (1:ℝ) else 0) =
      ∏ k ∈ Finset.univ.erase i, DetStructures.delta (u k) (v k) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases h : x k = y k
    · simp [DetStructures.delta, u, v, DetStructures.Path.embedRow, h]
    · have hv : (x k).val ≠ (y k).val := fun he => h (Fin.ext he)
      simp [DetStructures.delta, u, v, DetStructures.Path.embedRow, h, hv]
  simp only [familyGenerator, DetStructures.KM.generatorMatrix_delta, hp]
  have hterm (i : Fin n) :
      (∏ k ∈ Finset.univ.erase i, DetStructures.delta (u k) (v k)) *
        ((b i).atSite (u i) * (DetStructures.delta (u i+1) (v i)-DetStructures.delta (u i) (v i))) =
      (b i).atSite (u i) * (DetStructures.delta (DetStructures.KM.rowJump u i) v-DetStructures.delta u v) := by
    rw [mul_comm ((b i).atSite (u i)), ← mul_assoc, mul_sub,
      DetStructures.Path.prod_delta_update, DetStructures.Path.prod_delta_update, Function.update_eq_self]
    simp only [DetStructures.KM.rowJump, Nat.add_comm]
    ring
  change (∑ i, (∏ k ∈ Finset.univ.erase i, DetStructures.delta (u k) (v k)) *
    ((b i).atSite (u i) * (DetStructures.delta (u i+1) (v i)-DetStructures.delta (u i) (v i)))) = _
  simp_rw [hterm]
  have hscan := ConditionedBirth.scan_generator b u v
  simp only [ConditionedBirth.rawGenerator, delta_eq_detDelta] at hscan
  rw [← hscan, hd]
  rfl

/-- Exact finite truncation for the unrestricted frozen scan. -/
theorem scan_power_eq_finite {n : ℕ} (b : Fin n → Rates) (B m : ℕ) (x y : Fin n → Fin B) :
    DetStructures.matrixPower (ConditionedBirth.scanStep b) m
      (DetStructures.Path.embedRow x) (DetStructures.Path.embedRow y) = (fullStep b B ^ m) x y := by
  induction m generalizing x with
  | zero =>
    simp [DetStructures.matrixPower, DetStructures.delta, Matrix.one_apply,
      (DetStructures.Path.embedRow_injective n B).eq_iff]
  | succ m ih =>
    rw [DetStructures.matrixPower, pow_succ', Matrix.mul_apply]
    have hz (z : Fin n → ℕ) (hn : z ∉ Set.range (@DetStructures.Path.embedRow n B)) :
        ConditionedBirth.scanStep b (DetStructures.Path.embedRow x) z *
          DetStructures.matrixPower (ConditionedBirth.scanStep b) m z (DetStructures.Path.embedRow y) = 0 := by
      have hzy : ¬ z ≤ DetStructures.Path.embedRow y := by
        intro hzy
        exact hn ⟨fun i => ⟨z i, (hzy i).trans_lt (y i).isLt⟩, rfl⟩
      rw [DetStructures.matrixPower_eq_zero_of_not_le
        (fun u v huv => by
          by_contra h
          exact huv (ConditionedBirth.scanStep_mono b u v h)) m z (DetStructures.Path.embedRow y) hzy, mul_zero]
    have hs := ((DetStructures.Path.embedRow_injective n B).hasSum_iff hz).mp
      (hasSum_fintype (fun z : Fin n → Fin B =>
        ConditionedBirth.scanStep b (DetStructures.Path.embedRow x) (DetStructures.Path.embedRow z) *
          DetStructures.matrixPower (ConditionedBirth.scanStep b) m
            (DetStructures.Path.embedRow z) (DetStructures.Path.embedRow y)))
    change (∑' z, ConditionedBirth.scanStep b (DetStructures.Path.embedRow x) z *
      DetStructures.matrixPower (ConditionedBirth.scanStep b) m z (DetStructures.Path.embedRow y)) = _
    rw [hs.tsum_eq]
    exact Finset.sum_congr rfl (fun z _ => by rw [ih]; rfl)

theorem scan_poisson_eq_product_finite {n : ℕ} (b : Fin n → Rates) (B : ℕ) (t : ℝ≥0)
    (x y : Fin n → Fin B) :
    DetStructures.poissonEvolution (ConditionedBirth.clock b) (ConditionedBirth.scanStep b) t
      (DetStructures.Path.embedRow x) (DetStructures.Path.embedRow y) =
      ∏ i, birthMass (b i) t (x i).val (y i).val := by
  rw [DetStructures.poissonEvolution_eq_finitePoissonFlow _ _ _ DetStructures.Path.embedRow
      (fun m => scan_power_eq_finite b B m), DetStructures.finitePoissonFlow_eq_exp_generator,
    ← familyGenerator_eq_scan, ← familyProduct_exp]
  change (∏ i, NormedSpace.exp ((t:ℝ) • DetStructures.KM.generatorMatrix (b i).toDetEnvironment B) (x i) (y i)) = _
  apply Finset.prod_congr rfl
  intro i hi
  calc
    _ = DetStructures.birth (b i).toDetEnvironment t (x i).val (y i).val := by
      rw [DetStructures.birth_eq_finitePoissonFlow, DetStructures.finitePoissonFlow_eq_exp_generator]
      rfl
    _ = _ := detBirth_eq_birthMass (b i) t t.property _ _

theorem scan_poisson_eq_product {n : ℕ} (b : Fin n → Rates) (t : ℝ≥0) (x y : Fin n → ℕ) :
    DetStructures.poissonEvolution (ConditionedBirth.clock b) (ConditionedBirth.scanStep b) t x y =
      ∏ i, birthMass (b i) t (x i) (y i) := by
  let B := (∑ i, (x i+y i))+1
  have hb (i : Fin n) : x i < B ∧ y i < B := by
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le (x j+y j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  exact scan_poisson_eq_product_finite b B t (fun i => ⟨x i,(hb i).1⟩) (fun i => ⟨y i,(hb i).2⟩)


end InhomogeneousModels.ConditionedBirthSeparation
