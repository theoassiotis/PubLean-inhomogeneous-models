module
public import DetStructures.Multilevel.FiniteIntertwining
public import DetStructures.TwoLevel.Doob
public import DetStructures.TwoLevel.UpperProcess

/-! Exact bounded two-level Doob generators and their normalized fibre link.
The generator intertwining is derived from the checked determinant identity
at nonnegative times, rather than supplied as an assumption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.FiniteDoob
open FiniteIntertwining

/-- The top-row harmonic weight on the actual bounded chamber. -/
def topH (E : Environment) (n B : ℕ) (x : KM.Chamber (n + 1) B) : ℝ :=
  h E (n + 1) (KM.chamberEmbed x).val

/-- The lower-row harmonic weight on bounded interlacing pairs. -/
def twoH (E : Environment) (n B : ℕ) (q : TwoDynamics.FiniteTwo n B) : ℝ :=
  h E n (lowerRow q.val)

def topGenerator (E : Environment) (n B : ℕ) :
    Matrix (KM.Chamber (n + 1) B) (KM.Chamber (n + 1) B) ℝ :=
  gaugeMatrix (topH E n B) (KM.chamberGenerator E (n + 1) B)

def twoGenerator (E : Environment) (n B : ℕ) :
    Matrix (TwoDynamics.FiniteTwo n B) (TwoDynamics.FiniteTwo n B) ℝ :=
  gaugeMatrix (twoH E n B) (TwoDynamics.finiteGenerator E n B)

def fibreLinkMatrix (E : Environment) (n B : ℕ) :
    Matrix (KM.Chamber (n + 1) B) (TwoDynamics.FiniteTwo n B) ℝ :=
  fun x q => UpperProcess.fibreLink E (KM.chamberEmbed x) q.val

theorem topH_pos (E : Environment) (n B : ℕ) (x : KM.Chamber (n + 1) B) :
    0 < topH E n B x := h_pos E _ (KM.chamberEmbed x).property

theorem twoH_pos (E : Environment) (n B : ℕ) (q : TwoDynamics.FiniteTwo n B) :
    0 < twoH E n B q := h_pos E _ q.val.val.1.property

/-- The bounded chamber Doob exponential is the literal chamber kernel. -/
theorem chamberKM_eq_exp (E : Environment) (n B : ℕ) (t : ℝ)
    (x y : KM.Chamber (n + 1) B) :
    chamberKM E (n + 1) t (KM.chamberEmbed x) (KM.chamberEmbed y) =
      NormedSpace.exp (t • topGenerator E n B) x y := by
  have hk : karlinMcGregor E (n + 1) t (KM.chamberEmbed x).val (KM.chamberEmbed y).val =
      NormedSpace.exp (t • KM.chamberGenerator E (n + 1) B) x y := by
    rw [← KM.killed_eq_karlinMcGregor, KM.killed_eq_finitePoissonFlow,
      finitePoissonFlow_eq_exp_generator]
    rfl
  change topH E n B y / topH E n B x * _ = _
  rw [hk]
  change gaugeMatrix (topH E n B) (NormedSpace.exp (t • KM.chamberGenerator E (n + 1) B)) x y = _
  rw [gaugeMatrix_exp _ (fun z => (topH_pos E n B z).ne'), gaugeMatrix_smul]
  rfl

/-- The bounded two-level Doob exponential is the literal block determinant
transform at every nonnegative time. -/
theorem doobTwo_eq_exp (E : Environment) (n B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (q r : TwoDynamics.FiniteTwo n B) :
    doobTwo E n t q.val r.val = NormedSpace.exp (t • twoGenerator E n B) q r := by
  unfold doobTwo
  rw [TwoDynamics.twoKernel_eq_clockKernel E n t ht q.val r.val,
    TwoDynamics.kernel_eq_finite_exp E n B t q r]
  change gaugeMatrix (twoH E n B) (NormedSpace.exp (t • TwoDynamics.finiteGenerator E n B)) q r = _
  rw [gaugeMatrix_exp _ (fun z => (twoH_pos E n B z).ne'), gaugeMatrix_smul]
  rfl

/-- The upper endpoint of a bounded pair, as an actual bounded chamber. -/
def upperChamber {n B : ℕ} (q : TwoDynamics.FiniteTwo n B) : KM.Chamber (n + 1) B :=
  ⟨fun i => ⟨upperRow q.val i, q.property i⟩, q.val.val.2.property⟩

@[simp] theorem chamberEmbed_upperChamber {n B : ℕ} (q : TwoDynamics.FiniteTwo n B) :
    KM.chamberEmbed (upperChamber q) = q.val.val.2 := by
  apply Subtype.ext
  rfl

/-- The finite fibre link is supported at the exact upper coordinate. -/
theorem fibreLinkMatrix_apply (E : Environment) (n B : ℕ)
    (x : KM.Chamber (n + 1) B) (q : TwoDynamics.FiniteTwo n B) :
    fibreLinkMatrix E n B x q =
      if x = upperChamber q then doobLink E (upperRow q.val) (lowerRow q.val) else 0 := by
  have he : q.val.val.2 = KM.chamberEmbed x ↔ x = upperChamber q := by
    rw [← chamberEmbed_upperChamber q, (KM.chamberEmbed_injective (n + 1) B).eq_iff, eq_comm]
  simp only [fibreLinkMatrix, UpperProcess.fibreLink, he]
  split_ifs with hx
  · subst x
    rfl
  · rfl

/-- The exact normalized equation (17) has finite initial support whenever
its upper source lies in the box. No spatial cutoff approximation is used. -/
theorem fibreLink_doobTwo_finite_sum (E : Environment) (n B : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : KM.Chamber (n + 1) B) (r : TwoDynamics.FiniteTwo n B) :
    (∑ q : TwoDynamics.FiniteTwo n B, fibreLinkMatrix E n B x q * doobTwo E n t q.val r.val) =
      chamberKM E (n + 1) t (KM.chamberEmbed x) r.val.val.2 *
        doobLink E (upperRow r.val) (lowerRow r.val) := by
  let f : TwoLevel n → ℝ := fun q => UpperProcess.fibreLink E (KM.chamberEmbed x) q *
    doobTwo E n t q r.val
  have hz (q : TwoLevel n) (hn : q ∉ Set.range (Subtype.val : TwoDynamics.FiniteTwo n B → TwoLevel n)) :
      f q = 0 := by
    by_cases he : q.val.2 = KM.chamberEmbed x
    · apply False.elim
      apply hn
      refine ⟨⟨q, ?_⟩, rfl⟩
      intro j
      change q.val.2.val j < B
      rw [he]
      exact (x.val j).isLt
    · simp [f, UpperProcess.fibreLink, he]
  have hfull := UpperProcess.fibreLink_doobTwo_hasSum E t ht (KM.chamberEmbed x) r.val
  have hs : HasSum (fun q : TwoDynamics.FiniteTwo n B => f q.val)
      (chamberKM E (n + 1) t (KM.chamberEmbed x) r.val.val.2 *
        UpperProcess.fibreLink E r.val.val.2 r.val) :=
    (Subtype.val_injective.hasSum_iff hz).mpr hfull
  simpa [Function.comp_apply, f, fibreLinkMatrix, UpperProcess.fibreLink, upperRow, tsum_fintype] using hs.tsum_eq

/-- Exact finite exponential intertwining on nonnegative time, obtained from
normalized equation (17) and the two independently checked finite exponentials. -/
theorem exp_intertwining_nonneg (E : Environment) (n B : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    fibreLinkMatrix E n B * NormedSpace.exp (t • twoGenerator E n B) =
      NormedSpace.exp (t • topGenerator E n B) * fibreLinkMatrix E n B := by
  ext x r
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc
    _ = ∑ q : TwoDynamics.FiniteTwo n B,
        fibreLinkMatrix E n B x q * doobTwo E n t q.val r.val := by
      apply Finset.sum_congr rfl
      intro q _
      rw [doobTwo_eq_exp E n B t ht q r]
    _ = chamberKM E (n + 1) t (KM.chamberEmbed x) r.val.val.2 *
        doobLink E (upperRow r.val) (lowerRow r.val) :=
      fibreLink_doobTwo_finite_sum E n B t ht x r
    _ = NormedSpace.exp (t • topGenerator E n B) x (upperChamber r) *
        doobLink E (upperRow r.val) (lowerRow r.val) := by
      rw [← chamberEmbed_upperChamber r, chamberKM_eq_exp E n B t x (upperChamber r)]
    _ = _ := by
      simp [fibreLinkMatrix_apply, mul_ite]

/-- The literal bounded Doob generators intertwine through their actual
fibre link. Right differentiation at zero uses only the proved t ≥ 0 identity. -/
theorem generator_intertwining (E : Environment) (n B : ℕ) :
    fibreLinkMatrix E n B * twoGenerator E n B =
      topGenerator E n B * fibreLinkMatrix E n B :=
  generator_intertwining_of_nonneg_exp _ _ _ (exp_intertwining_nonneg E n B)

/-- The established generator relation also extends the finite exponential
intertwining to every real time. -/
theorem exp_intertwining (E : Environment) (n B : ℕ) (t : ℝ) :
    fibreLinkMatrix E n B * NormedSpace.exp (t • twoGenerator E n B) =
      NormedSpace.exp (t • topGenerator E n B) * fibreLinkMatrix E n B :=
  matrix_exp_intertwining _ _ _ (generator_intertwining E n B) t

end DetStructures.FiniteDoob
