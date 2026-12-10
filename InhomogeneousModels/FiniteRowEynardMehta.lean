module

public import DetStructures.EynardMehta.BlockTransfer
public import DetStructures.EynardMehta.BlockHistory
public import DetStructures.EynardMehta.TestPoints
public import InhomogeneousModels.FiniteInclusionCoefficients

@[expose] public section

open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.FiniteRowEynardMehta

open DetStructures.EynardMehta

abbrev Chamber (n M : ℕ) := DetStructures.KM.FiniteCauchyBinet.Increasing n M
abbrev History (n M m : ℕ) := Fin (m + 1) → Chamber n M

variable {R : Type*} [CommRing R] {n M : ℕ}

/-- The initial row propagated through the first k transitions. Transition k+1
takes the chain from time index k to time index k+1. -/
def forward (A : Matrix (Fin n) (Fin M) R) (T : ℕ → Matrix (Fin M) (Fin M) R) :
    ℕ → Matrix (Fin n) (Fin M) R
  | 0 => A
  | k + 1 => forward A T k * T (k + 1)

/-- The first determinant and the consecutive transition determinants. -/
def prefixWeight (A : Matrix (Fin n) (Fin M) R) (T : ℕ → Matrix (Fin M) (Fin M) R) :
    (m : ℕ) → History n M m → R
  | 0, h => (A.submatrix id (h 0).val).det
  | m + 1, h =>
    prefixWeight A T m (h ∘ Fin.castSucc) *
      ((T (m + 1)).submatrix (h (Fin.last m).castSucc).val (h (Fin.last (m + 1))).val).det

def weight (A : Matrix (Fin n) (Fin M) R) (T : ℕ → Matrix (Fin M) (Fin M) R)
    (B : Matrix (Fin M) (Fin n) R) {m : ℕ} (h : History n M m) : R :=
  prefixWeight A T m h * (B.submatrix (h (Fin.last m)).val id).det

private theorem sum_snoc {γ : Type*} [Fintype γ] {k : ℕ} (f : (Fin (k + 1) → γ) → R) :
    (∑ x : Fin (k + 1) → γ, f x) =
      ∑ y : γ, ∑ x : Fin k → γ, f (Fin.snoc x y) := by
  let e := Fin.snocEquiv (fun _ : Fin (k + 1) => γ)
  change _ = ∑ y : γ, ∑ x : Fin k → γ, f (e (y, x))
  calc
    _ = ∑ x : γ × (Fin k → γ), f (e x) := (e.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type (fun x => f (e x))

/-- Ordered Cauchy–Binet at the last observed row. -/
theorem sum_prefixWeight (A : Matrix (Fin n) (Fin M) R) (T : ℕ → Matrix (Fin M) (Fin M) R)
    (m : ℕ) (y : Chamber n M) :
    (∑ h : Fin m → Chamber n M, prefixWeight A T m (Fin.snoc h y)) =
      ((forward A T m).submatrix id y.val).det := by
  induction m generalizing y with
  | zero =>
    apply Fintype.sum_eq_single (fun i => Fin.elim0 i)
    · intro h hh
      exact (hh (funext (fun i => Fin.elim0 i))).elim
  | succ m ih =>
    rw [sum_snoc]
    simp only [prefixWeight, Fin.snoc_comp_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      ← Finset.sum_mul, ih, forward]
    have hm : (forward A T m * T (m + 1)).submatrix id y.val =
        Matrix.of (fun i j => ∑ z, forward A T m i z * ((T (m + 1)).submatrix id y.val) z j) := by
      ext i j
      rfl
    rw [hm, FiniteCauchyBinet.determinant_comp]
    rfl

/-- The finite fixed-size chain partition is the propagated endpoint
pairing determinant. This is the successive Cauchy–Binet step. -/
theorem sum_weight (A : Matrix (Fin n) (Fin M) R) (T : ℕ → Matrix (Fin M) (Fin M) R)
    (B : Matrix (Fin M) (Fin n) R) (m : ℕ) :
    (∑ h : History n M m, weight A T B h) = (forward A T m * B).det := by
  rw [sum_snoc]
  simp only [weight, Fin.snoc_last, ← Finset.sum_mul, sum_prefixWeight]
  exact (FiniteCauchyBinet.determinant_comp (forward A T m) B).symm

private theorem det_submatrix_mul_diagonal {A : Matrix (Fin n) (Fin M) R}
    (d : Fin M → R) (y : Chamber n M) :
    ((A * Matrix.diagonal d).submatrix id y.val).det =
      (A.submatrix id y.val).det * ∏ i, d (y.val i) := by
  have h : (A * Matrix.diagonal d).submatrix id y.val =
      (A.submatrix id y.val) * Matrix.diagonal (fun i => d (y.val i)) := by
    ext i j
    simp
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

theorem prefixWeight_perturb (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (d : ℕ → Fin M → R)
    (m : ℕ) (h : History n M m) :
    prefixWeight (A * Matrix.diagonal (d 0)) (fun k => T k * Matrix.diagonal (d k)) m h =
      prefixWeight A T m h * ∏ k : Fin (m + 1), ∏ i, d k.val ((h k).val i) := by
  induction m with
  | zero =>
    simp [prefixWeight, det_submatrix_mul_diagonal]
  | succ m ih =>
    rw [prefixWeight, prefixWeight, ih,
      Fin.prod_univ_castSucc (fun k : Fin (m + 2) => ∏ i, d k.val ((h k).val i))]
    have he : (T (m + 1) * Matrix.diagonal (d (m + 1))).submatrix
        (h (Fin.last m).castSucc).val (h (Fin.last (m + 1))).val =
        ((T (m + 1)).submatrix (h (Fin.last m).castSucc).val id *
          Matrix.diagonal (d (m + 1))).submatrix id (h (Fin.last (m + 1))).val := by
      ext i j
      simp
    rw [he, det_submatrix_mul_diagonal]
    simp only [Fin.val_last, Fin.val_castSucc, Function.comp_apply, Matrix.submatrix_submatrix,
      Function.id_comp, Function.comp_id]
    ring

theorem weight_perturb (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (B : Matrix (Fin M) (Fin n) R)
    (d : ℕ → Fin M → R) (m : ℕ) (h : History n M m) :
    weight (A * Matrix.diagonal (d 0)) (fun k => T k * Matrix.diagonal (d k)) B h =
      weight A T B h * ∏ k : Fin (m + 1), ∏ i, d k.val ((h k).val i) := by
  unfold weight
  rw [prefixWeight_perturb]
  ring

/-- The initial basis occupies only the time-zero block. -/
def initialInjection {m : ℕ} (A : Matrix (Fin n) (Fin M) R) :
    Matrix (Fin n) (LevelSite (m + 1) M) R :=
  fun i j => if j.1.val = 0 then A i j.2 else 0

/-- The propagated start basis evaluated on each time block. -/
def blockForward {m : ℕ} (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) : Matrix (Fin n) (LevelSite (m + 1) M) R :=
  fun i j => forward A T j.1.val i j.2

/-- Place the final endpoint basis at the last observation time. -/
def terminalInjection {m : ℕ} (B : Matrix (Fin M) (Fin n) R) :
    Matrix (LevelSite (m + 1) M) (Fin n) R :=
  fun i j => if i.1.val = m then B i.2 j else 0

private theorem blockForward_mul {m : ℕ} (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (i : Fin n) (j : LevelSite (m + 1) M) :
    (blockForward (m := m) A T * blockTransfer (N := m + 1) T) i j =
      if j.1.val = 0 then 0 else (forward A T (j.1.val - 1) * T j.1.val) i j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : j.1.val = 0
  · rw [ite_eq_left hj]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro z _
    have hn : k.val + 1 ≠ j.1.val := by omega
    simp [blockTransfer, hn]
  · let k : Fin (m + 1) := ⟨j.1.val - 1, by have := j.1.isLt; omega⟩
    have hk : k.val + 1 = j.1.val := by dsimp [k]; omega
    rw [Finset.sum_eq_single k, ite_eq_right hj, Matrix.mul_apply]
    · simp only [blockTransfer, k, hk, ↓reduceIte, blockForward]
    · intro l _ hl
      have hn : l.val + 1 ≠ j.1.val := by
        intro he
        apply hl
        apply Fin.ext
        dsimp [k]
        omega
      simp [blockTransfer, hn]
    · simp

private theorem blockForward_equation {m : ℕ} (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) :
    (blockForward A T : Matrix (Fin n) (LevelSite (m + 1) M) R) *
        (1 - blockTransfer T) = initialInjection A := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext i j
  rw [Matrix.sub_apply, blockForward_mul]
  by_cases hj : j.1.val = 0
  · simp [blockForward, initialInjection, hj, forward]
  · have hs : j.1.val = (j.1.val - 1) + 1 := by omega
    have hforward : forward A T j.1.val = forward A T (j.1.val - 1) * T j.1.val := by
      calc
        _ = forward A T ((j.1.val - 1) + 1) := congrArg (forward A T) hs
        _ = forward A T (j.1.val - 1) * T ((j.1.val - 1) + 1) := rfl
        _ = _ := by rw [← hs]
    simp [blockForward, initialInjection, hj, hforward]

theorem blockForward_eq_resolvent {m : ℕ} (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) :
    (blockForward A T : Matrix (Fin n) (LevelSite (m + 1) M) R) =
      initialInjection A * (1 - blockTransfer T)⁻¹ := by
  have hu : IsUnit (1 - (blockTransfer T : Matrix (LevelSite (m + 1) M) _ R)).det :=
    blockTransfer_unperturbed_det T ▸ isUnit_one
  have h := congrArg (fun K => K * (1 - blockTransfer T)⁻¹)
    (blockForward_equation (m := m) A T)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at h
  exact h

private theorem blockForward_terminal {m : ℕ} (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (B : Matrix (Fin M) (Fin n) R) :
    blockForward A T * terminalInjection (m := m) B =
      forward A T m * B := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp [blockForward, terminalInjection]
  · intro l _ hl
    have hne : l.val ≠ m := by
      intro he
      apply hl
      exact Fin.ext he
    simp [terminalInjection, hne]
  · simp

/-- Identifies the fixed-cardinality pairing with the finite block resolvent
in the imported Eynard–Mehta determinant identity. -/
theorem extendedGram_eq_forward {m : ℕ} (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (B : Matrix (Fin M) (Fin n) R) :
    extendedGram (blockTransfer T) (initialInjection (m := m) A) (terminalInjection B) =
      forward A T m * B := by
  unfold extendedGram
  rw [← blockForward_eq_resolvent, blockForward_terminal]

private theorem initialInjection_perturb {m : ℕ}
    (A : Matrix (Fin n) (Fin M) R) (d : ℕ → Fin M → R) :
    initialInjection (m := m) (A * Matrix.diagonal (d 0)) =
      initialInjection A * Matrix.diagonal (fun j => d j.1.val j.2) := by
  ext i j
  by_cases hj : j.1.val = 0 <;> simp [initialInjection, hj, Matrix.mul_diagonal]

private theorem blockTransfer_perturb {m : ℕ}
    (T : ℕ → Matrix (Fin M) (Fin M) R) (d : ℕ → Fin M → R) :
    (blockTransfer (fun k => T k * Matrix.diagonal (d k)) :
        Matrix (LevelSite (m + 1) M) (LevelSite (m + 1) M) R) =
      blockTransfer T * Matrix.diagonal (fun j => d j.1.val j.2) := by
  ext i j
  by_cases h : i.1.val + 1 = j.1.val <;> simp [blockTransfer, h, Matrix.mul_diagonal]

/-- The finite extended kernel before identifying its propagators with the
chosen source basis. -/
def kernel (m : ℕ) (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (B : Matrix (Fin M) (Fin n) R) :
    Matrix (LevelSite (m + 1) M) (LevelSite (m + 1) M) R :=
  extendedKernel (blockTransfer T) (initialInjection A) (terminalInjection B)

private theorem diagonal_one_add {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → R) :
    Matrix.diagonal (fun i => 1 + f i) = 1 + Matrix.diagonal f := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Finite fixed-cardinality Eynard–Mehta generating determinant. The only
nontrivial hypothesis is invertibility of the endpoint pairing determinant. -/
theorem generating (m : ℕ) (A : Matrix (Fin n) (Fin M) R)
    (T : ℕ → Matrix (Fin M) (Fin M) R) (B : Matrix (Fin M) (Fin n) R)
    (hZ : IsUnit (forward A T m * B).det) (f : LevelSite (m + 1) M → R) :
    (∑ h : History n M m, weight A T B h *
      ∏ k : Fin (m + 1), ∏ i, (1 + f (k, (h k).val i))) =
      (forward A T m * B).det * (1 + Matrix.diagonal f * kernel m A T B).det := by
  let d : ℕ → Fin M → R := fun k z => if hk : k < m + 1 then 1 + f (⟨k, hk⟩,z) else 1
  have hd (k : Fin (m + 1)) (z : Fin M) : d k.val z = 1 + f (k,z) := by
    simp only [d, dite_eq_left k.isLt]
  have hdiag : Matrix.diagonal (fun j : LevelSite (m + 1) M => d j.1.val j.2) =
      1 + Matrix.diagonal f := by
    simp_rw [hd]
    exact diagonal_one_add f
  simp_rw [← hd]
  simp_rw [← weight_perturb A T B d m]
  rw [sum_weight, ← extendedGram_eq_forward (m := m), blockTransfer_perturb,
    initialInjection_perturb, hdiag]
  let W : Matrix (LevelSite (m + 1) M) _ R := blockTransfer T
  have hA : (1 - W).det = 1 := blockTransfer_unperturbed_det T
  have hB : (1 - W * (1 + Matrix.diagonal f)).det = 1 := by
    rw [← diagonal_one_add f]
    apply blockTransfer_det_one
  have hG : IsUnit (extendedGram W (initialInjection A) (terminalInjection B)).det := by
    unfold W
    rwa [extendedGram_eq_forward (m := m)]
  have he := extended_generating_determinant W (Matrix.diagonal f)
    (initialInjection A) (terminalInjection B) hA hB hG
  exact he.trans (by
    rw [extendedGram_eq_forward (m := m)]
    rfl)

/-- Realized time–site points of a finite strict row history. -/
def occupied {m : ℕ} (h : History n M m) : Finset (LevelSite (m + 1) M) :=
  Finset.univ.image (fun j : Fin (m + 1) × Fin n => (j.1, (h j.1).val j.2))

private theorem occupied_prod {m : ℕ} (h : History n M m) (f : LevelSite (m + 1) M → R) :
    (∏ z ∈ occupied h, f z) = ∏ k : Fin (m + 1), ∏ j, f (k, (h k).val j) := by
  unfold occupied
  rw [Finset.prod_image]
  · exact Fintype.prod_prod_type (fun j : Fin (m + 1) × Fin n => f (j.1, (h j.1).val j.2))
  · intro i hi j hj he
    obtain ⟨it, ix⟩ := i
    obtain ⟨jt, jx⟩ := j
    have ht : it = jt := congrArg Prod.fst he
    subst jt
    have hx : ix = jx := (h it).property.injective (congrArg Prod.snd he)
    exact Prod.ext rfl hx

@[simp]
theorem mem_occupied {m : ℕ} (h : History n M m) (z : LevelSite (m + 1) M) :
    z ∈ occupied h ↔ ∃ i, (h z.1).val i = z.2 := by
  simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, i⟩, hki⟩
    obtain rfl : k = z.1 := congrArg Prod.fst hki
    exact ⟨i, congrArg Prod.snd hki⟩
  · rintro ⟨i, hi⟩
    exact ⟨(z.1, i), Prod.ext rfl hi⟩

/-- Finite, fixed-cardinality inclusion correlations for any determinant
chain with nonzero partition. Positivity is needed only when interpreting
the normalized weights as a probability measure. -/
theorem correlations {𝕜 : Type*} [Field 𝕜] (m : ℕ) (A : Matrix (Fin n) (Fin M) 𝕜)
    (T : ℕ → Matrix (Fin M) (Fin M) 𝕜) (B : Matrix (Fin M) (Fin n) 𝕜)
    (hZ : (forward A T m * B).det ≠ 0) {k : ℕ}
    (sites : Fin k → LevelSite (m + 1) M) (hsites : Function.Injective sites) :
    (∑ h : History n M m, if ∀ i, ∃ j, (h (sites i).1).val j = (sites i).2 then
      weight A T B h / (forward A T m * B).det else 0) =
      Matrix.det (fun i j => kernel m A T B (sites i) (sites j)) := by
  let Z := (forward A T m * B).det
  let w : History n M m → 𝕜 := fun h => weight A T B h / Z
  have hgen (f : LevelSite (m + 1) M → 𝕜) :
      (∑ h, w h * ∏ z ∈ occupied h, (1 + f z)) =
        (1 + Matrix.diagonal f * kernel m A T B).det := by
    simp_rw [w, occupied_prod, div_mul_eq_mul_div]
    rw [← Finset.sum_div, generating m A T B (isUnit_iff_ne_zero.mpr hZ), mul_div_cancel_left₀ _ hZ]
  rw [← FiniteInclusionCoefficients.principalMinor_testPoints _ sites hsites]
  have he := FiniteInclusionCoefficients.inclusionMass_eq_principalMinor w occupied _ hgen
    (Finset.univ.image sites)
  rw [← he]
  apply Finset.sum_congr rfl
  intro h _
  have hi : Finset.univ.image sites ⊆ occupied h ↔ ∀ i, ∃ j, (h (sites i).1).val j = (sites i).2 := by
    constructor
    · intro hc i
      exact (mem_occupied h _).mp (hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · intro hc z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_occupied h _).mpr (hc i)
  simp only [hi, w, Z]

end InhomogeneousModels.FiniteRowEynardMehta
