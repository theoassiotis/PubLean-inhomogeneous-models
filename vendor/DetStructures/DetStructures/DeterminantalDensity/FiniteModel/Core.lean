module
public import DetStructures.DeterminantalDensity
public import DetStructures.Convolutions.Virtual
public import DetStructures.EynardMehta.BlockTransfer
public import DetStructures.Multilevel.FiniteArray.Geometry

/-! Actual finite Eynard--Mehta data for the source phi/Psi ensemble.
Levels in `LevelSite` are zero based; the physical level is one plus that index. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity.FiniteModel

def phi (E : Environment) (B : ℕ) : ℕ → Matrix (Fin B) (Fin B) ℝ :=
  fun _ y x => CV.phi E y.val x.val

def virtual (_E : Environment) (B : ℕ) : ℕ → Fin B → ℝ := fun _ _ => 1

def terminal (E : Environment) (t R : ℝ) (N B : ℕ) : Matrix (Fin B) (Fin N) ℝ :=
  fun x i => (BO.Psi E t R i.rev.val x.val).re

def transfer (E : Environment) (N B : ℕ) : Matrix (EynardMehta.LevelSite N B) (EynardMehta.LevelSite N B) ℝ :=
  EynardMehta.blockTransfer (phi E B)

def injection (E : Environment) (N B : ℕ) : Matrix (Fin N) (EynardMehta.LevelSite N B) ℝ :=
  EynardMehta.blockInjection (virtual E B)

def terminalBlock (E : Environment) (t R : ℝ) (N B : ℕ) :
    Matrix (EynardMehta.LevelSite N B) (Fin N) ℝ :=
  fun s i => if s.1.val + 1 = N then terminal E t R N B s.2 i else 0

def gram (E : Environment) (t R : ℝ) (N B : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  EynardMehta.extendedGram (transfer E N B) (injection E N B) (terminalBlock E t R N B)

def kernel (E : Environment) (t R : ℝ) (N B : ℕ) : Matrix (EynardMehta.LevelSite N B) (EynardMehta.LevelSite N B) ℝ :=
  EynardMehta.extendedKernel (transfer E N B) (injection E N B) (terminalBlock E t R N B)

/-- A source point belongs to the actual finite level/site box. -/
def Inside (N B : ℕ) (z : Point) : Prop := z.1.val ≤ N ∧ z.2 < B

/-- Convert a source point to the finite zero-based level/site carrier. -/
def siteOfPoint {N B : ℕ} (z : Point) (hz : Inside N B z) : EynardMehta.LevelSite N B :=
  (⟨z.1.val - 1, by
    have hpos : 0 < z.1.val := z.1.property
    have hlevel : z.1.val ≤ N := hz.1
    omega⟩, ⟨z.2, hz.2⟩)

/-- The unique canonical total source-point cutoff kernel. It is literally
zero outside the finite box, including every point when N = 0. -/
def modelCutoffKernel (E : Environment) (t R : ℝ) (N B : ℕ) (u v : Point) : ℂ :=
  if hu : Inside N B u then
    if hv : Inside N B v then (kernel E t R N B (siteOfPoint u hu) (siteOfPoint v hv) : ℂ)
    else 0
  else 0

theorem modelCutoffKernel_of_inside (E : Environment) (t R : ℝ) (N B : ℕ)
    (u v : Point) (hu : Inside N B u) (hv : Inside N B v) :
    modelCutoffKernel E t R N B u v =
      (kernel E t R N B (siteOfPoint u hu) (siteOfPoint v hv) : ℂ) := by
  simp only [modelCutoffKernel, dite_eq_left hu, dite_eq_left hv]

theorem modelCutoffKernel_zero_of_left (E : Environment) (t R : ℝ) (N B : ℕ)
    (u v : Point) (hu : ¬ Inside N B u) : modelCutoffKernel E t R N B u v = 0 := by
  simp only [modelCutoffKernel, dite_eq_right hu]

@[simp] theorem modelCutoffKernel_zero_levels (E : Environment) (t R : ℝ) (B : ℕ)
    (u v : Point) : modelCutoffKernel E t R 0 B u v = 0 := by
  apply modelCutoffKernel_zero_of_left
  intro hu
  have hpos : 0 < u.1.val := u.1.property
  have hlevel : u.1.val ≤ 0 := hu.1
  omega

def partialGram (E : Environment) (t R : ℝ) (N B : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  EynardMehta.virtualBasis (phi E B) (virtual E B) N * terminal E t R N B

/-- Endpoint-containing finite spatial sums already contain the whole
virtual convolution, because phi moves strictly to the right. -/
theorem virtualConvolution_finite_sum (E : Environment) (B k : ℕ) (x : Fin B) :
    (∑ y : Fin B, CV.virtualConvolution E k y.val * CV.phi E y.val x.val) =
      CV.virtualConvolution E (k + 1) x.val := by
  have hz (y : ℕ) (hn : y ∉ Set.range (Fin.val : Fin B → ℕ)) :
      CV.virtualConvolution E k y * CV.phi E y x.val = 0 := by
    have hy : B ≤ y := by
      by_contra h
      exact hn ⟨⟨y, by omega⟩, rfl⟩
    simp [CV.phi, show ¬ y < x.val by omega]
  have hs := (Fin.val_injective.hasSum_iff hz).mpr (CV.virtualConvolution_hasSum E k x.val)
  simpa [Function.comp_apply, tsum_fintype] using hs.tsum_eq

/-- The actual propagated virtual basis has the source descending degrees. -/
theorem virtualBasis_apply (E : Environment) (B N : ℕ) (i : Fin N) (x : Fin B) :
    EynardMehta.virtualBasis (phi E B) (virtual E B) N i x = CV.virtualConvolution E i.rev.val x.val := by
  induction N generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => simp [EynardMehta.virtualBasis, virtual, CV.virtualConvolution]
    | cast i =>
      simp only [EynardMehta.virtualBasis, Fin.lastCases_castSucc, Matrix.mul_apply, Fin.rev_castSucc,
        Fin.val_succ]
      change (∑ y : Fin B, EynardMehta.virtualBasis (phi E B) (virtual E B) n i y *
        CV.phi E y.val x.val) = _
      calc
        _ = ∑ y : Fin B, CV.virtualConvolution E i.rev.val y.val * CV.phi E y.val x.val := by
          apply Finset.sum_congr rfl
          intro y _
          rw [ih i y]
        _ = _ := virtualConvolution_finite_sum E B i.rev.val x

theorem partialGram_apply (E : Environment) (t R : ℝ) (N B : ℕ) (i j : Fin N) :
    partialGram E t R N B i j =
      ∑ x : Fin B, CV.virtualConvolution E i.rev.val x.val * (BO.Psi E t R j.rev.val x.val).re := by
  simp only [partialGram, Matrix.mul_apply, virtualBasis_apply, terminal]

end DetStructures.DeterminantalDensity.FiniteModel
