module

public import KM.TaylorKernelRemainder
public import Mathlib.Algebra.Order.Floor.Semiring

                                                                     
                                                                      
                                                                         
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KM.ScalingLimit

/-- Add the same displacement to both coordinates of the source level. -/
def shiftLevel (k : ℕ) : Level → Level
  | .original n => .original (k + n)
  | .dual n => .dual (k + n)

@[simp] theorem shiftLevel_first (k : ℕ) (l : Level) :
    (shiftLevel k l).first = k + l.first := by
  cases l <;> rfl

@[simp] theorem shiftLevel_second (k : ℕ) (l : Level) :
    (shiftLevel k l).second = k + l.second := by
  cases l <;> rfl

@[simp] theorem shiftLevel_isDual (k : ℕ) (l : Level) :
    (shiftLevel k l).isDual = l.isDual := by
  cases l <;> rfl

@[simp] theorem shiftLevel_height (k : ℕ) (l : Level) :
    (shiftLevel k l).height = 2 * k + l.height := by
  cases l <;> simp only [shiftLevel, Level.height] <;> omega

theorem shiftLevel_injective (k : ℕ) : Function.Injective (shiftLevel k) := by
  intro l m h
  cases l <;> cases m <;> simp_all [shiftLevel]

def shiftPoint (k : ℕ) (z : Point) : Point := (shiftLevel k z.1, z.2)

theorem shiftPoint_injective (k : ℕ) : Function.Injective (shiftPoint k) := by
  intro z w h
  have hfst : shiftLevel k z.1 = shiftLevel k w.1 := congrArg (fun p : Point => p.1) h
  have hsnd : (shiftPoint k z).2 = (shiftPoint k w).2 := congrArg (fun p : Point => p.2) h
  change z.2 = w.2 at hsnd
  exact Prod.ext (shiftLevel_injective k hfst) hsnd

/-- The exact displacement used at observation number `N`. -/
def displacement (η : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ) * η⌋₊

/-- The threshold contribution of the heat contour. -/
def saddleWeight (α s : ℝ) : ℝ :=
  if α < s then 1 else if s = α then 1/2 else 0

@[simp] theorem saddleWeight_of_lt {s α : ℝ} (h : s < α) : saddleWeight α s = 0 := by
  simp [saddleWeight, not_lt_of_ge h.le, h.ne]

@[simp] theorem saddleWeight_of_gt {s α : ℝ} (h : α < s) : saddleWeight α s = 1 := by
  simp [saddleWeight, h]

@[simp] theorem saddleWeight_at (α : ℝ) : saddleWeight α α = 1/2 := by
  simp [saddleWeight]

                                                                  
                                                                 
                                                                 
                                                              
def correctedKernel (R : Rates) (w : Measure ℝ) (α : ℝ) (z z' : Point) : ℂ :=
  ∫ s : ℝ, ((if z'.1.height ≤ z.1.height then 1 else 0) - (saddleWeight α s : ℂ)) *
    barP R z.1 z.2 (s : ℂ) * (s : ℂ)^((z.1.second : ℤ) - z'.1.second) *
      tildeP R z'.1 z'.2 (s : ℂ) ∂rowMeasure R w z.1

                                                                      
                            
def Theorem14Corrected : Prop :=
  ∀ (R : Rates), R.lattice = .halfLine → PositiveRates R →
    ∀ (w : Measure ℝ), SpectralMeasureSpec R w → IsCompact w.support →
    ∀ (r : ℝ), GoodRadius w r →
    ∀ (τ η : ℝ), 0 < τ → 0 < η → ∀ z z' : Point,
      Tendsto (fun N : ℕ => KM.kernel R w ((N : ℝ) * τ) r
          (shiftPoint (displacement η N) z) (shiftPoint (displacement η N) z'))
        atTop (𝓝 (correctedKernel R w (η/τ) z z'))

end KM.ScalingLimit
