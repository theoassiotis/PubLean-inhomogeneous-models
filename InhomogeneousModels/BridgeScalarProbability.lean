module

public import InhomogeneousModels.BridgeScalarProbabilityFactors

/-! Definition 2.49 as an actual normalized killed-history law, and its
p=1 identification with (129). Only the finitely used factors are constrained.
The partition is proved strictly positive by the source high-strip witness. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators
namespace InhomogeneousModels.BridgeScalar
open BlockToeplitzBridge

/-- Exact chronological single-factor symbol at observation step r. -/
def bridgeSymbols (steps : ℕ → DiscreteStep) (r : ℕ) : BlockToeplitz.Symbol 1 :=
  scalarSymbol (steps r).symbol

/-- Independent path weights after the exact collision test at every strip. -/
def killedPrefix (a : Rates) (steps : ℕ → DiscreteStep) {n : ℕ} (start : W n) :
    (m : ℕ) → History n m → ℝ
  | 0,h => KilledDiscrete.killedMass a (steps 0) start.val (h 0).val
  | m+1,h => killedPrefix a steps start m (h ∘ Fin.castSucc) *
      KilledDiscrete.killedMass a (steps (m+1)) (h (Fin.last m).castSucc).val
        (h (Fin.last (m+1))).val

/-- Source killed history with fixed packed and shifted packed endpoints. -/
def killedWeight (a : Rates) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (h : History (1*N) m) : ℝ :=
  killedPrefix a steps (packedRow (1*N)) m h *
    KilledDiscrete.killedMass a (steps (m+1)) (h (Fin.last m)).val (terminalRow (1*N) M).val

theorem killedPrefix_nonneg (a : Rates) (steps : ℕ → DiscreteStep) {n : ℕ}
    (start : W n) (m : ℕ) (hs : ∀r, r≤m → (steps r).admissible a) (h : History n m) :
    0 ≤ killedPrefix a steps start m h := by
  induction m with
  | zero => exact KilledDiscrete.killedMass_nonneg a _ (hs 0 le_rfl) _ _
  | succ m ih =>
    exact mul_nonneg (ih (fun r hr => hs r hr.step) _)
      (KilledDiscrete.killedMass_nonneg a _ (hs (m+1) le_rfl) _ _)

theorem killedWeight_nonneg (a : Rates) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (hs : ∀r, r≤m+1 → (steps r).admissible a) (h : History (1*N) m) :
    0 ≤ killedWeight a steps N M m h :=
  mul_nonneg (killedPrefix_nonneg a steps _ m (fun r hr => hs r hr.step) h)
    (KilledDiscrete.killedMass_nonneg a _ (hs _ le_rfl) _ _)

theorem prefixWeight_eq_killedPrefix {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep) {n : ℕ}
    (start : W n) (m : ℕ) (hs : ∀r,r≤m → (steps r).admissible a)
    (hg : ∀r,r≤m → ∀β,steps r = .geometric β → β*R≤1) (h : History n m) :
    prefixWeight a C (bridgeSymbols steps) start m h = (killedPrefix a steps start m h : ℂ) := by
  induction m with
  | zero =>
    rw [prefixWeight,bridgeSymbols,scalarSymbol_rowMinor]
    exact KilledDiscrete.rowMinor_step hR hC _ (hs 0 le_rfl) (hg 0 le_rfl) _ _
  | succ m ih =>
    rw [prefixWeight,killedPrefix,ih (fun r hr => hs r hr.step) (fun r hr => hg r hr.step)]
    rw [bridgeSymbols,scalarSymbol_rowMinor,KilledDiscrete.rowMinor_step hR hC _
      (hs _ le_rfl) (hg _ le_rfl),Complex.ofReal_mul]

theorem weight_eq_killedWeight {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (hs : ∀r,r≤m+1 → (steps r).admissible a)
    (hg : ∀r,r≤m+1 → ∀β,steps r = .geometric β → β*R≤1) (h : History (1*N) m) :
    weight a C (bridgeSymbols steps) N M m h = (killedWeight a steps N M m h : ℂ) := by
  change prefixWeight a C (bridgeSymbols steps) (packedRow (1*N)) m h *
    BlockToeplitzBridge.rowMinor a C (scalarSymbol (steps (m+1)).symbol) (h (Fin.last m)) (terminalRow (1*N) (1*M)) = _
  rw [Nat.one_mul M]
  rw [prefixWeight_eq_killedPrefix hR hC steps _ m (fun r hr => hs r hr.step)
    (fun r hr => hg r hr.step),scalarSymbol_rowMinor,
    KilledDiscrete.rowMinor_step hR hC _ (hs _ le_rfl) (hg _ le_rfl)]
  simp only [killedWeight, Complex.ofReal_mul]

/-- The source witness at free time r+1. -/
def witnessHistory (H : Finset ℕ) (N m : ℕ) : History N m :=
  fun r => terminalRow N (chosenCount H (r.val+1))

theorem killedPrefix_witness_pos (a : Rates) (steps : ℕ → DiscreteStep)
    (H : Finset ℕ) (N m : ℕ)
    (hc : ∀r,r≤m → PositiveChoice a (steps r) (r∈H)) :
    0 < killedPrefix a steps (packedRow N) m (witnessHistory H N m) := by
  induction m with
  | zero =>
    have he : packedRow N = terminalRow N (chosenCount H 0) := by
      apply Subtype.ext; funext i; simp [packedRow,terminalRow]
    rw [killedPrefix,he]
    by_cases hh : 0∈H <;> simpa [witnessHistory,chosenCount_succ,hh] using
      killedMass_terminal_choice_pos a (steps 0) (0∈H) (hc 0 le_rfl) N (chosenCount H 0)
  | succ m ih =>
    change 0 < killedPrefix a steps (packedRow N) m (witnessHistory H N m) *
      KilledDiscrete.killedMass a (steps (m+1)) (terminalRow N (chosenCount H (m+1))).val
        (terminalRow N (chosenCount H (m+1+1))).val
    apply mul_pos (ih (fun r hr => hc r hr.step))
    by_cases hh : (m+1)∈H <;> simpa only [chosenCount_succ,hh,ite_true,ite_false] using
      killedMass_terminal_choice_pos a (steps (m+1)) ((m+1)∈H) (hc _ le_rfl)
        N (chosenCount H (m+1))

theorem killedWeight_witness_pos (a : Rates) (steps : ℕ → DiscreteStep)
    (H : Finset ℕ) (N m : ℕ)
    (hc : ∀r,r≤m+1 → PositiveChoice a (steps r) (r∈H)) :
    0 < killedWeight a steps N (chosenCount H (m+2)) m (witnessHistory H (1*N) m) := by
  apply mul_pos (killedPrefix_witness_pos a steps H (1*N) m (fun r hr => hc r hr.step))
  by_cases hh : (m+1)∈H <;> simpa only [witnessHistory,Fin.val_last,chosenCount_succ,hh,ite_true,ite_false] using
    killedMass_terminal_choice_pos a (steps (m+1)) ((m+1)∈H) (hc _ le_rfl)
      (1*N) (chosenCount H (m+1))

/-- The exact finite set of scalar factors is holomorphic on the common
source contour window. Unused future steps are unrestricted. -/
theorem bridgeSymbols_holomorphic {a : Rates} {R : ℝ} (steps : ℕ → DiscreteStep)
    (m : ℕ) (hs : ∀r,r≤m+1 → (steps r).admissible a)
    (hg : ∀r,r≤m+1 → ∀β,steps r = .geometric β → β*R≤1) :
    HolomorphicPrefix R (bridgeSymbols steps) (m+1) := by
  intro r hr i j
  exact KilledDiscrete.symbol_differentiable (steps r) (hs r hr) (hg r hr)

/-- Source positivity is proved from a specific surviving history, rather
than assumed for the scalar bridge. -/
theorem discrete_bridge_positivity {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (H : Finset ℕ) (N m : ℕ)
    (hs : ∀r,r≤m+1 → (steps r).admissible a)
    (hg : ∀r,r≤m+1 → ∀β,steps r = .geometric β → β*R≤1)
    (hc : ∀r,r≤m+1 → PositiveChoice a (steps r) (r∈H)) :
    Positivity a C (bridgeSymbols steps) N (chosenCount H (m+2)) m := by
  have hRpos : 0<R := a.spread_nonneg.trans_lt hR
  have he := weight_eq_killedWeight hRpos hC steps N (chosenCount H (m+2)) m hs hg
  have hf := bridgeSymbols_holomorphic steps m hs hg
  have hsum := Complex.reCLM.hasSum (weight_hasSum_det_gram hR hC
    N (chosenCount H (m+2)) m hf)
  change HasSum (fun h => (weight a C (bridgeSymbols steps) N (chosenCount H (m+2)) m h).re)
    (gram a C (bridgeSymbols steps) N (chosenCount H (m+2)) m).det.re at hsum
  have hn (h : History (1*N) m) : 0 ≤ (weight a C (bridgeSymbols steps)
      N (chosenCount H (m+2)) m h).re := by
    rw [he h,Complex.ofReal_re]
    exact killedWeight_nonneg a steps N _ m hs h
  refine ⟨?_,hn,?_⟩
  · intro h; rw [he h]; rfl
  · rw [←hsum.tsum_eq]
    apply hsum.summable.tsum_pos hn (witnessHistory H (1*N) m)
    rw [he,Complex.ofReal_re]
    exact killedWeight_witness_pos a steps H N m hc

/-- The actual normalized killed histories are a probability law. There is
no additional scalar partition-positivity hypothesis. -/
theorem discrete_bridge_countingProbability {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (H : Finset ℕ) (N m : ℕ)
    (hs : ∀r,r≤m+1 → (steps r).admissible a)
    (hg : ∀r,r≤m+1 → ∀β,steps r = .geometric β → β*R≤1)
    (hc : ∀r,r≤m+1 → PositiveChoice a (steps r) (r∈H)) :
    DetStructures.CountingProbability (mass a C (bridgeSymbols steps)
      N (chosenCount H (m+2)) m) :=
  mass_countingProbability hR hC N _ m (bridgeSymbols_holomorphic steps m hs hg)
    (discrete_bridge_positivity hR hC steps H N m hs hg hc)

theorem discrete_bridge_law_probability {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep)
    (H : Finset ℕ) (N m : ℕ)
    (hs : ∀r,r≤m+1 → (steps r).admissible a)
    (hg : ∀r,r≤m+1 → ∀β,steps r = .geometric β → β*R≤1)
    (hc : ∀r,r≤m+1 → PositiveChoice a (steps r) (r∈H)) :
    IsProbabilityMeasure (law a C (bridgeSymbols steps) N (chosenCount H (m+2)) m) :=
  law_probability hR hC N _ m (bridgeSymbols_holomorphic steps m hs hg)
    (discrete_bridge_positivity hR hC steps H N m hs hg hc)

/-- Equation (129) equals the independently killed history product divided
by its strictly positive partition function. -/
theorem discrete_bridge_mass_eq_killed {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (hs : ∀r,r≤m+1 → (steps r).admissible a)
    (hg : ∀r,r≤m+1 → ∀β,steps r = .geometric β → β*R≤1) (h : History (1*N) m) :
    mass a C (bridgeSymbols steps) N M m h =
      killedWeight a steps N M m h / normalizer a C (bridgeSymbols steps) N M m := by
  unfold mass
  rw [weight_eq_killedWeight hR hC steps N M m hs hg,Complex.ofReal_re]

end InhomogeneousModels.BridgeScalar
