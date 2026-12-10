module

public import KM.GeneralGibbsInitialPaths
public import KM.GeneralGibbsBoundedMinimal

                                                                     
                                                                        
                                                           

@[expose] public section

noncomputable section

open MeasureTheory
open DetStructures (CountingProbability countingPushforward fdd)
open scoped ENNReal NNReal

namespace KM.GeneralGibbs

def Increasing.topKernel {L : Lattice} : {n : ℕ} → Increasing L n →
    ℝ → Chamber L (n+1) → Chamber L (n+1) → ℝ
  | 0, D => bottomKernel D.bottom
  | n+1, D => (D.up (Fin.last n)).upperKernel

def Alternating.topKernel {L : Lattice} : {n : ℕ} → Alternating L n →
    ℝ → Chamber L (n+1) → Chamber L (n+1) → ℝ
  | 0, D => bottomKernel D.bottom
  | n+1, D => (D.up (Fin.last n)).upperKernel

def evolveTop {X : Type*} (w : X → ℝ) (P : ℝ → X → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∑' y, w y * P t y x

abbrev ArrayPath (L : Lattice) (A : Layout) (d : ℕ) := PathSpace.Space (LegalState L A d)

/-- Finite observations of the actual array law, using the independently
defined minimal array masses as its transition weights. -/
def ArrayPathFDD {L : Lattice} {A : Layout} {d : ℕ} (μ : Measure (ArrayPath L A d))
    (R : Fin d → Rates) (w : LegalState L A d → ℝ) : Prop :=
  ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times →
    ∀ z : Fin (m+1) → LegalState L A d,
      μ {f | (fun i => PathSpace.eval (times i) f) = z} =
        ENNReal.ofReal (fdd (fun t a b => (minimalMass R t a b).toReal) w
          (fun i => (times i : ℝ)) z)

theorem boundedPathLawFrom_arrayPathFDD {L : Lattice} {A : Layout} {d : ℕ}
    (E : BoundedArrayRates L A d) {w : LegalState L A d → ℝ} (hw : CountingProbability w) :
    ArrayPathFDD (boundedPathLawFrom E w) E.rates w := by
  intro m t ht z
  rw [boundedPathLawFrom_fdd E hw t ht z]
  apply congrArg ENNReal.ofReal
  have he (s : ℝ) (hs : 0 ≤ s) (a b : LegalState L A d) :
      (minimalMass E.rates s a b).toReal = kernel E s a b := by
    rw [minimalMass_eq_boundedKernel E s hs, ENNReal.toReal_ofReal
      ((kernel_stochasticSemigroup E).1 s hs a b)]
  have hf (j : Fin m) (a b : LegalState L A d) :
      (minimalMass E.rates ((t j.succ : ℝ) - t j.castSucc) a b).toReal =
        kernel E ((t j.succ : ℝ) - t j.castSucc) a b :=
    he _ (sub_nonneg.mpr (show (t j.castSucc : ℝ) ≤ t j.succ from ht j.castSucc_le_succ)) a b
  have h₀ (a b : LegalState L A d) :
      (minimalMass E.rates (t 0) a b).toReal = kernel E (t 0) a b :=
    he _ (t 0).prop a b
  simp only [fdd, h₀, hf]

/-- The projected row has the complete finite-dimensional law of its
specified semigroup, starting from the actual Gibbs row marginal. -/
def RowPathFDD {L : Lattice} {A : Layout} {d k : ℕ} (μ : Measure (ArrayPath L A d))
    (w : LegalState L A d → ℝ) (p : LegalState L A d → Chamber L k)
    (P : ℝ → Chamber L k → Chamber L k → ℝ) : Prop :=
  ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times →
    ∀ z : Fin (m+1) → Chamber L k,
      μ {f | (fun i => p (PathSpace.eval (times i) f)) = z} =
        ENNReal.ofReal (fdd P (countingPushforward p w) (fun i => (times i : ℝ)) z)

/-- Proposition 3.6, including the Markov path projections of every
row and the literal evolved mass (45). -/
def Proposition36 : Prop :=
  ∀ (L : Lattice) (n : ℕ) (D : Increasing L n), D.Compatible →
    ∀ w : Chamber L (n+1) → ℝ, CountingProbability w →
      ∃ μ : Measure (ArrayPath L .increasing (n+1)),
        IsProbabilityMeasure μ ∧ ArrayPathFDD μ D.freeRates (D.legalGibbsMass w) ∧
        RowPathFDD μ (D.legalGibbsMass w) (fun a => ((increasingStateEquiv L n).symm a).row 0)
          (bottomKernel D.bottom) ∧
        (∀ i : Fin n, RowPathFDD μ (D.legalGibbsMass w)
          (fun a => ((increasingStateEquiv L n).symm a).row i.succ) (D.up i).upperKernel) ∧
        ∀ (T : ℝ), 0 < T → ∀ a : LegalState L .increasing (n+1),
          μ {f | PathSpace.eval T f = a} =
            ENNReal.ofReal (D.legalGibbsMass (evolveTop w D.topKernel T) a)

/-- Proposition 3.8, including both parities of Markov path
projections and the literal evolved mass (52). -/
def Proposition38 : Prop :=
  ∀ (L : Lattice) (n : ℕ) (D : Alternating L n), D.Compatible →
    ∀ w : Chamber L (n+1) → ℝ, CountingProbability w →
      ∃ μ : Measure (ArrayPath L .alternating (2*n+1)),
        IsProbabilityMeasure μ ∧ ArrayPathFDD μ D.freeRates (D.legalGibbsMass w) ∧
        RowPathFDD μ (D.legalGibbsMass w) (fun a => ((alternatingStateEquiv L n).symm a).odd 0)
          (bottomKernel D.bottom) ∧
        (∀ i : Fin n, RowPathFDD μ (D.legalGibbsMass w)
          (fun a => ((alternatingStateEquiv L n).symm a).even i) (D.same i).upperKernel) ∧
        (∀ i : Fin n, RowPathFDD μ (D.legalGibbsMass w)
          (fun a => ((alternatingStateEquiv L n).symm a).odd i.succ) (D.up i).upperKernel) ∧
        ∀ (T : ℝ), 0 < T → ∀ a : LegalState L .alternating (2*n+1),
          μ {f | PathSpace.eval T f = a} =
            ENNReal.ofReal (D.legalGibbsMass (evolveTop w D.topKernel T) a)

end KM.GeneralGibbs
