module
public import DetStructures.Multilevel.Evolution.Prefix
public import DetStructures.HarmonicSemigroup

                                                                        
                                                                        
                          
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel.Evolution

variable (harray : ∀ (E : Environment) (N : ℕ) (t : ℝ), 0 ≤ t →
  ∀ (x : W (N+1)) (b : State (N+1)),
    HasSum (fun a => arrayFibre E N x a * pushBlock E (N+1) t a b)
      (gibbs E N (fun z => doobKM E (N+1) t x.val z) b))
include harray

/-- The actual full-array edge, in the normalized form required by the
proved generic Markov-functions theorem. -/
theorem array_intertwining_hasSum (E : Environment) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : W (N+1)) (b : State (N+1)) :
    HasSum (fun a => arrayFibre E N x a * pushBlock E (N+1) t a b)
      (chamberKM E (N+1) t x (topChamber b) * arrayFibre E N (topChamber b) b) := by
  have h := harray E N t ht x b
  have he : gibbs E N (fun z => doobKM E (N+1) t x.val z) b =
      chamberKM E (N+1) t x (topChamber b) * arrayFibre E N (topChamber b) b := by
    rw [gibbs_eq_mixture]
    exact MarkovFunctions.linked_density topChamber (arrayFibre E N)
      (arrayFibre_support E N) (fun y => doobKM E (N+1) t x.val y.val) b
  rw [he] at h
  exact h

/-- Gibbs evolution follows by mixing the one genuine array-fibre edge. -/
theorem gibbs_evolution (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (t : ℝ) (ht : 0 ≤ t) (b : State (N+1)) :
    (∑' a, gibbs E N (rowDensity μ) a * pushBlock E (N+1) t a b) =
      gibbs E N (evolveTop E μ t) b := by
  have hinit : gibbs E N (rowDensity μ) =
      (fun a => ∑' x : W (N+1), (μ x).toReal * arrayFibre E N x a) := by
    funext a
    rw [gibbs_eq_mixture]
    apply tsum_congr
    intro x
    simp [rowDensity, x.property]
  rw [hinit, counting_matrix_assoc (fun _ : Unit => pmf_toReal_countingProbability μ)
    (arrayFibre_countingProbability E N) (pushBlock_countingProbability E (N+1) t ht) () b]
  simp_rw [(harray E N t ht _ _).tsum_eq]
  by_cases hb : Admissible b
  · simp only [gibbs, hb, ↓reduceIte, evolveTop]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro x
    ring
  · simp [gibbs, hb]

/-- The full top-chamber process has its Markov finite-dimensional laws. -/
theorem top_chamber_fdd (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times) (x : Fin (m+1) → W (N+1)) :
    (∑' a : Fin (m+1) → State (N+1),
      if (fun j => topChamber (a j)) = x then
        fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times a else 0) =
      fdd (chamberKM E (N+1)) (fun y => (μ y).toReal) times x := by
  have h := MarkovFunctions.fdd_projection topChamber (arrayFibre E N)
    (arrayFibre_countingProbability E N) (arrayFibre_support E N)
    (pushBlock E (N+1)) (chamberKM E (N+1))
    (pushBlock_countingProbability E (N+1)) (array_intertwining_hasSum harray E N)
    (pmf_toReal_countingProbability μ) m times htimes hmono x
  have he : (fun a => (μ (topChamber a)).toReal * arrayFibre E N (topChamber a) a) =
      gibbs E N (rowDensity μ) := funext (fun a => (gibbs_eq_linked_density E N μ a).symm)
  rw [he] at h
  convert h using 1
  apply tsum_congr
  intro a
  by_cases hh : (fun j => topChamber (a j)) = x <;> simp [hh]

/-- The literal raw top-row process has the same law, because invalid array
observations have zero full-path density. -/
theorem top_fdd (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times) (x : Fin (m+1) → W (N+1)) :
    (∑' a : Fin (m+1) → State (N+1),
      if (fun j => top (a j)) = (fun j => (x j).val) then
        fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times a else 0) =
      fdd (chamberKM E (N+1)) (fun y => (μ y).toReal) times x := by
  rw [raw_top_fdd_eq]
  exact top_chamber_fdd harray E N μ m times htimes hmono x

                                                                         
                                                                        
theorem row_fdd (E : Environment) (N : ℕ) (μ : PMF (W (N+1)))
    (k : Fin (N+1)) (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times) (x : Fin (m+1) → W (k.val+1)) :
    (∑' a : Fin (m+1) → State (N+1),
      if (fun j => row (a j) k.val) = (fun j => (x j).val) then
        fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times a else 0) =
      fdd (chamberKM E (k.val+1)) (fun y => initialRow E N μ k y.val) times x := by
  let π : (Fin (m+1) → State (N+1)) → (Fin (m+1) → State (k.val+1)) :=
    fun a j => project (k.val+1) (a j)
  let σ : (Fin (m+1) → State (k.val+1)) → (Fin (m+1) → Row (k.val+1)) :=
    fun b j => top (b j)
  have hw := MarkovFunctions.fdd_countingProbability (pushBlock E (N+1))
    (pushBlock_countingProbability E (N+1)) (gibbs_countingProbability E N μ)
    m times htimes hmono
  have hc := MarkovFunctions.countingPushforward_comp π σ hw (fun j => (x j).val)
  have he : σ ∘ π = (fun a : Fin (m+1) → State (N+1) => fun j => row (a j) k.val) := by
    funext a j
    exact InitialPrefix.top_project (a j) k.val
  rw [he] at hc
  dsimp only [π, σ] at hc
  rw [prefix_path_fdd E N μ k m times htimes hmono] at hc
  have ht := top_fdd harray E k.val (InitialPrefix.initialRowPMF E N μ k)
    m times htimes hmono x
  simp only [InitialPrefix.initialRowPMF_toReal] at ht
  calc
    (∑' a : Fin (m+1) → State (N+1),
        if (fun j => row (a j) k.val) = (fun j => (x j).val) then
          fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times a else 0) =
        countingPushforward
          (fun a : Fin (m+1) → State (N+1) => fun j => row (a j) k.val)
          (fdd (pushBlock E (N+1)) (gibbs E N (rowDensity μ)) times)
          (fun j => (x j).val) := by
      unfold countingPushforward
      apply tsum_congr
      intro a
      by_cases hh : (fun j => row (a j) k.val) = (fun j => (x j).val) <;> simp [hh]
    _ = countingPushforward (fun b : Fin (m+1) → State (k.val+1) => fun j => top (b j))
        (fdd (pushBlock E (k.val+1))
          (gibbs E k.val (rowDensity (InitialPrefix.initialRowPMF E N μ k))) times)
        (fun j => (x j).val) := hc.symm
    _ = _ := by
      convert ht using 1
      unfold countingPushforward
      apply tsum_congr
      intro b
      by_cases hh : (fun j => top (b j)) = (fun j => (x j).val) <;> simp [hh]

end DetStructures.Multilevel.Evolution
