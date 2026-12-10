module

public import KM.SpectralEvolutionExpPolynomial

/-! Proposition 9.2 and Remark 9.3 on exponential-polynomial multipliers.
Finite polynomial basis expansions on the two outer endpoints reduce the
middle composition to the genuine scalar Chapman–Kolmogorov sum. Signed
Cauchy–Binet lifts that sum to the actual harmonic-ratio chamber kernels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.SpectralEvolution
open CoherentSpectralMass HalfLineChambers GibbsPacked

theorem spectralEntry_mul_eq_sum_repr_right {R : Rates} (hR : PositiveRates R)
    (dual : Bool) (w : Measure ℝ) (p : Polynomial ℝ) (ψ : ℝ → ℝ) (i j : ℕ)
    (hi : ∀ k ∈ (polynomialBasisCoeff R hR dual p j).support,
      Integrable (fun x => (Q R dual k).eval x * (Q R dual i).eval x * ψ x)
        (spectralMeasure R dual w)) :
    spectralEntry R dual w (fun x => p.eval x * ψ x) i j =
      ∑ k ∈ (polynomialBasisCoeff R hR dual p j).support,
        (polynomialBasisCoeff R hR dual p j k * weight (activeRates R dual) j /
          weight (activeRates R dual) k) * spectralEntry R dual w ψ i k := by
  let W (k : ℕ) := weight (activeRates R dual) k
  let c := polynomialBasisCoeff R hR dual p j
  apply mul_left_cancel₀ (active_weight_pos R hR dual i).ne'
  change W i * spectralEntry R dual w (fun x => p.eval x * ψ x) i j =
    W i * ∑ k ∈ c.support, (c k * W j / W k) * spectralEntry R dual w ψ i k
  rw [spectralEntry_weighted_symmetry R dual w (fun x => p.eval x * ψ x) i j,
    spectralEntry_mul_eq_sum_repr_left hR dual w p ψ j i hi, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change W j * (c k * spectralEntry R dual w ψ k i) = W i * ((c k * W j / W k) * spectralEntry R dual w ψ i k)
  calc
    _ = (c k * W j / W k) * (W k * spectralEntry R dual w ψ k i) := by
      have hW : W k ≠ 0 := (active_weight_pos R hR dual k).ne'
      field_simp [hW]
    _ = _ := by
      rw [← spectralEntry_weighted_symmetry R dual w ψ i k]
      ring

theorem spectralEntry_expPolynomial_left {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i j : ℕ) :
    spectralEntry R dual w (fun x => Real.exp (-t*x) * p.eval x) i j =
      ∑ k ∈ (polynomialBasisCoeff R hA.1 dual p i).support,
        polynomialBasisCoeff R hA.1 dual p i k * transition R dual t (natSite R hL k) (natSite R hL j) := by
  rw [show (fun x => Real.exp (-t*x) * p.eval x) = (fun x => p.eval x * Real.exp (-t*x)) from
    funext (fun _ => mul_comm _ _)]
  simp_rw [← spectralEntry_heat_eq_transition hL hA hw dual t ht]
  apply spectralEntry_mul_eq_sum_repr_left hA.1
  intro k _
  simpa only [eval_one,mul_one] using integrable_entry_exponential_polynomial hA.1 hw dual t ht 1 k j

theorem spectralEntry_expPolynomial_right {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i j : ℕ) :
    spectralEntry R dual w (fun x => Real.exp (-t*x) * p.eval x) i j =
      ∑ k ∈ (polynomialBasisCoeff R hA.1 dual p j).support,
        (polynomialBasisCoeff R hA.1 dual p j k * weight (activeRates R dual) j /
          weight (activeRates R dual) k) * transition R dual t (natSite R hL i) (natSite R hL k) := by
  rw [show (fun x => Real.exp (-t*x) * p.eval x) = (fun x => p.eval x * Real.exp (-t*x)) from
    funext (fun _ => mul_comm _ _)]
  simp_rw [← spectralEntry_heat_eq_transition hL hA hw dual t ht]
  apply spectralEntry_mul_eq_sum_repr_right hA.1
  intro k _
  simpa only [eval_one,mul_one] using integrable_entry_exponential_polynomial hA.1 hw dual t ht 1 k i

private theorem expPolynomial_mul (t s : ℝ) (p q : Polynomial ℝ) :
    (fun x => (Real.exp (-t*x) * p.eval x) * (Real.exp (-s*x) * q.eval x)) =
      (fun x => Real.exp (-(t+s)*x) * (p*q).eval x) := by
  funext x
  rw [eval_mul, show -(t+s)*x = -t*x + -s*x by ring, Real.exp_add]
  ring

/-- The actual absolute one-particle composition for two
exponential-polynomial spectral multipliers. -/
theorem spectralEntry_expPolynomial_comp_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (p q : Polynomial ℝ) (i j : ℕ) :
    HasSum (fun k => spectralEntry R dual w (fun x => Real.exp (-t*x) * p.eval x) i k *
      spectralEntry R dual w (fun x => Real.exp (-s*x) * q.eval x) k j)
      (spectralEntry R dual w (fun x => (Real.exp (-t*x)*p.eval x)*(Real.exp (-s*x)*q.eval x)) i j) := by
  let c := polynomialBasisCoeff R hA.1 dual p i
  let d := polynomialBasisCoeff R hA.1 dual q j
  let b (v : ℕ) := d v * weight (activeRates R dual) j / weight (activeRates R dual) v
  let P (u : ℝ) (k l : ℕ) := transition R dual u (natSite R hL k) (natSite R hL l)
  have hc (u v : ℕ) : HasSum (fun k => (c u * b v) * (P t u k * P s k v))
      ((c u * b v) * P (t+s) u v) := by
    have h := KilledSemigroup.halfLine_transition_hasSum R hA.1 hL dual t s ht hs
      (natSite R hL u) (natSite R hL v)
    exact h.mul_left (c u * b v)
  have h := hasSum_sum (s := c.support) fun u _ => hasSum_sum (s := d.support) fun v _ => hc u v
  have hm : spectralEntry R dual w (fun x => (Real.exp (-t*x)*p.eval x)*(Real.exp (-s*x)*q.eval x)) i j =
      ∑ u ∈ c.support, ∑ v ∈ d.support, (c u * b v) * P (t+s) u v := by
    rw [expPolynomial_mul t s p q]
    rw [show (fun x => Real.exp (-(t+s)*x) * (p*q).eval x) =
      (fun x => p.eval x * (Real.exp (-(t+s)*x) * q.eval x)) from funext (fun x => by
        rw [eval_mul]
        ring)]
    rw [spectralEntry_mul_eq_sum_repr_left hA.1 dual w p
      (fun x => Real.exp (-(t+s)*x)*q.eval x) i j (fun u _ =>
        integrable_entry_exponential_polynomial hA.1 hw dual (t+s) (add_nonneg ht hs) q u j)]
    apply Finset.sum_congr rfl
    intro u _
    rw [spectralEntry_expPolynomial_right hL hA hw dual (t+s) (add_nonneg ht hs) q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change c u * (b v * P (t+s) u v) = _
    ring
  rw [hm]
  apply h.congr_fun
  intro k
  rw [spectralEntry_expPolynomial_left hL hA hw dual t ht p,
    spectralEntry_expPolynomial_right hL hA hw dual s hs q, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change (c u * P t u k) * (b v * P s k v) = _
  ring

/-- Remark 9.3 for the actual full chamber evolutions. The direct
finite-basis composition covers the stated compact case and the whole
natural half-line domain. -/
theorem expPolynomial_evolution_comp_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (p q : Polynomial ℝ) (n : ℕ)
    (a z : Chamber R.lattice (n+1)) :
    HasSum (fun y => evolution R hL dual w (fun x => Real.exp (-t*x)*p.eval x) n a y *
      evolution R hL dual w (fun x => Real.exp (-s*x)*q.eval x) n y z)
      (evolution R hL dual w (fun x => (Real.exp (-t*x)*p.eval x)*(Real.exp (-s*x)*q.eval x)) n a z) :=
  evolution_comp_of_entry_hasSum hA.1 hL dual w _ _ _ n a z fun i j =>
    spectralEntry_expPolynomial_comp_hasSum hL hA hw dual t s ht hs p q
      ((toNatOrdered R hL a).val i) ((toNatOrdered R hL z).val j)

/-- Proposition 9.2, the two actual coherent mass evolutions (89) and (90). -/
theorem coherent_expPolynomial_evolution_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (p q : Polynomial ℝ) (n : ℕ)
    (z : Chamber R.lattice (n+1)) :
    HasSum (fun y => mass R hL dual w (fun x => Real.exp (-t*x)*p.eval x) n y *
      evolution R hL dual w (fun x => Real.exp (-s*x)*q.eval x) n y z)
      (mass R hL dual w (fun x => (Real.exp (-t*x)*p.eval x)*(Real.exp (-s*x)*q.eval x)) n z) := by
  have h := expPolynomial_evolution_comp_hasSum hL hA hw dual t s ht hs p q n
    (packedRow R hL (n+1)) z
  simp_rw [packed_expPolynomial_evolution_eq_mass hA.1 hL hw dual t ht p n,
    expPolynomial_mul t s p q,
    packed_expPolynomial_evolution_eq_mass hA.1 hL hw dual (t+s) (add_nonneg ht hs) (p*q) n] at h
  simpa only [expPolynomial_mul t s p q] using h

#print axioms spectralEntry_expPolynomial_comp_hasSum
#print axioms expPolynomial_evolution_comp_hasSum
#print axioms coherent_expPolynomial_evolution_hasSum
end KM.SpectralEvolution
