module
public import DetStructures.MarkovFunctions
public import DetStructures.TwoLevel.Marginals
public import DetStructures.TwoLevel.Initial
public import DetStructures.HarmonicSemigroup

                                                           
                                                                          
                                                                       
                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.UpperProcess

/-- The honest link on the actual two-level carrier, supported over its upper row. -/
def fibreLink (E : Environment) {n : ℕ} (x : W (n+1)) (q : TwoLevel n) : ℝ :=
  if q.val.2 = x then doobLink E x.val (lowerRow q) else 0

/-- Lift an actual summable lower-row density to its fixed-upper-row fibre. -/
theorem fibre_hasSum {n : ℕ} (x : W (n+1)) (f : W n → ℝ) (s : ℝ)
    (hsupp : ∀ y, ¬ Interlaces y.val x.val → f y = 0) (hs : HasSum f s) :
    HasSum (fun q : TwoLevel n => if q.val.2 = x then f q.val.1 else 0) s := by
  let F : W n × W (n+1) → ℝ := fun p => if p.2 = x then f p.1 else 0
  let emb : W n → W n × W (n+1) := fun y => (y,x)
  have hemb : Function.Injective emb := fun _ _ h => congrArg Prod.fst h
  have hzero (p : W n × W (n+1)) (hp : p ∉ Set.range emb) : F p = 0 := by
    have hx : p.2 ≠ x := by
      intro hx
      exact hp ⟨p.1, Prod.ext rfl hx.symm⟩
    simp [F, hx]
  have hcomp : F ∘ emb = f := by funext y; simp [F, emb]
  have hF : HasSum F s := (hemb.hasSum_iff hzero).mp (hcomp ▸ hs)
  have hsuppF : Function.support F ⊆ {p | Interlaces p.1.val p.2.val} := by
    intro p hp
    by_contra hi
    apply hp
    by_cases hx : p.2 = x
    · simp only [F, hx, ↓reduceIte]
      exact hsupp p.1 (hx ▸ hi)
    · simp [F, hx]
  exact (hasSum_subtype_iff_of_support_subset hsuppF).mpr hF

theorem fibreLink_support (E : Environment) {n : ℕ} (x : W (n+1)) (q : TwoLevel n)
    (hx : q.val.2 ≠ x) : fibreLink E x q = 0 := by simp [fibreLink, hx]

theorem fibreLink_countingProbability (E : Environment) {n : ℕ} (x : W (n+1)) :
    CountingProbability (fibreLink E x) := by
  have hd := (linkFoundation E n x).2
  have hs := fibre_hasSum x (fun y => doobLink E x.val y.val) 1
    (fun y hy => by simp [doobLink, link, hy]) (hd.2.2 ▸ hd.2.1.hasSum)
  exact ⟨fun q => by
    unfold fibreLink
    split_ifs <;> first | exact doobLink_nonneg E x q.val.1 | exact le_rfl,
    hs.summable, hs.tsum_eq⟩

/-- Equation (17), after the literal Doob factors cancel. -/
theorem lower_doob_intertwining_hasSum (E : Environment) {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (x : W (n+1)) (q' : TwoLevel n) :
    HasSum (fun y : W n => doobLink E x.val y.val *
      (h E n (lowerRow q') / h E n y.val *
        twoKernel E n t y.val (lowerRow q') x.val (upperRow q')))
      (chamberKM E (n+1) t x q'.val.2 *
        doobLink E (upperRow q') (lowerRow q')) := by
  have hraw := TL.link_twoKernel_hasSum E t ht x q'
  convert hraw.mul_left (h E n (lowerRow q') / h E (n+1) x.val) using 1
  · funext y
    dsimp [doobLink]
    field_simp [(h_pos E y.val y.property).ne']
  · dsimp [chamberKM, doobKM, doobLink, upperRow]
    field_simp [(h_pos E q'.val.2.val q'.val.2.property).ne']

/-- The genuine one-step intertwining on the full two-level carrier. -/
theorem fibreLink_doobTwo_hasSum (E : Environment) {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t) (x : W (n+1)) (q' : TwoLevel n) :
    HasSum (fun q : TwoLevel n => fibreLink E x q * doobTwo E n t q q')
      (chamberKM E (n+1) t x q'.val.2 * fibreLink E q'.val.2 q') := by
  have hs := fibre_hasSum x
    (fun y => doobLink E x.val y.val *
      (h E n (lowerRow q') / h E n y.val *
        twoKernel E n t y.val (lowerRow q') x.val (upperRow q')))
    (chamberKM E (n+1) t x q'.val.2 * doobLink E (upperRow q') (lowerRow q'))
    (fun y hy => by simp [doobLink, link, hy])
    (lower_doob_intertwining_hasSum E t ht x q')
  convert hs using 1
  · funext q
    by_cases hx : q.val.2 = x
    · simp only [fibreLink, hx, ↓reduceIte, doobTwo, upperRow, lowerRow]
    · simp [fibreLink, hx]
  · simp [fibreLink, upperRow]

                                                                               
theorem linked_initial_eq (E : Environment) {n : ℕ} (μ : PMF (W (n+1))) :
    (fun q : TwoLevel n => (μ q.val.2).toReal * fibreLink E q.val.2 q) =
      twoInitial E μ := by
  funext q
  simp [fibreLink, twoInitial, upperRow]

                                                                            
                                                                         
theorem projected_fdd_of_stochastic (E : Environment) (n : ℕ)
    (hP : StochasticSemigroup (doobTwo E n)) (μ : PMF (W (n+1)))
    (m : ℕ) (times : Fin (m+1) → ℝ)
    (htimes : ∀ j, 0 ≤ times j) (hmono : Monotone times)
    (x : Fin (m+1) → W (n+1)) :
    (∑' q : Fin (m+1) → TwoLevel n,
      if (fun j => (q j).val.2) = x then fdd (doobTwo E n) (twoInitial E μ) times q
      else 0) = fdd (chamberKM E (n+1)) (fun y => (μ y).toReal) times x := by
  have h := MarkovFunctions.fdd_projection (fun q : TwoLevel n => q.val.2)
    (fibreLink E) (fibreLink_countingProbability E)
    (fun x q hx => fibreLink_support E x q hx)
    (doobTwo E n) (chamberKM E (n+1))
    (fun t ht q => ⟨hP.1 t ht q, hP.2.1 t ht q⟩)
    (fun t ht x q => fibreLink_doobTwo_hasSum E t ht x q)
    (pmf_toReal_countingProbability μ) m times htimes hmono x
  simpa only [linked_initial_eq] using h

/-- Equation (25)'s endpoint density factorisation, with genuine summation. -/
theorem endpoint_factorization_of_stochastic (E : Environment) (n : ℕ)
    (hP : StochasticSemigroup (doobTwo E n)) (μ : PMF (W (n+1)))
    (t : ℝ) (ht : 0 ≤ t) (q : TwoLevel n) :
    (∑' q₀, twoInitial E μ q₀ * doobTwo E n t q₀ q) =
      (∑' x₀ : W (n+1), (μ x₀).toReal *
        doobKM E (n+1) t x₀.val (upperRow q)) *
          doobLink E (upperRow q) (lowerRow q) := by
  have h := MarkovFunctions.linked_evolution (fun q : TwoLevel n => q.val.2)
    (fibreLink E) (fibreLink_countingProbability E)
    (fun x q hx => fibreLink_support E x q hx)
    (doobTwo E n t) (chamberKM E (n+1) t)
    (fun q => ⟨hP.1 t ht q, hP.2.1 t ht q⟩)
    (fun x q => fibreLink_doobTwo_hasSum E t ht x q)
    (pmf_toReal_countingProbability μ) q
  simpa only [fibreLink, ↓reduceIte, chamberKM, upperRow, twoInitial] using h

end UpperProcess

                                                                        
                                                                        
                                          
theorem theorem220_of_doobTwo_stochastic
    (hP : ∀ E : Environment, ∀ n : ℕ, 0 < n → StochasticSemigroup (doobTwo E n)) :
    Theorem220 := by
  intro E n hn
  refine ⟨hP E n hn, chamberKM_stochasticSemigroup E (n+1), ?_⟩
  intro μ
  exact ⟨twoInitial_countingProbability E μ,
    UpperProcess.projected_fdd_of_stochastic E n (hP E n hn) μ,
    UpperProcess.endpoint_factorization_of_stochastic E n (hP E n hn) μ⟩

end DetStructures
