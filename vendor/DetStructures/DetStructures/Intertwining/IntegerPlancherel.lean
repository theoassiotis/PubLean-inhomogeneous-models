module

public import DetStructures.Plancherel
public import DetStructures.IntegerGraph

                                                                       
                                                                          
                                                                           
                                                                              
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

/-- The actual embedding of a natural chamber into the integer chamber. -/
def embedIntegerChamber {n : ℕ} (x : W n) : IntegerW n :=
  ⟨embedRow x.val, (embedRow_strictMono_iff x.val).mpr x.property⟩

theorem embedIntegerChamber_injective (n : ℕ) : Function.Injective (@embedIntegerChamber n) := by
  intro x y hxy
  apply Subtype.ext
  have hh := congrArg (fun z : IntegerW n => natRow z.val) hxy
  simpa only [embedIntegerChamber, natRow_embedRow] using hh

/-- Read a nonnegative integer chamber as a natural chamber. -/
def natIntegerChamber {n : ℕ} (x : IntegerW n) (hx : PositiveIntegerRow x.val) : W n :=
  ⟨natRow x.val, by
    apply (embedRow_strictMono_iff (natRow x.val)).mp
    rw [embedRow_natRow x.val hx]
    exact x.property⟩

@[simp] theorem embed_natIntegerChamber {n : ℕ} (x : IntegerW n) (hx : PositiveIntegerRow x.val) :
    embedIntegerChamber (natIntegerChamber x hx) = x := by
  apply Subtype.ext
  exact embedRow_natRow x.val hx

theorem positiveIntegerChamber_iff_range {n : ℕ} (x : IntegerW n) :
    PositiveIntegerRow x.val ↔ x ∈ Set.range (@embedIntegerChamber n) := by
  constructor
  · intro hx
    exact ⟨natIntegerChamber x hx, embed_natIntegerChamber x hx⟩
  · rintro ⟨y, rfl⟩
    exact embedRow_positive y.val

@[simp] theorem integerPlancherel_embedIntegerChamber (E : Environment) (n : ℕ)
    (t : ℝ) (x : W n) :
    integerPlancherel E n t (embedIntegerChamber x) =
      doobKM E n t (fun i => i.val) x.val := by
  simp only [integerPlancherel, embedIntegerChamber, embedRow_positive, ite_true, natRow_embedRow]

theorem integerPlancherel_zero_of_not_range (E : Environment) (n : ℕ) (t : ℝ)
    (x : IntegerW n) (hx : x ∉ Set.range (@embedIntegerChamber n)) :
    integerPlancherel E n t x = 0 := by
  have hnot := (positiveIntegerChamber_iff_range x).not.mpr hx
  simp [integerPlancherel, hnot]

/-- Proposition 2.26's probability law is genuinely a probability after zero
extension to the full integer chamber. -/
theorem integerPlancherel_countingProbability (E : Environment) (n : ℕ) (hn : 0 < n)
    (t : ℝ) (ht : 0 ≤ t) : CountingProbability (integerPlancherel E n t) := by
  have hp := (proposition226 E t ht).1 n hn
  have hz := integerPlancherel_zero_of_not_range E n t
  have hs : HasSum (integerPlancherel E n t) 1 := by
    apply ((embedIntegerChamber_injective n).hasSum_iff hz).mp
    change HasSum (fun x : W n => integerPlancherel E n t (embedIntegerChamber x)) 1
    simpa only [integerPlancherel_embedIntegerChamber] using hp.2.1.hasSum_iff.mpr hp.2.2
  refine ⟨?_, hs.summable, hs.tsum_eq⟩
  intro x
  by_cases hx : PositiveIntegerRow x.val
  · rw [← embed_natIntegerChamber x hx, integerPlancherel_embedIntegerChamber]
    exact hp.1 (natIntegerChamber x hx)
  · simp [integerPlancherel, hx]

/-- Equation (28) on the full integer graph, with absolute convergence of the
upper-level series included in the assertion. -/
theorem integerPlancherel_link_hasSum (E : Environment) (rateExt : ℤ → ℝ)
    (hagree : ∀ k : ℕ, rateExt (k : ℤ) = E.rate k)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : 0 < n) (y : IntegerW n) :
    HasSum (fun x : IntegerW (n + 1) => integerPlancherel E (n + 1) t x *
      integerDoobLink rateExt x.val y.val) (integerPlancherel E n t y) := by
  have hz (x : IntegerW (n + 1)) (hx : x ∉ Set.range (@embedIntegerChamber (n + 1))) :
      integerPlancherel E (n + 1) t x * integerDoobLink rateExt x.val y.val = 0 := by
    rw [integerPlancherel_zero_of_not_range E (n + 1) t x hx, zero_mul]
  by_cases hy : PositiveIntegerRow y.val
  · let y' := natIntegerChamber y hy
    have hs : Summable (fun x : W (n + 1) => doobKM E (n + 1) t (fun i => i.val) x.val *
        doobLink E x.val y'.val) :=
      (chamberKM_link_intertwining E n t ht (packedChamber (n + 1)) y').1
    have hsum : HasSum (fun x : W (n + 1) => doobKM E (n + 1) t (fun i => i.val) x.val *
        doobLink E x.val y'.val) (doobKM E n t (fun i => i.val) y'.val) :=
      hs.hasSum_iff.mpr ((proposition226 E t ht).2 n hn y')
    apply ((embedIntegerChamber_injective (n + 1)).hasSum_iff hz).mp
    convert hsum using 1
    · funext x
      dsimp only [Function.comp_apply]
      rw [integerPlancherel_embedIntegerChamber]
      have hh := integerDoobLink_embedRow E rateExt hagree x y
      rw [ite_eq_left hy] at hh
      exact congrArg (fun v => doobKM E (n + 1) t (fun i => i.val) x.val * v) hh
    · simp only [integerPlancherel, hy, ite_true, y', natIntegerChamber]
  · have hzero : ∀ x : IntegerW (n + 1), integerPlancherel E (n + 1) t x *
        integerDoobLink rateExt x.val y.val = 0 := by
      intro x
      by_cases hx : PositiveIntegerRow x.val
      · rw [← embed_natIntegerChamber x hx]
        have hh := integerDoobLink_embedRow E rateExt hagree (natIntegerChamber x hx) y
        rw [ite_eq_right hy] at hh
        rw [show (embedIntegerChamber (natIntegerChamber x hx)).val =
          embedRow (natIntegerChamber x hx).val from rfl, hh, mul_zero]
      · simp [integerPlancherel, hx]
    have hf : (fun x : IntegerW (n + 1) => integerPlancherel E (n + 1) t x *
        integerDoobLink rateExt x.val y.val) = fun _ => 0 := funext hzero
    rw [hf]
    simp only [integerPlancherel, hy, ite_false]
    exact hasSum_zero

                                                                           
                                       
theorem integerGraph : IntegerGraphTarget := by
  intro E rateExt hrate hagree
  refine ⟨fun n x => integerDoobLink_countingProbability rateExt hrate x,
    fun n x => integerDimension_embedRow E rateExt hagree x.val x.property,
    fun n x y => integerDoobLink_embedRow E rateExt hagree x y, ?_⟩
  intro t ht n hn
  exact ⟨integerPlancherel_countingProbability E n hn t ht,
    fun y => (integerPlancherel_link_hasSum E rateExt hagree t ht n hn y).tsum_eq⟩

end DetStructures
