module

public import InhomogeneousModels.HeightDualityDiscreteMarginal
public import InhomogeneousModels.HeightDualityBirthWindowColumns

/-! Exact first-column marginal on live finite windows, retaining the source
same-depth array mass and its canonical stable extensions. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.HeightDualityDiscreteWindowPath
open HeightDuality HeightDualityBirthWindow

theorem lowerRight_eq_of_columnsAgree {N K : ℕ} {x y : RawArray N}
    (h : ColumnsAgree K x y) (q : Slot N) (hq : q.2.val < K) : lowerRight x q = lowerRight y q := by
  unfold lowerRight
  split_ifs
  · exact congrArg some (h _ _ hq)
  · rfl

theorem rowAtom_old_eq_of_columnsAgree (a : Rates) (step : DiscreteStep) {N K : ℕ}
    {x y : RawArray (N+1)} (h : ColumnsAgree K x y) (lower : RawArray N)
    (i : Fin (N+1)) (hi : i.val < K) (v : ℕ) :
    step.rowAtom a x lower i v = step.rowAtom a y lower i v := by
  have hs := h (Fin.last N) i hi
  have hc := lowerRight_eq_of_columnsAgree h ⟨Fin.last N,i⟩ hi
  cases step <;> simp only [DiscreteStep.rowAtom,hs,hc]

/-- The selected marginal depends on exactly the first K old and new columns. -/
theorem selectedColumnMass_eq_of_columnsAgree (b : ℕ → Rates) (step : DiscreteStep)
    (K : ℕ) {N : ℕ} {x y z w : RawArray N} (hxy : ColumnsAgree K x y) (hzw : ColumnsAgree K z w) :
    selectedColumnMass b step K N x z = selectedColumnMass b step K N y w := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hx : ColumnsAgree K (rawArrayPrefix x) (rawArrayPrefix y) := fun n i hi => hxy n.castSucc i hi
    have hz : ColumnsAgree K (rawArrayPrefix z) (rawArrayPrefix w) := fun n i hi => hzw n.castSucc i hi
    rw [selectedColumnMass,selectedColumnMass,ih hx hz]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hik := (Finset.mem_filter.mp hi).2
    rw [rowAtom_old_eq_of_columnsAgree (b N) step hxy _ i hik,
      HeightDuality.rowAtom_eq_of_columnsAgree (b N) step y hz i hik, hzw (Fin.last N) i hik]

/-- A live finite observation is exactly full first-K column agreement with
that window's canonical stable extension, including below its zero boundary. -/
theorem observe_some_iff_columnsAgree {K L D N : ℕ} (hN : K+L ≤ N) (z : Array N) (w : Window K L D) :
    observe hN z = some w ↔ ColumnsAgree K z.val (w.extend.val.truncate N).val := by
  constructor
  · exact fun hz n i hi => observe_some_particle hN z w hz n i hi
  · intro h
    have he := observe_eq_of_firstColumns (D:=D) hN z (w.extend.val.truncate N) h
    exact he.trans (observe_extend w hN)

/-- Exact live-target marginal, with no conditional stochastic hypothesis. -/
theorem live_target_hasSum {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : Array N) (v : Window K L D) :
    HasSum (fun y : Array N => if observe hN y = some v then LevelDiscreteArray.mass b step x y else 0)
      (selectedColumnMass b step K N x.val (v.extend.val.truncate N).val) := by
  have h := arrayMass_columns_hasSum b step hs K x (v.extend.val.truncate N).val
  convert h using 1
  funext y
  by_cases hy : observe hN y = some v
  · simp only [hy,ite_true, (observe_some_iff_columnsAgree hN y v).1 hy]
  · have hn : ¬ColumnsAgree K y.val (v.extend.val.truncate N).val :=
      fun h => hy ((observe_some_iff_columnsAgree hN y v).2 h)
    simp only [hy,hn,ite_false]

theorem live_target_pushforward {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates) (step : DiscreteStep)
    (hs : LevelDiscreteArray.Admissible b step) (x : Array N) (v : Window K L D) :
    DetStructures.countingPushforward (observe (D:=D) hN) (LevelDiscreteArray.mass b step x) (some v) =
      selectedColumnMass b step K N x.val (v.extend.val.truncate N).val := by
  have h := (live_target_hasSum hN b step hs x v).tsum_eq
  unfold DetStructures.countingPushforward
  convert h using 1
  congr 1
  funext y
  by_cases hy : observe hN y = some v <;> simp [hy]

theorem mass_mono_of_ne_zero {N : ℕ} (b : ℕ → Rates) (step : DiscreteStep) (x y : Array N)
    (h : LevelDiscreteArray.mass b step x y ≠ 0) : x.val ≤ y.val := by
  cases step with
  | bernoulli α =>
    have hs := LevelDiscreteArray.bernoulli_support b α x y.val h
    exact fun n i => (hs.2 n i).1
  | geometric β => exact (LevelDiscreteArray.geometric_support b β x y.val h).2.1

end InhomogeneousModels.HeightDualityDiscreteWindowPath
