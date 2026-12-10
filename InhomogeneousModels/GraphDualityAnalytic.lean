module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Group.FunctionSeries

                                                                     
                                                                     
                                           
@[expose] public section

open Set Filter
open scoped Topology
noncomputable section

namespace InhomogeneousModels.GraphDuality

/-- Analyticity along each coordinate line through the product domain. -/
def SeparatelyAnalyticOn {ι : Type*} [DecidableEq ι]
    (F : (ι → ℂ) → ℂ) (S : Set ℂ) : Prop :=
  ∀ x : ι → ℂ, (∀ i, x i ∈ S) → ∀ i,
    AnalyticOnNhd ℂ (fun z => F (Function.update x i z)) S

/-- Equality on a product of accumulating one-dimensional sets determines
separately analytic functions on the full finite product. -/
theorem eqOn_pi_of_frequently {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℂ) → ℂ} {S T : Set ℂ} {z₀ : ℂ}
    (hF : SeparatelyAnalyticOn F S) (hG : SeparatelyAnalyticOn G S)
    (hS : IsPreconnected S) (hz₀ : z₀ ∈ S) (hTS : T ⊆ S)
    (hacc : ∃ᶠ z in 𝓝[≠] z₀, z ∈ T)
    (hFG : ∀ x : ι → ℂ, (∀ i, x i ∈ T) → F x = G x) :
    ∀ x : ι → ℂ, (∀ i, x i ∈ S) → F x = G x := by
  classical
  have step (s : Finset ι) :
      ∀ x : ι → ℂ, (∀ i, x i ∈ S) → (∀ i, i ∉ s → x i ∈ T) → F x = G x := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx ht
      exact hFG x (fun i => ht i (by simp))
    | @insert i s hi ih =>
      intro x hx ht
      have hline : ∃ᶠ z in 𝓝[≠] z₀,
          F (Function.update x i z) = G (Function.update x i z) := by
        apply hacc.mono
        intro z hz
        apply ih (Function.update x i z)
        · intro j
          by_cases hj : j = i
          · subst j
            simpa using hTS hz
          · simpa [Function.update_of_ne hj] using hx j
        · intro j hj
          by_cases hji : j = i
          · subst j
            simpa using hz
          · simpa [Function.update_of_ne hji] using ht j (by simp [hj, hji])
      have heq := (hF x hx i).eqOn_of_preconnected_of_frequently_eq (hG x hx i)
        hS hz₀ hline (hx i)
      simpa only [Function.update_eq_self] using heq
  intro x hx
  exact step Finset.univ x hx (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- A closure formulation convenient for geometric coefficient domains. -/
theorem eqOn_pi_of_mem_closure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℂ) → ℂ} {S T : Set ℂ} {z₀ : ℂ}
    (hF : SeparatelyAnalyticOn F S) (hG : SeparatelyAnalyticOn G S)
    (hS : IsPreconnected S) (hz₀ : z₀ ∈ S) (hTS : T ⊆ S)
    (hacc : z₀ ∈ closure (T \ {z₀}))
    (hFG : ∀ x : ι → ℂ, (∀ i, x i ∈ T) → F x = G x) :
    ∀ x : ι → ℂ, (∀ i, x i ∈ S) → F x = G x :=
  eqOn_pi_of_frequently hF hG hS hz₀ hTS
    (mem_closure_ne_iff_frequently_within.mp hacc) hFG

                                                                      
                         
theorem eqOn_pi_of_open {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℂ) → ℂ} {S T : Set ℂ}
    (hF : SeparatelyAnalyticOn F S) (hG : SeparatelyAnalyticOn G S)
    (hS : IsPreconnected S) (hTS : T ⊆ S) (hT : IsOpen T) (hne : T.Nonempty)
    (hFG : ∀ x : ι → ℂ, (∀ i, x i ∈ T) → F x = G x) :
    ∀ x : ι → ℂ, (∀ i, x i ∈ S) → F x = G x := by
  obtain ⟨z₀,hz₀⟩ := hne
  apply eqOn_pi_of_frequently hF hG hS (hTS hz₀) hTS _ hFG
  have hn : ∀ᶠ z in 𝓝 z₀, z ∈ T := hT.mem_nhds hz₀
  exact (hn.filter_mono nhdsWithin_le_nhds).frequently

/-- Uniform absolute convergence on the full product gives analyticity in
all individual coordinates of the actual countable sum. -/
theorem separatelyAnalyticOn_tsum {ι β : Type*} [DecidableEq ι]
    {f : β → (ι → ℂ) → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hf : ∀ b, SeparatelyAnalyticOn (f b) S)
    {M : β → ℝ} (hM : Summable M)
    (hbound : ∀ b (x : ι → ℂ), (∀ i, x i ∈ S) → ‖f b x‖ ≤ M b) :
    SeparatelyAnalyticOn (fun x => ∑' b, f b x) S := by
  classical
  intro x hx i
  have hupdate (z : ℂ) (hz : z ∈ S) : ∀ j, Function.update x i z j ∈ S := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hz
    · simpa [Function.update_of_ne hj] using hx j
  have huni := tendstoUniformlyOn_tsum hM
    (fun b z hz => hbound b (Function.update x i z) (hupdate z hz))
  apply DifferentiableOn.analyticOnNhd _ hS
  apply huni.tendstoLocallyUniformlyOn.differentiableOn _ hS
  exact Filter.Eventually.of_forall fun s =>
    (s.analyticOnNhd_fun_sum (fun b _ => hf b x hx i)).differentiableOn

end InhomogeneousModels.GraphDuality
