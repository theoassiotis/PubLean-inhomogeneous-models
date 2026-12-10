module

public import DetStructures.KarlinMcGregor.CauchyBinet
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Finset

                                                                                         
                                                                    
                                                                      
                                                          
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped Topology

open scoped BigOperators
namespace DetStructures.KM.CountableCauchyBinet

abbrev Ordered (N : ℕ) := {x : Fin N → ℕ // StrictMono x}

def liftIncreasing {N B : ℕ} (x : FiniteCauchyBinet.Increasing N B) : Ordered N :=
  ⟨fun i => (x.val i).val, Fin.val_strictMono.comp x.property⟩

theorem liftIncreasing_injective {N B : ℕ} :
    Function.Injective (@liftIncreasing N B) := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun (congrArg Subtype.val h) i

noncomputable def box (N B : ℕ) : Finset (Ordered N) :=
  Finset.univ.image (@liftIncreasing N B)

theorem mem_box {N B : ℕ} (x : Ordered N) :
    x ∈ box N B ↔ ∀ i, x.val i < B := by
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact fun i => (y.val i).isLt
  · intro hx
    let y : FiniteCauchyBinet.Increasing N B :=
      ⟨fun i => ⟨x.val i, hx i⟩, fun i j hij => x.property hij⟩
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, Subtype.ext (by rfl)⟩

theorem box_tendsto (N : ℕ) : Tendsto (box N) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro a b hab x hx
    exact (mem_box x).mpr fun i => ((mem_box x).mp hx i).trans_le hab
  · intro x
    refine ⟨(∑ i, x.val i) + 1, (mem_box x).mpr fun i => ?_⟩
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun i => x.val i)
      (fun j _ => Nat.zero_le (x.val j)) (Finset.mem_univ i)
    omega

theorem sum_box {N B : ℕ} (f : Ordered N → ℝ) :
    (∑ x ∈ box N B, f x) =
      ∑ y : FiniteCauchyBinet.Increasing N B, f (liftIncreasing y) := by
  exact Finset.sum_image (fun _ _ _ _ h => liftIncreasing_injective h)

/-- A nonnegative sum is determined by any cofinal finite exhaustion. -/
theorem hasSum_of_exhaustion {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (b : ℕ → Finset ι) (hb : Tendsto b atTop atTop) (a : ℝ)
    (ha : Tendsto (fun n => ∑ i ∈ b n, f i) atTop (𝓝 a)) : HasSum f a := by
  have hbound (u : Finset ι) : ∑ i ∈ u, f i ≤ a := by
    apply ge_of_tendsto ha
    filter_upwards [hb.eventually (eventually_ge_atTop u)] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => hf i)
  have hs := summable_of_sum_le hf hbound
  have he := tendsto_nhds_unique (hs.hasSum.comp hb) ha
  exact he ▸ hs.hasSum

/-- Countable Cauchy--Binet, with absolute convergence of the matrix entries
and nonnegativity only of the products of ordered minors. -/
theorem determinant_comp {N : ℕ} (A : Matrix (Fin N) ℕ ℝ)
    (B : Matrix ℕ (Fin N) ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    (hentry : ∀ i j, HasSum (fun k => A i k * B k j) (C i j))
    (hnonneg : ∀ x : Ordered N,
      0 ≤ (Matrix.of fun i j => A i (x.val j)).det *
        (Matrix.of fun i j => B (x.val i) j).det) :
    HasSum (fun x : Ordered N =>
      (Matrix.of fun i j => A i (x.val j)).det *
        (Matrix.of fun i j => B (x.val i) j).det) C.det := by
  let D : ℕ → Matrix (Fin N) (Fin N) ℝ :=
    fun n i j => ∑ k ∈ Finset.range n, A i k * B k j
  have hD : Tendsto D atTop (𝓝 C) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (hentry i j).tendsto_sum_nat
  have hdet : Tendsto (fun n => (D n).det) atTop (𝓝 C.det) :=
    (continuous_id.matrix_det.continuousAt).tendsto.comp hD
  apply hasSum_of_exhaustion _ hnonneg (box N) (box_tendsto N) C.det
  convert hdet using 1
  funext n
  rw [sum_box]
  have hcb := FiniteCauchyBinet.determinant_comp
    (Matrix.of fun (i : Fin N) (k : Fin n) => A i k.val)
    (Matrix.of fun (k : Fin n) (j : Fin N) => B k.val j)
  calc
    _ = (Matrix.of fun i j => ∑ k : Fin n, A i k.val * B k.val j).det := by
      simpa only [Matrix.of_apply, liftIncreasing] using hcb.symm
    _ = (D n).det := by
      congr 1
      ext i j
      exact Fin.sum_univ_eq_sum_range (fun k => A i k * B k j) n

end DetStructures.KM.CountableCauchyBinet
