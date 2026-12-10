module

public import DetStructures.Intertwining.CauchyBinet

/-! Ordered countable Cauchy--Binet for integer intermediate sites.  Finite
signed boxes are exhausted in their natural order, so no enumeration changes
the signs of either minor.  The only analytic input is the actual entrywise
`HasSum`, and the only positivity input is that of the ordered minor products. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Filter
open scoped Topology BigOperators

namespace KM.IntegerCauchyBinet

abbrev IntOrdered (n : ℕ) := {z : Fin n → ℤ // StrictMono z}

/-- The increasing parametrization of the signed integer box `[-b,b]`. -/
def site (b : ℕ) (k : Fin (2 * b + 1)) : ℤ := (k.val : ℤ) - b

theorem site_strictMono (b : ℕ) : StrictMono (site b) := by
  intro i j hij
  dsimp [site]
  exact sub_lt_sub_right (by exact_mod_cast hij) _

def liftIncreasing {n b : ℕ}
    (z : DetStructures.KM.FiniteCauchyBinet.Increasing n (2 * b + 1)) :
    IntOrdered n := ⟨site b ∘ z.val, (site_strictMono b).comp z.property⟩

theorem liftIncreasing_injective {n b : ℕ} :
    Function.Injective (@liftIncreasing n b) := by
  intro z w h
  apply Subtype.ext
  funext i
  exact (site_strictMono b).injective (congrFun (congrArg Subtype.val h) i)

def sites (b : ℕ) : Finset ℤ := Finset.univ.image (site b)

theorem mem_sites {b : ℕ} (k : ℤ) :
    k ∈ sites b ↔ -(b : ℤ) ≤ k ∧ k ≤ b := by
  constructor
  · intro hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    have hj := j.isLt
    dsimp [site]
    constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    have hnonneg : 0 ≤ k + (b : ℤ) := by omega
    have hlt : (k + (b : ℤ)).toNat < 2 * b + 1 := by omega
    refine Finset.mem_image.mpr ⟨⟨(k + (b : ℤ)).toNat, hlt⟩, Finset.mem_univ _, ?_⟩
    dsimp [site]
    rw [Int.toNat_of_nonneg hnonneg]
    omega

theorem sites_tendsto : Tendsto sites atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro a b hab k hk
    apply (mem_sites k).mpr
    have := (mem_sites k).mp hk
    constructor <;> omega
  · intro k
    refine ⟨k.natAbs, (mem_sites k).mpr ?_⟩
    have h₁ : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
    have h₂ : -k ≤ (k.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -k))
    constructor <;> omega

def box (n b : ℕ) : Finset (IntOrdered n) :=
  Finset.univ.image (@liftIncreasing n b)

theorem mem_box {n b : ℕ} (z : IntOrdered n) :
    z ∈ box n b ↔ ∀ i, -(b : ℤ) ≤ z.val i ∧ z.val i ≤ b := by
  constructor
  · intro hz i
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_sites _).mp (Finset.mem_image.mpr ⟨w.val i, Finset.mem_univ _, rfl⟩)
  · intro hz
    let w : Fin n → Fin (2 * b + 1) := fun i =>
      ⟨(z.val i + (b : ℤ)).toNat, by have := hz i; omega⟩
    have hw (i : Fin n) : site b (w i) = z.val i := by
      have hi := hz i
      dsimp [site, w]
      omega
    have hmono : StrictMono w := by
      intro i j hij
      have h := z.property hij
      have hi := hw i
      have hj := hw j
      dsimp [site] at hi hj
      change (w i).val < (w j).val
      omega
    refine Finset.mem_image.mpr ⟨⟨w, hmono⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    funext i
    exact hw i

theorem box_tendsto (n : ℕ) : Tendsto (box n) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro a b hab z hz
    apply (mem_box z).mpr
    intro i
    have := (mem_box z).mp hz i
    constructor <;> omega
  · intro z
    refine ⟨∑ i, (z.val i).natAbs, (mem_box z).mpr fun i => ?_⟩
    have hi := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => (z.val j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₁ : z.val i ≤ ((z.val i).natAbs : ℤ) := Int.le_natAbs
    have h₂ : -z.val i ≤ ((z.val i).natAbs : ℤ) := by
      simpa using (Int.le_natAbs (a := -z.val i))
    constructor <;> omega

theorem sum_box {n b : ℕ} (f : IntOrdered n → ℝ) :
    (∑ z ∈ box n b, f z) =
      ∑ w : DetStructures.KM.FiniteCauchyBinet.Increasing n (2 * b + 1),
        f (liftIncreasing w) := by
  exact Finset.sum_image (fun _ _ _ _ h => liftIncreasing_injective h)

/-- Cauchy--Binet over all increasing integer tuples, including size zero. -/
theorem determinant_comp {n : ℕ} (A : Matrix (Fin n) ℤ ℝ)
    (B : Matrix ℤ (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hentry : ∀ i j, HasSum (fun k => A i k * B k j) (C i j))
    (hnonneg : ∀ z : IntOrdered n,
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det) :
    HasSum (fun z : IntOrdered n =>
      (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det) C.det := by
  let D : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun b i j => ∑ k ∈ sites b, A i k * B k j
  have hD : Tendsto D atTop (𝓝 C) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (hentry i j).comp sites_tendsto
  have hdet : Tendsto (fun b => (D b).det) atTop (𝓝 C.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hD
  apply DetStructures.KM.CountableCauchyBinet.hasSum_of_exhaustion _ hnonneg
    (box n) (box_tendsto n) C.det
  convert hdet using 1
  funext b
  rw [sum_box]
  have hcb := DetStructures.KM.FiniteCauchyBinet.determinant_comp
    (Matrix.of fun (i : Fin n) (k : Fin (2 * b + 1)) => A i (site b k))
    (Matrix.of fun (k : Fin (2 * b + 1)) (j : Fin n) => B (site b k) j)
  calc
    _ = (Matrix.of fun i j => ∑ k : Fin (2 * b + 1),
        A i (site b k) * B (site b k) j).det := by
      simpa only [Matrix.of_apply, liftIncreasing, Function.comp_apply] using hcb.symm
    _ = (D b).det := by
      congr 1
      ext i j
      change (∑ k : Fin (2 * b + 1), A i (site b k) * B (site b k) j) =
        ∑ k ∈ Finset.univ.image (site b), A i k * B k j
      rw [Finset.sum_image (fun _ _ _ _ h => (site_strictMono b).injective h)]

end KM.IntegerCauchyBinet
