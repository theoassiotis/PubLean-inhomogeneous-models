module

public import InhomogeneousModels.ScalarContour
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

noncomputable section
namespace InhomogeneousModels

/-- The elementary analytic ingredients of the residue calculation. -/
structure RationalContourCalculus (C : Contour) : Prop where
  congr : ∀ {f g : ℂ → ℂ}, EqOn f g C.trace → C.integral f = C.integral g
  add : ∀ {f g : ℂ → ℂ}, ContinuousOn f C.trace → ContinuousOn g C.trace →
    C.integral (fun z => f z + g z) = C.integral f + C.integral g
  const_mul : ∀ (c : ℂ) (f : ℂ → ℂ),
    C.integral (fun z => c * f z) = c * C.integral f
  zero_primitive : ∀ {F f : ℂ → ℂ},
    (∀ z ∈ C.trace, HasDerivAt F (f z) z) → ContinuousOn f C.trace → C.integral f = 0
  simple_pole : ∀ b ∈ C.inside, C.integral (fun z => (z - b)⁻¹) = 1

/-- A rational function whose poles are supplied as a list, with multiplicity. -/
def inverseProduct (nodes : List ℂ) (z : ℂ) : ℂ :=
  (nodes.map (fun b => (z - b)⁻¹)).prod

@[simp] theorem inverseProduct_nil (z : ℂ) : inverseProduct [] z = 1 := rfl
@[simp] theorem inverseProduct_cons (b : ℂ) (nodes : List ℂ) (z : ℂ) :
    inverseProduct (b :: nodes) z = (z - b)⁻¹ * inverseProduct nodes z := rfl

theorem inverseProduct_append (xs ys : List ℂ) (z : ℂ) :
    inverseProduct (xs ++ ys) z = inverseProduct xs z * inverseProduct ys z := by
  simp [inverseProduct]

theorem inverseProduct_perm {xs ys : List ℂ} (h : xs.Perm ys) :
    inverseProduct xs = inverseProduct ys := by
  funext z
  exact (h.map _).prod_eq

theorem inverseProduct_continuousOn (C : Contour) (nodes : List ℂ)
    (h : ∀ b ∈ nodes, b ∉ C.trace) : ContinuousOn (inverseProduct nodes) C.trace := by
  induction nodes with
  | nil => change ContinuousOn (fun _ : ℂ => (1 : ℂ)) C.trace; exact (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℂ)) C.trace)
  | cons b bs ih =>
    exact (((continuousOn_id : ContinuousOn (fun z : ℂ => z) C.trace).sub (continuousOn_const : ContinuousOn (fun _ : ℂ => b) C.trace)).inv₀
      (fun z hz => sub_ne_zero.mpr (by intro he; apply h b (by simp); have he' : z = b := he; simpa only [← he'] using hz))).mul
      (ih (fun b hb => h b (by simp [hb])))

namespace RationalContourCalculus
variable {C : Contour} (H : RationalContourCalculus C)
include H

theorem integral_sub {f g : ℂ → ℂ} (hf : ContinuousOn f C.trace)
    (hg : ContinuousOn g C.trace) :
    C.integral (fun z => f z - g z) = C.integral f - C.integral g := by
  simpa [sub_eq_add_neg] using
    (H.add hf (hg.const_mul (-1))).trans (by rw [H.const_mul]; ring)

theorem integral_one : C.integral (fun _ => (1 : ℂ)) = 0 := by
  exact H.zero_primitive (fun z _ => hasDerivAt_id z) continuousOn_const

theorem integral_inverse_pow (b : ℂ) (hb : b ∉ C.trace) (n : ℕ) (hn : 2 ≤ n) :
    C.integral (fun z => (z - b)⁻¹ ^ n) = 0 := by
  have hn0 : ((n - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  apply H.zero_primitive (F := fun z => -((z - b)⁻¹ ^ (n - 1)) / (n - 1 : ℕ))
  · intro z hz
    have hz0 : z - b ≠ 0 := sub_ne_zero.mpr (by intro he; apply hb; have he' : z = b := he; simpa only [← he'] using hz)
    have hd := ((((hasDerivAt_id z).sub_const b).inv hz0).pow (n - 1)).neg.div_const
      ((n - 1 : ℕ) : ℂ)
    convert hd using 1
    · rfl
    · dsimp
      conv_lhs => rw [show n = (n - 1 - 1) + 2 by omega, pow_add, pow_two]
      field_simp
  · exact (((continuousOn_id : ContinuousOn (fun z : ℂ => z) C.trace).sub (continuousOn_const : ContinuousOn (fun _ : ℂ => b) C.trace)).inv₀
      (fun z hz => sub_ne_zero.mpr (by intro he; apply hb; have he' : z = b := he; simpa only [← he'] using hz))).pow n


/-- The residue at infinity of a product of inverse linear factors.  The
proof also handles coincident poles, by taking an explicit primitive. -/
theorem integral_inverseProduct (nodes : List ℂ)
    (hinside : ∀ b ∈ nodes, b ∈ C.inside) :
    C.integral (inverseProduct nodes) = if nodes.length = 1 then 1 else 0 := by
  classical
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | h n ih =>
    cases nodes with
    | nil =>
      change C.integral (fun _ => 1) = _
      simpa [← hn] using H.integral_one
    | cons a bs =>
      have ha : a ∈ C.inside := hinside a (by simp)
      cases bs with
      | nil =>
        have he : inverseProduct [a] = fun z => (z-a)⁻¹ := by funext z; simp
        rw [he]
        simpa [← hn] using H.simple_pole a ha
      | cons c cs =>
        have hnnot : n ≠ 1 := by simp only [List.length_cons] at hn; omega
        let bs := c :: cs
        have hbs : ∀ b ∈ bs, b ∈ C.inside := fun b hb => hinside b (by simp [bs] at hb ⊢; tauto)
        by_cases hall : ∀ b ∈ bs, b = a
        · have heq : inverseProduct (a :: bs) = fun z => (z - a)⁻¹ ^ (a :: bs).length := by
            funext z
            unfold inverseProduct
            convert List.prod_eq_pow_length ((a :: bs).map (fun b => (z-b)⁻¹)) ((z-a)⁻¹) (by
              intro x hx
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
              have hb' : b = a := by
                rcases List.mem_cons.mp hb with hb | hb
                · exact hb
                · exact hall b hb
              rw [hb']) using 1; simp
          rw [show a :: c :: cs = a :: bs from rfl, heq, H.integral_inverse_pow a ha.1 _ (by simp [bs])]
          simp [hnnot]
        · push Not at hall
          obtain ⟨b, hb, hba⟩ := hall
          let rest := bs.erase b
          have hp : bs.Perm (b :: rest) := List.perm_cons_erase hb
          have hrest : ∀ d ∈ rest, d ∈ C.inside := by
            intro d hd
            exact hbs d (hp.mem_iff.mpr (by simp [hd]))
          have hlen : (a :: rest).length < n := by
            have := hp.length_eq
            dsimp [bs] at this
            simp only [List.length_cons] at this hn ⊢
            omega
          have hlen' : (b :: rest).length < n := by simpa using hlen
          have hi₁ := ih _ hlen (a :: rest) (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd
            · exact ha
            · exact hrest d hd) rfl
          have hi₂ := ih _ hlen' (b :: rest) (fun d hd => by
            rcases List.mem_cons.mp hd with he | hd
            · subst d; exact hbs b hb
            · exact hrest d hd) rfl
          have hcont₁ := inverseProduct_continuousOn C (a :: rest) (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd
            · exact ha.1
            · exact (hrest d hd).1)
          have hcont₂ := inverseProduct_continuousOn C (b :: rest) (fun d hd => by
            rcases List.mem_cons.mp hd with he | hd
            · subst d; exact (hbs b hb).1
            · exact (hrest d hd).1)
          have heq : EqOn (inverseProduct (a :: bs))
              (fun z => (a - b)⁻¹ * (inverseProduct (a :: rest) z - inverseProduct (b :: rest) z)) C.trace := by
            intro z hz
            rw [inverseProduct_cons, inverseProduct_perm hp]
            simp only [inverseProduct_cons]
            have hza : z - a ≠ 0 := sub_ne_zero.mpr (by intro he; exact ha.1 (he ▸ hz))
            have hzb : z - b ≠ 0 := sub_ne_zero.mpr (by intro he; exact (hbs b hb).1 (he ▸ hz))
            have hab : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
            field_simp
            ring
          rw [show a :: c :: cs = a :: bs from rfl, H.congr heq, H.const_mul,
            H.integral_sub hcont₁ hcont₂, hi₁, hi₂]
          simp [hnnot]


/-- Multiplication by the coordinate removes one pole; the remaining residue
is nonzero only when there were exactly two poles. -/
theorem integral_id_mul_inverseProduct (nodes : List ℂ)
    (hinside : ∀ b ∈ nodes, b ∈ C.inside) (hlen : 2 ≤ nodes.length) :
    C.integral (fun z => z * inverseProduct nodes z) =
      if nodes.length = 2 then 1 else 0 := by
  cases nodes with
  | nil => simp at hlen
  | cons a bs =>
    have ha := hinside a (by simp)
    have hbs : ∀ b ∈ bs, b ∈ C.inside := fun b hb => hinside b (by simp [hb])
    have hcont := inverseProduct_continuousOn C (a :: bs) (fun b hb => (hinside b hb).1)
    have heq : EqOn (fun z => z * inverseProduct (a :: bs) z)
        (fun z => inverseProduct bs z + a * inverseProduct (a :: bs) z) C.trace := by
      intro z hz
      simp only [inverseProduct_cons]
      have hz0 : z - a ≠ 0 := sub_ne_zero.mpr (fun he => ha.1 (he ▸ hz))
      field_simp
      ring
    rw [H.congr heq, H.add (inverseProduct_continuousOn C bs (fun b hb => (hbs b hb).1))
      (hcont.const_mul a), H.const_mul, H.integral_inverseProduct bs hbs,
      H.integral_inverseProduct (a :: bs) hinside]
    have hn : (a :: bs).length ≠ 1 := by simp only [List.length_cons] at hlen ⊢; omega
    simp only [hn, ite_false, mul_zero, add_zero]
    have he : bs.length = 1 ↔ (a :: bs).length = 2 := by
      simp only [List.length_cons]; omega
    simp only [he]

theorem integral_affine_inverseProduct (nodes : List ℂ)
    (hinside : ∀ b ∈ nodes, b ∈ C.inside) (hlen : 2 ≤ nodes.length) (u v : ℂ) :
    C.integral (fun z => (u + v * z) * inverseProduct nodes z) =
      if nodes.length = 2 then v else 0 := by
  have hcont := inverseProduct_continuousOn C nodes (fun b hb => (hinside b hb).1)
  have heq : (fun z => (u + v * z) * inverseProduct nodes z) =
      (fun z => u * inverseProduct nodes z + v * (z * inverseProduct nodes z)) := by
    funext z; ring
  have hzc : ContinuousOn (fun z : ℂ => z * inverseProduct nodes z) C.trace := by
    exact continuousOn_id.mul hcont
  rw [heq, H.add (hcont.const_mul u) (hzc.const_mul v),
    H.const_mul, H.const_mul, H.integral_inverseProduct nodes hinside,
    H.integral_id_mul_inverseProduct nodes hinside hlen]
  have hn : nodes.length ≠ 1 := by omega
  simp only [hn, ite_false, mul_zero, zero_add]
  split_ifs <;> simp

end RationalContourCalculus

/-- The primitive and simple-residue calculus for a contour. -/
theorem Contour.rationalCalculus (C : Contour) : RationalContourCalculus C where
  congr := C.integral_congr
  add := C.integral_add
  const_mul := C.integral_const_mul
  zero_primitive := C.integral_eq_zero_of_hasDerivAt
  simple_pole := fun _ hb => Contour.integral_inv_sub_of_inside hb

/-- The finite poles may coincide: repeated-pole terms have explicit primitives. -/
theorem Contour.integral_inverseProduct (C : Contour) (nodes : List ℂ)
    (hinside : ∀ b ∈ nodes, b ∈ C.inside) :
    C.integral (inverseProduct nodes) = if nodes.length = 1 then 1 else 0 :=
  C.rationalCalculus.integral_inverseProduct nodes hinside

end InhomogeneousModels
