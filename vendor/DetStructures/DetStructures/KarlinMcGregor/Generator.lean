module
public import DetStructures.KarlinMcGregor.Scan
public import DetStructures.KarlinMcGregor.MinorSemigroup
                                                                              
                                                                               
                                                                          
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.KM
abbrev Chamber (N B : ℕ) := MinorSemigroup.Chamber N B

def natConfig {N B : ℕ} (x : Chamber N B) : Row N := fun i => (x.val i).val

theorem rowJump_monotone {N : ℕ} (x : Row N) (hx : StrictMono x) (k : Fin N) :
    Monotone (rowJump x k) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · have h := hx hij
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp_all [rowJump] <;> omega
  · exact le_rfl

/-- Weakly ordered repeated rows have zero determinant, so this also covers
the immediate collision produced by a single birth. -/
theorem det_delta_monotone {N : ℕ} (x y : Row N) (hx : Monotone x) (hy : StrictMono y) :
    (Matrix.of fun i j => delta (x i) (y j)).det = delta x y := by
  by_cases hs : StrictMono x
  · convert! DetStructures.KM.det_delta x y hs hy using 1
    · congr 1
      ext i j
      by_cases he : x i = y j <;> simp [delta, he]
    · by_cases he : x = y <;> simp [delta, he]
  · have hn : ¬ Function.Injective x := fun hi => hs (hx.strictMono_of_injective hi)
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i, j, he, hij⟩ := hn
    rw [Matrix.det_zero_of_row_eq hij (by funext k; simp [he])]
    have hxy : x ≠ y := by rintro rfl; exact hs hy
    simp [delta, hxy]

theorem scan_generator (E : Environment) {N : ℕ} (x y : Row N) :
    (jointClock E N : ℝ) * (scanStep E x y - delta x y) =
      ∑ i, E.rate (x i) * (delta (rowJump x i) y - delta x y) := by
  have hc : (E.upper + 1) ≠ 0 := ne_of_gt (by linarith [E.upper_pos])
  have hN : (N + 1 : ℝ) ≠ 0 := by positivity
  have hi (i : Fin N) :
      (1 - E.rate (x i) * (E.upper + 1)⁻¹) * delta x y +
        E.rate (x i) * (E.upper + 1)⁻¹ * delta (rowJump x i) y =
      delta x y + E.rate (x i) * (delta (rowJump x i) y - delta x y) / (E.upper + 1) := by ring
  simp only [scanStep, hi, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  change ((N + 1 : ℕ) : ℝ) * (E.upper + 1) * _ = _
  push_cast
  field_simp
  ring

def generatorMatrix (E : Environment) (B : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  (E.upper + 1) • (birthStepMatrix E B - 1)

theorem generatorMatrix_delta (E : Environment) (B : ℕ) (i j : Fin B) :
    generatorMatrix E B i j = E.rate i.val *
      (delta (i.val + 1) j.val - delta i.val j.val) := by
  change (E.upper + 1) * (birthStep E i.val j.val - (if i = j then 1 else 0)) = _
  have hd : (if i = j then (1 : ℝ) else 0) = delta i.val j.val := by
    simp only [delta, Fin.val_injective.eq_iff]
  rw [hd, birth_generator_eq]

noncomputable def chamberStep (E : Environment) (N B : ℕ) :
    Matrix (Chamber N B) (Chamber N B) ℝ :=
  fun x y => scanStep E (natConfig x) (natConfig y)

noncomputable def chamberGenerator (E : Environment) (N B : ℕ) :
    Matrix (Chamber N B) (Chamber N B) ℝ :=
  (jointClock E N : ℝ) • (chamberStep E N B - 1)

/-- The infinitesimal generator of the determinant semigroup is independently
the chamber restriction of the sequential birth generator. -/
theorem liftGenerator_eq_chamber (E : Environment) (N B : ℕ) :
    MinorSemigroup.liftGenerator N (generatorMatrix E B) = chamberGenerator E N B := by
  ext x y
  let a := natConfig x
  let b := natConfig y
  have ha : StrictMono a := x.property
  have hb : StrictMono b := y.property
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j => delta (a k) (b j)
  have hbase : (1 : Matrix (Fin B) (Fin B) ℝ).submatrix x.val y.val = D := by
    ext k j
    simp [D, a, b, natConfig, delta, Matrix.one_apply, Fin.ext_iff]
  have hrow (i : Fin N) : (fun j => generatorMatrix E B (x.val i) (y.val j)) =
      E.rate (a i) • (fun j => delta (a i + 1) (b j)) + (-E.rate (a i)) • D i := by
    funext j
    rw [generatorMatrix_delta]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, Matrix.of_apply, a, b, natConfig]
    ring
  have hup (i : Fin N) : D.updateRow i (fun j => delta (a i + 1) (b j)) =
      Matrix.of (fun k j => delta (rowJump a i k) (b j)) := by
    ext k j
    by_cases hk : k = i <;> simp [Matrix.updateRow, Function.update_apply, rowJump, hk, D]
  have heq : a = b ↔ x = y := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      exact Fin.ext (congrFun h i)
    · rintro rfl
      rfl
  change (∑ i, Matrix.det (Function.update _ i _)) = _
  simp only [hbase, hrow]
  change (∑ i, (D.updateRow i _).det) = _
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    hup, det_delta_monotone _ _ (rowJump_monotone a ha _) hb]
  have hD : D.det = delta a b := det_delta_monotone a b ha.monotone hb
  rw [hD]
  simp only [chamberGenerator, chamberStep, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hd : (if x = y then (1 : ℝ) else 0) = delta a b := by simp only [delta, heq]
  change (∑ i, (E.rate (a i) * delta (rowJump a i) b + -E.rate (a i) * delta a b)) =
    (jointClock E N : ℝ) * (scanStep E a b - (if x = y then 1 else 0))
  rw [hd, scan_generator]
  apply Finset.sum_congr rfl
  intro i _
  ring


end DetStructures.KM
