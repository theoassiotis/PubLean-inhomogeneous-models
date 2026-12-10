module
public import DetStructures.Multilevel.FiniteArray.Geometry

/-! The actual Gibbs product factors into its last Doob link and lower-array fibre. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.Multilevel

theorem fibreMatrix_support (E : Environment) {N B : ℕ} (y : KM.Chamber N B)
    (a : ArrayBox N B) (h : arrayTop a ≠ y) : fibreMatrix E N B y a = 0 := by
  cases N with
  | zero => exact (h (Subsingleton.elim _ _)).elim
  | succ N =>
    apply arrayFibre_support
    intro he
    apply h
    apply KM.chamberEmbed_injective
    apply Subtype.ext
    rw [arrayTop_val, ← topChamber_val a.val a.property.1]
    exact congrArg Subtype.val he

theorem fibreMatrix_self_top (E : Environment) {N B : ℕ} (a : ArrayBox N B) :
    fibreMatrix E N B (arrayTop a) a =
      ∏ k ∈ Finset.range (N - 1), doobLink E (row a.val (k + 1)) (row a.val k) := by
  cases N with
  | zero =>
    have he : packed 0 = a.val := Subsingleton.elim _ _
    simp [fibreMatrix, fullFibre, delta, he]
  | succ N =>
    simp only [fibreMatrix, fullFibre, arrayFibre_eq, a.property.1, arrayTop_val,
      and_self, ite_true, Nat.add_sub_cancel]

def arrayPairProjection {N B : ℕ} (p : ArrayPair N B) : RowPair N B :=
  ⟨(arrayTop p.val.1, p.val.2), p.property⟩

theorem fibreMatrix_succ_factor (E : Environment) {N B : ℕ}
    (x : KM.Chamber (N + 1) B) (p : ArrayPair N B) :
    fibreMatrix E (N + 1) B x (arrayAssemble p) =
      FiniteDoob.fibreLinkMatrix E N B x (rowPairAsTwo (arrayPairProjection p)) *
        fibreMatrix E N B (arrayTop p.val.1) p.val.1 := by
  rw [FiniteDoob.fibreLinkMatrix_apply]
  have hu : FiniteDoob.upperChamber (rowPairAsTwo (arrayPairProjection p)) = p.val.2 := by
    apply Subtype.ext
    rfl
  rw [hu]
  by_cases hpx : p.val.2 = x
  · subst x
    simp only [ite_true]
    change arrayFibre E N (KM.chamberEmbed p.val.2)
      (stack p.val.1.val (KM.chamberEmbed p.val.2).val) = _
    rw [arrayFibre_eq]
    have ha := (arrayAssemble p).property.1
    change Admissible (stack p.val.1.val (KM.chamberEmbed p.val.2).val) at ha
    rw [ite_eq_left ⟨ha, top_stack _ _⟩, fibreMatrix_self_top]
    cases N with
    | zero =>
      have hl : lowerRow (rowPairAsTwo (arrayPairProjection p)).val = emptyChamber.val :=
        funext fun i => Fin.elim0 i
      simp only [Finset.range_zero, Finset.prod_empty, Nat.zero_sub, mul_one]
      rw [hl]
      exact (doobLink_empty E (KM.chamberEmbed p.val.2)).symm
    | succ N =>
      rw [Finset.prod_range_succ]
      have hp : (∏ k ∈ Finset.range N,
          doobLink E (row (stack p.val.1.val (KM.chamberEmbed p.val.2).val) (k + 1))
            (row (stack p.val.1.val (KM.chamberEmbed p.val.2).val) k)) =
          ∏ k ∈ Finset.range N, doobLink E (row p.val.1.val (k + 1)) (row p.val.1.val k) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [row_stack_of_lt _ _ (by omega), row_stack_of_lt _ _ (by omega)]
      rw [hp, row_stack_of_lt _ _ (Nat.lt_succ_self N)]
      change _ * doobLink E (top (stack _ _)) (top p.val.1.val) =
        doobLink E (KM.chamberEmbed p.val.2).val (KM.chamberEmbed (arrayTop p.val.1)).val * _
      rw [top_stack, arrayTop_val]
      simp only [Nat.add_sub_cancel]
      ring
  · have hxp : x ≠ p.val.2 := Ne.symm hpx
    rw [ite_eq_right hxp, zero_mul]
    apply fibreMatrix_support
    intro he
    apply hpx
    apply KM.chamberEmbed_injective
    apply Subtype.ext
    have hh := congrArg (fun y => (KM.chamberEmbed y).val) he
    simpa only [arrayTop_val, arrayAssemble, arrayStack, top_stack] using hh

end DetStructures.Multilevel
