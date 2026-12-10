module

public import InhomogeneousModels.LevelBirthGeneratorGibbs
public import InhomogeneousModels.LevelBirthReference

/-! The depth-one actual clock is the literal killed-row birth generator.
This supplies the base case of the §6.2 array induction without a
normalization or generator-identification assumption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels
namespace LevelBirthGenerator

private def onlySlot : Slot 1 := ⟨0,0⟩

private theorem onlySlot_eq (q : Slot 1) : q=onlySlot := by
  rcases q with ⟨n,i⟩
  have hn : n=0 := Subsingleton.elim _ _
  subst n
  have hi : i=0 := Fin.ext (by have := i.isLt; omega)
  subst i
  rfl

private theorem birthArray_one_top (x : Array 1) :
    (topRow (birthArray x onlySlot)).val = DetStructures.KM.rowJump (topRow x).val 0 := by
  have hp : pushedBy x.val onlySlot onlySlot := by
    refine ⟨le_rfl,by simp [onlySlot],?_⟩
    intro s _ _ _
    rw [onlySlot_eq s]
    simp
  funext i
  have hi : i=0 := Fin.ext (by have := i.isLt; omega)
  subst i
  simpa [topRow,birthArray,birthUpdate,lowerRight,onlySlot,DetStructures.KM.rowJump] using
    (show birthUpdate x.val onlySlot 0 0 = x.val 0 0+1 from by
      rw [birthUpdate,ite_eq_right (by simp [lowerRight,onlySlot])]
      exact ite_eq_left (by simpa only [onlySlot] using hp))

/-- Exact single-row actual clock generator, with no probability premise. -/
theorem generator_one (b : ℕ → Rates) (x y : Array 1) :
    LevelBirthArray.generator b x y = birthKilledGenerator (b 0) (topRow x) (topRow y) := by
  letI : Unique (Slot 1) := ⟨⟨onlySlot⟩,onlySlot_eq⟩
  have hd (q r : Array 1) : (delta q r : ℝ) = delta (topRow q).val (topRow r).val := by
    have he : (topRow q).val=(topRow r).val ↔ q=r :=
      ⟨fun h => topRow_injective_one (Subtype.ext h),fun h => congrArg (fun z => (topRow z).val) h⟩
    simp only [delta,he]
  have hs : StrictMono (DetStructures.KM.rowJump (topRow x).val (0:Fin 1)) := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  unfold LevelBirthArray.generator birthKilledGenerator
  rw [Fintype.sum_unique,Fin.sum_univ_one,ite_eq_left hs]
  change (b 0).atSite (x.val 0 0) * (delta (birthArray x onlySlot) y-delta x y) = _
  rw [hd,hd,birthArray_one_top]
  rfl

end LevelBirthGenerator
end InhomogeneousModels
