module

public import DetStructures.BirthContour
public import DetStructures.BirthDuality
public import DetStructures.Uniformization.Semigroup
public import DetStructures.Harmonic

                                                                                
                                                                             
public section
namespace DetStructures

                                                                               
                                                                            
theorem birthFoundation : BirthFoundationTarget := by
  intro E
  exact ⟨birth_stochasticSemigroup E,
    fun t ht x y => birth_contour E t ht x y,
    fun t ht x y => birth_duality E t ht x y⟩

end DetStructures
