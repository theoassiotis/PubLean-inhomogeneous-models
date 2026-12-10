module
public import KM.Graphical.NaturalSiegmundDuality
public import KM.Graphical.BilateralSiegmundDuality
public import KM.BilateralIntertwining

                                                                          
                                                                           
@[expose] public section
namespace KM.MainIntertwinings

theorem theorem11 : KM.Theorem11 := by
  intro R hA
  cases hL : R.lattice with
  | halfLine =>
    exact Graphical.NaturalSiegmundDuality.intertwinings R hA.1 hL (by simpa only [hL] using hA.2)
  | bilateral =>
    exact BilateralIntertwining.intertwinings R hA.1 hL (by simpa only [hL] using hA.2)
      (Graphical.BilateralSiegmundDuality.siegmund_duality R hA.1 hL (by simpa only [hL] using hA.2))

end KM.MainIntertwinings
