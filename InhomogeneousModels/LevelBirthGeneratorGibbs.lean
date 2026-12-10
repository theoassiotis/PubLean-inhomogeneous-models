module

public import InhomogeneousModels.LevelBirthArray
public import InhomogeneousModels.LevelDiscreteGibbs
public import DetStructures.Multilevel.StackDynamics.Generator

/-! arXiv:2310.18055v2, §6.2, the infinitesimal form of the
adjacent-row intertwining (95) and the ensuing induction over array levels.
`generator_snoc` checks the literal clock geometry. The final theorem keeps
the model-specific adjacent-row gauge identity explicit as `hlink`.
Every countable rearrangement is justified by absolute summability; no
positivity of a candidate row generator is used. -/

@[expose] public section
open scoped BigOperators Topology
open Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels
namespace LevelBirthGenerator

/-- Deterministic transport of the top row by a lower row update. -/
def upperTransport {n : ℕ} (x x' : W n) (y y' : W (n+1)) : ℝ :=
  delta (DetStructures.Multilevel.liftUpper x.val x'.val y.val) y'.val

/-- Actual clocks on the newly adjoined top row, with its own rate field. -/
def upperClock (b : Rates) {n : ℕ} (x : W n) (y y' : W (n+1)) : ℝ :=
  ∑ j : Fin (n+1), b.atSite (y.val j) *
    ((delta (DetStructures.TwoDynamics.upperBirth (x.val,y.val) j).2 y'.val : ℝ) - delta y.val y'.val)

/-- Local tilted pair generator with a generic real lower-row generator.
The upper clocks and deterministic push transport are literal. -/
def localTiltedPairGenerator {n : ℕ} (Q : W n → W n → ℝ) (b : Rates)
    (x x' : W n) (y y' : W (n+1)) : ℝ :=
  Q x x' * upperTransport x x' y y' + if x=x' then upperClock b x y y' else 0

private def squareGenerator (b : ℕ → Rates) {N : ℕ}
    (x y : DetStructures.State N) : ℝ :=
  ∑ q : Fin N × Fin N, LevelBirthArray.clockRate b x q *
    (DetStructures.delta (DetStructures.jump x q.1 q.2) y-DetStructures.delta x y)

private theorem generator_eq_square (b : ℕ → Rates) {N : ℕ} (x y : Array N) :
    LevelBirthArray.generator b x y = squareGenerator b (toDetState x.val) (toDetState y.val) := by
  have hd : DetStructures.delta (toDetState x.val) (toDetState y.val) = (delta x y : ℝ) := by
    simp only [DetStructures.delta,delta,Subtype.ext_iff,toDetState_injective.eq_iff]
  unfold squareGenerator
  rw [← LevelBirthArray.squareStep_generator b N _ (LevelBirthArray.clock_pos b N).ne',hd,
    ← LevelBirthArray.holding_eq_squareStep,LevelBirthArray.holding_generator]

private theorem clockRate_stack_lower (b : ℕ → Rates) {N : ℕ}
    (a : DetStructures.State N) (x : DetStructures.Row (N+1)) (r i : Fin N) :
    LevelBirthArray.clockRate b (DetStructures.stack a x) (r.castSucc,i.castSucc) =
      LevelBirthArray.clockRate b a (r,i) := by
  simp only [LevelBirthArray.clockRate,Fin.le_def,Fin.val_castSucc,DetStructures.stack,r.isLt,i.isLt,
    dite_eq_left]

private theorem clockRate_stack_padding (b : ℕ → Rates) {N : ℕ}
    (a : DetStructures.State N) (x : DetStructures.Row (N+1)) (r : Fin N) :
    LevelBirthArray.clockRate b (DetStructures.stack a x) (r.castSucc,Fin.last N) = 0 := by
  have h : ¬(Fin.last N ≤ r.castSucc) := by change ¬ N ≤ r.val; omega
  simp only [LevelBirthArray.clockRate,ite_eq_right h]

private theorem clockRate_stack_upper (b : ℕ → Rates) {N : ℕ}
    (a : DetStructures.State N) (x : DetStructures.Row (N+1)) (j : Fin (N+1)) :
    LevelBirthArray.clockRate b (DetStructures.stack a x) (Fin.last N,j) = (b N).atSite (x j) := by
  have hj : j ≤ Fin.last N := Fin.le_last j
  simp [LevelBirthArray.clockRate,DetStructures.stack,hj]

                                                                         
                                                                               
private theorem squareGenerator_stack (b : ℕ → Rates) {N : ℕ}
    (a c : DetStructures.State N) (x z : DetStructures.Row (N+1))
    (ha : DetStructures.Admissible a) (hx : StrictMono x)
    (hint : DetStructures.Interlaces (DetStructures.lastRow a) x) :
    squareGenerator b (DetStructures.stack a x) (DetStructures.stack c z) =
      squareGenerator b a c * DetStructures.delta
        (DetStructures.Multilevel.liftUpper (DetStructures.lastRow a) (DetStructures.lastRow c) x) z +
      DetStructures.delta a c * ∑ j : Fin (N+1), (b N).atSite (x j) *
        (DetStructures.delta (DetStructures.TwoDynamics.upperBirth (DetStructures.lastRow a,x) j).2 z -
          DetStructures.delta x z) := by
  unfold squareGenerator
  rw [Fintype.sum_prod_type,Fin.sum_univ_castSucc]
  have hlower : (∑ r : Fin N, ∑ i : Fin (N+1),
      LevelBirthArray.clockRate b (DetStructures.stack a x) (r.castSucc,i) *
      (DetStructures.delta (DetStructures.jump (DetStructures.stack a x) r.castSucc i) (DetStructures.stack c z)-
        DetStructures.delta (DetStructures.stack a x) (DetStructures.stack c z))) =
      (∑ q : Fin N × Fin N, LevelBirthArray.clockRate b a q *
        (DetStructures.delta (DetStructures.jump a q.1 q.2) c-DetStructures.delta a c)) *
        DetStructures.delta (DetStructures.Multilevel.liftUpper
          (DetStructures.lastRow a) (DetStructures.lastRow c) x) z := by
    simp_rw [Fin.sum_univ_castSucc]
    simp only [clockRate_stack_padding,zero_mul,add_zero,clockRate_stack_lower,
      DetStructures.Multilevel.lower_clock_delta a c x z ha hx hint]
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hlower]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [clockRate_stack_upper,DetStructures.Multilevel.jump_stack_upper a x ha hx hint,
    DetStructures.Multilevel.delta_stack,DetStructures.Multilevel.delta_stack]
  ring

private theorem toDetState_arraySnoc {n : ℕ} (q : Array (n+1)) (y : W (n+2))
    (hy : Interlaces (topRow q).val y.val) :
    toDetState (arraySnoc q y hy).val = DetStructures.stack (toDetState q.val) y.val := by
  have h := DetStructures.stack_project_top (toDetState (arraySnoc q y hy).val)
    (toDetState_admissible (arraySnoc q y hy).property)
  rw [← MixedPackedLaw.toDetState_arrayPrefix,arrayPrefix_arraySnoc,toDetState_top,topRow_arraySnoc] at h
  exact h.symm

/-- Exact reduction of the actual whole-array generator to the lower
array generator with deterministic top transport, plus actual top clocks. -/
theorem generator_snoc (b : ℕ → Rates) {n : ℕ} (q z : Array (n+1)) (y y' : W (n+2))
    (hy : Interlaces (topRow q).val y.val) (hy' : Interlaces (topRow z).val y'.val) :
    LevelBirthArray.generator b (arraySnoc q y hy) (arraySnoc z y' hy') =
      LevelBirthArray.generator b q z * upperTransport (topRow q) (topRow z) y y' +
        (if q=z then upperClock (b (n+1)) (topRow q) y y' else 0) := by
  rw [generator_eq_square,toDetState_arraySnoc,toDetState_arraySnoc]
  have htq : DetStructures.lastRow (toDetState q.val) = (topRow q).val := toDetState_top q
  have htz : DetStructures.lastRow (toDetState z.val) = (topRow z).val := toDetState_top z
  rw [squareGenerator_stack b _ _ _ _ (toDetState_admissible q.property) y.property (by rw [htq]; exact hy),
    ← generator_eq_square,htq,htz]
  have hd : DetStructures.delta (toDetState q.val) (toDetState z.val) = (delta q z : ℝ) := by
    simp only [DetStructures.delta,delta,Subtype.ext_iff,toDetState_injective.eq_iff]
  rw [hd]
  unfold upperTransport upperClock
  by_cases hq : q=z <;> by_cases hyy : y.val=y'.val <;>
    simp [delta,DetStructures.delta,hq,hyy]

/-- Uniform absolute generator bound supplied by the actual normalized
one-attempt law; it requires no sign condition on a candidate row generator. -/
theorem generator_abs_le_clock (b : ℕ → Rates) {N : ℕ} (q z : Array N) :
    |LevelBirthArray.generator b q z| ≤ LevelBirthArray.clock b N := by
  have hp := LevelBirthArray.holding_countingProbability b q
  have hnonneg := hp.1 z
  have hle := DetStructures.countingProbability_le_one hp z
  have hd : |LevelBirthArray.holding b q z-delta q z| ≤ 1 := by
    by_cases hq : q=z
    · simp only [delta,ite_eq_left hq]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · simp only [delta,ite_eq_right hq,sub_zero,abs_of_nonneg hnonneg]
      exact hle
  rw [← LevelBirthArray.holding_generator,abs_mul,abs_of_pos (LevelBirthArray.clock_pos b N)]
  exact (mul_le_mul_of_nonneg_left hd (LevelBirthArray.clock_pos b N).le).trans_eq (mul_one _)

/-- Fixed-top Gibbs intertwining for the literal level-dependent birth
array generator, from the adjacent-row identity (95). The candidate row
generators are arbitrary real functions; no positivity is assumed. -/
theorem level_birth_generator_gibbs_hasSum (a : Rates) (b : ℕ → Rates)
    (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k)
    (U : (n : ℕ) → W n → W n → ℝ)
    (hbase : ∀ x y : Array 1, LevelBirthArray.generator b x y = U 1 (topRow x) (topRow y))
    (hlink : ∀ (n : ℕ) (y y' : W (n+1+1)) (x' : W (n+1)),
      Interlaces x'.val y'.val → HasSum (fun x : W (n+1) => levelGibbsLink a (fun i => u i.val) y x *
        localTiltedPairGenerator (U (n+1)) (b (n+1)) x x' y y')
        (U (n+1+1) y y' * levelGibbsLink a (fun i => u i.val) y' x'))
    {n : ℕ} (y : W (n+1)) (z : Array (n+1)) :
    HasSum (fun q => levelGibbsFibre a (fun i => u i.val) y q * LevelBirthArray.generator b q z)
      (U (n+1) y (topRow z) * levelGibbsFibre a (fun i => u i.val) (topRow z) z) := by
  induction n with
  | zero =>
    simp only [levelGibbsFibre_one]
    have h₁ (q : Array 1) : delta (oneRowArray y) q * LevelBirthArray.generator b q z =
        if q = oneRowArray y then LevelBirthArray.generator b (oneRowArray y) z else 0 := by
      by_cases hq : q = oneRowArray y
      · subst q; simp [delta]
      · simp [delta,hq,Ne.symm hq]
    simp_rw [h₁,delta,ite_eq_left (topRow_injective_one (topRow_oneRowArray (topRow z)))]
    rw [mul_one,← topRow_oneRowArray y,← hbase]
    exact hasSum_ite_eq _ _
  | succ n ih =>
    let z₀ := arrayPrefix z
    let y' := topRow z
    let x' := topRow z₀
    let F := levelGibbsFibre a (fun i => u i.val) x' z₀
    let f (q : Array (n+1+1)) := levelGibbsFibre a (fun i => u i.val) y q * LevelBirthArray.generator b q z
    let g (q : Array (n+1)) := levelGibbsLink a (fun i => u i.val) y (topRow q) *
      (levelGibbsFibre a (fun i => u i.val) (topRow q) q * LevelBirthArray.generator b q z₀ *
        upperTransport (topRow q) x' y y' +
       levelGibbsFibre a (fun i => u i.val) (topRow q) q *
        (if q=z₀ then upperClock (b (n+1)) (topRow q) y y' else 0))
    let e := arrayTopFibreEquiv y
    have hf : Summable f := by
      apply Summable.of_norm_bounded
        ((levelGibbsFibre_hasSum_one a (fun i => hu i.val) y).summable.mul_right
          (LevelBirthArray.clock b (n+1+1)))
      intro q
      simp only [f,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (levelGibbsFibre_nonneg a (fun i => hu i.val) y q)]
      exact mul_le_mul_of_nonneg_left (generator_abs_le_clock b q z)
        (levelGibbsFibre_nonneg a (fun i => hu i.val) y q)
    have hfg (q : {q : Array (n+1) // Interlaces (topRow q).val y.val}) : f (e q).val = g q.val := by
      change f (arraySnoc q.val y q.property) = _
      have htop := topRow_arraySnoc q.val y q.property
      have hG : levelGibbsFibre a (fun i => u i.val) y (arraySnoc q.val y q.property) =
          levelGibbsLink a (fun i => u i.val) y (topRow q.val) *
            levelGibbsFibre a (fun i => u i.val) (topRow q.val) q.val := by
        calc
          _ = levelGibbsFibre a (fun i => u i.val) (topRow (arraySnoc q.val y q.property))
              (arraySnoc q.val y q.property) := congrArg (fun v =>
                levelGibbsFibre a (fun i => u i.val) v (arraySnoc q.val y q.property)) htop.symm
          _ = _ := by
            rw [levelGibbsFibre_succ,arrayPrefix_arraySnoc,htop]
            simp only [Function.comp_def,Fin.val_castSucc]
      have hz : z = arraySnoc z₀ y' (topRow_arrayPrefix_interlaces z) := (arraySnoc_prefix_topRow z).symm
      change levelGibbsFibre a (fun i => u i.val) y (arraySnoc q.val y q.property) * _ = _
      rw [hG,hz,generator_snoc]
      dsimp [g]
      ring
    have hfzero (q : Array (n+1+1)) (hq : topRow q ≠ y) : f q = 0 := by
      simp [f,levelGibbsFibre_support a (fun i => u i.val) y q hq]
    have hgzero (q : Array (n+1)) (hq : ¬ Interlaces (topRow q).val y.val) : g q = 0 := by
      simp [g,levelGibbsLink_support a (fun i => u i.val) y (topRow q) hq]
    have hsums : (∑' q : Array (n+1+1), f q) = ∑' q : Array (n+1), g q := by
      rw [← tsum_subtype_eq_of_support_subset (s := {q | topRow q = y})
        (fun q hq => by by_contra hn; exact hq (hfzero q hn))]
      change (∑' q : {q : Array (n+1+1) // topRow q = y}, f q.val) = _
      rw [← e.tsum_eq (fun q => f q.val)]
      simp only [hfg]
      exact tsum_subtype_eq_of_support_subset (s := {q | Interlaces (topRow q).val y.val})
        (fun q hq => by by_contra hn; exact hq (hgzero q hn))
    have hgs : Summable g := by
      let inc (q : {q : Array (n+1+1) // topRow q = y}) := q.val
      have hinjective : Function.Injective inc := fun _ _ h => Subtype.ext h
      have hfibre := hf.comp_injective hinjective
      have hgsub := (e.summable_iff.mpr hfibre).congr hfg
      let coe (q : {q : Array (n+1) // Interlaces (topRow q).val y.val}) := q.val
      have hi : Function.Injective coe := Subtype.val_injective
      exact ((hi.hasSum_iff (f := g) (fun q hq => hgzero q (fun h => hq ⟨⟨q,h⟩,rfl⟩))).mp
        hgsub.hasSum).summable
    have heach (x : W (n+1)) :
        (∑' q : {q : Array (n+1) // topRow q = x}, g q.val) =
          (levelGibbsLink a (fun i => u i.val) y x *
            localTiltedPairGenerator (U (n+1)) (b (n+1)) x x' y y') * F := by
      let A := levelGibbsLink a (fun i => u i.val) y x
      let T := upperTransport x x' y y'
      let C := upperClock (b (n+1)) x y y'
      have hsub : Function.support (fun q : Array (n+1) =>
          levelGibbsFibre a (fun i => u i.val) x q * LevelBirthArray.generator b q z₀) ⊆
            {q | topRow q=x} := by
        intro q hq
        by_contra hn
        apply hq
        change levelGibbsFibre a (fun i => u i.val) x q * LevelBirthArray.generator b q z₀ = 0
        rw [levelGibbsFibre_support a (fun i => u i.val) x q hn,zero_mul]
      have hl : HasSum (fun q : {q : Array (n+1) // topRow q=x} =>
          levelGibbsFibre a (fun i => u i.val) x q.val * LevelBirthArray.generator b q.val z₀)
            (U _ x x' * F) := by
        exact ((ih x z₀).summable.comp_injective Subtype.val_injective).hasSum_iff.mpr
          ((tsum_subtype_eq_of_support_subset hsub).trans (ih x z₀).tsum_eq)
      have hc : HasSum (fun q : {q : Array (n+1) // topRow q=x} =>
          levelGibbsFibre a (fun i => u i.val) x q.val * (if q.val=z₀ then C else 0))
            (if x=x' then F*C else 0) := by
        by_cases hx : x=x'
        · subst x
          let q₀ : {q : Array (n+1) // topRow q=x'} := ⟨z₀,rfl⟩
          have heq (q : {q : Array (n+1) // topRow q=x'}) :
              levelGibbsFibre a (fun i => u i.val) x' q.val * (if q.val=z₀ then C else 0) =
                if q=q₀ then F*C else 0 := by
            by_cases hq : q=q₀
            · subst q; simp [q₀,F]
            · have hn : q.val ≠ z₀ := fun h => hq (Subtype.ext h)
              simp [hn,hq]
          simp_rw [heq]
          simpa only [ite_true] using (hasSum_ite_eq q₀ (F*C))
        · have heq (q : {q : Array (n+1) // topRow q=x}) : q.val ≠ z₀ := by
            intro h
            apply hx
            exact q.property.symm.trans (congrArg topRow h)
          simp only [ite_eq_right hx]
          simpa only [ite_eq_right (heq _),mul_zero] using
            (hasSum_zero : HasSum (fun _ : {q : Array (n+1) // topRow q=x} => (0:ℝ)) 0)
      have hfun (q : {q : Array (n+1) // topRow q=x}) : g q.val =
          A * ((levelGibbsFibre a (fun i => u i.val) x q.val * LevelBirthArray.generator b q.val z₀)*T +
            levelGibbsFibre a (fun i => u i.val) x q.val * (if q.val=z₀ then C else 0)) := by
        dsimp [g,A,T,C]
        rw [q.property]
      simp_rw [hfun]
      rw [((hl.mul_right T).add hc).mul_left A |>.tsum_eq]
      dsimp [A,T,C,localTiltedPairGenerator]
      by_cases hx : x=x' <;> simp [hx] <;> ring
    have hgroup : (∑' q : Array (n+1), g q) =
        ∑' x : W (n+1), (levelGibbsLink a (fun i => u i.val) y x *
          localTiltedPairGenerator (U (n+1)) (b (n+1)) x x' y y') * F := by
      let split := Equiv.sigmaFiberEquiv (@topRow n)
      rw [← split.tsum_eq g]
      exact (split.summable_iff.mpr hgs).tsum_sigma.trans (tsum_congr heach)
    apply hf.hasSum_iff.mpr
    rw [hsums,hgroup,tsum_mul_right,(hlink n y y' x' (topRow_arrayPrefix_interlaces z)).tsum_eq,levelGibbsFibre_succ]
    simp only [Function.comp_def,Fin.val_castSucc]
    dsimp [F,x',z₀,y']
    ring

end LevelBirthGenerator
end InhomogeneousModels
