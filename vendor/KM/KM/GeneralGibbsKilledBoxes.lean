module

public import KM.GeneralGibbsSourceBounds
public import KM.FiniteBoxComparison
public import KM.CountableKernelExhaustion
public import DetStructures.Path.Survival

/-! The minimal transition candidate for the level-dependent array uses
finite boxes with killing on exit. The boxes are coupled to actual clock
paths before exit, without imposing any global rate bound. -/

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

def boxSafe (B : ℕ) (a : LegalState L A d) : Prop :=
  ∀ l i, a.val l i ∈ Icc (-(B : ℤ)) (B : ℤ)

abbrev BoxState (L : Lattice) (A : Layout) (d B : ℕ) :=
  {a : LegalState L A d // boxSafe B a}

instance boxState_finite (L : Lattice) (A : Layout) (d B : ℕ) :
    Finite (BoxState L A d B) := by
  let : Finite ↥(Icc (-(B : ℤ)) (B : ℤ)) := finite_Icc _ _
  let f (a : BoxState L A d B) (l i : Fin d) : ↥(Icc (-(B : ℤ)) (B : ℤ)) :=
    ⟨a.val.val l i, a.prop l i⟩
  exact Finite.of_injective f (fun a b h =>
    Subtype.ext (Subtype.ext (funext fun l => funext fun i =>
      congrArg Subtype.val (congrFun (congrFun h l) i))))

instance boxState_fintype (L : Lattice) (A : Layout) (d B : ℕ) :
    Fintype (BoxState L A d B) := Fintype.ofFinite _

def finiteBoxGenerator (L : Lattice) (A : Layout) (R : Fin d → Rates) (B : ℕ) :
    Matrix (BoxState L A d B) (BoxState L A d B) ℝ :=
  fun a b => clockGenerator L A R a.val.val b.val.val

/-- The finite generator retains the full outgoing diagonal, so an exit
is killed even when the destination is no longer a state in the box. -/
def finiteKilledMass (R : Fin d → Rates) (B : ℕ) (t : ℝ) (a b : LegalState L A d) : ℝ≥0∞ :=
  if ha : boxSafe B a then
    if hb : boxSafe B b then
      ENNReal.ofReal (NormedSpace.exp (t • finiteBoxGenerator L A R B) ⟨a,ha⟩ ⟨b,hb⟩)
    else 0
  else 0

def minimalMass (R : Fin d → Rates) (t : ℝ) (a b : LegalState L A d) : ℝ≥0∞ :=
  ⨆ B : ℕ, finiteKilledMass R B t a b

def truncateRates (R : Rates) (B : ℕ) : Rates where
  lattice := R.lattice
  birth x := if x ∈ Icc (-(B : ℤ)) (B : ℤ) then R.birth x else 0
  death x := if x ∈ Icc (-(B : ℤ)) (B : ℤ) then R.death x else 0

def boxSiteBound (R : Fin d → Rates) (B : ℕ) : ℝ :=
  1 + ∑ l : Fin d, ∑ x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (|(R l).birth x| + |(R l).death x|)

theorem boxSiteBound_pos (R : Fin d → Rates) (B : ℕ) : 0 < boxSiteBound R B := by
  unfold boxSiteBound
  positivity

/-- Keep all site rates in the box and bound the rates of the auxiliary
global clock. The original rates outside the box need no bound. -/
def boxEnvironment (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l)) (B : ℕ) :
    BoundedArrayRates L A d :=
  BoundedArrayRates.ofSiteBound (fun l => truncateRates (R l) B)
    (fun l x hx => by
      simp only [truncateRates]
      split_ifs with h
      · exact hR l x hx
      · exact ⟨le_rfl, le_rfl⟩)
    (boxSiteBound R B) (boxSiteBound_pos R B) (fun l x _ => by
      simp only [truncateRates]
      split_ifs with h
      · have hx : x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by simpa using h
        have he : |(R l).birth x| + |(R l).death x| ≤ boxSiteBound R B := by
          apply le_trans (Finset.single_le_sum (f := fun x => |(R l).birth x| + |(R l).death x|)
            (fun _ _ => by positivity) hx)
          have hsum : (∑ x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            (|(R l).birth x| + |(R l).death x|)) ≤
            ∑ j : Fin d, ∑ x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
              (|(R j).birth x| + |(R j).death x|) :=
            Finset.single_le_sum
              (f := fun j : Fin d => ∑ x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
                (|(R j).birth x| + |(R j).death x|))
              (fun j _ => by positivity) (Finset.mem_univ l)
          unfold boxSiteBound
          linarith
        exact ⟨(le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans he),
          (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans he)⟩
      · exact ⟨(boxSiteBound_pos R B).le, (boxSiteBound_pos R B).le⟩)

private theorem generator_eq_of_local_rates (R S : Fin d → Rates)
    (a b : LegalState L A d)
    (hR : ∀ l i : Fin d, (R l).birth (a.val l i) = (S l).birth (a.val l i) ∧
      (R l).death (a.val l i) = (S l).death (a.val l i)) :
    clockGenerator L A R a.val b.val = clockGenerator L A S a.val b.val := by
  unfold clockGenerator
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  unfold clockRate
  split_ifs
  · cases c.2.2
    · exact (hR _ _).1
    · exact (hR _ _).2
  · rfl

theorem boxSafe_mono {B C : ℕ} (hBC : B ≤ C) {a : LegalState L A d} (hB : boxSafe B a) :
    boxSafe C a := by
  intro l i
  rcases hB l i with ⟨hl,hu⟩
  exact ⟨(neg_le_neg (by exact_mod_cast hBC)).trans hl, hu.trans (by exact_mod_cast hBC)⟩

/-- The finite generator needs agreement with the auxiliary physical
rates only at the sites of starting states inside the box. -/
theorem finiteBoxExp_eq_jointEvent_real_of_local_rates (R : Fin d → Rates)
    (E : BoundedArrayRates L A d) (B : ℕ)
    (hR : ∀ l x, x ∈ Icc (-(B : ℤ)) (B : ℤ) →
      (E.rates l).birth x = (R l).birth x ∧ (E.rates l).death x = (R l).death x)
    (t : ℝ) (ht : 0 ≤ t) (a b : BoxState L A d B) :
    NormedSpace.exp (t • finiteBoxGenerator L A R B) a b =
      (sampleLaw E a.val).real (DetStructures.Path.JointEvent (boxSafe B) t b.val) := by
  let q : Matrix (BoxState L A d B) (BoxState L A d B) ℝ := fun u v =>
    hold E u.val v.val
  have hgen : E.clock • (q - 1) = finiteBoxGenerator L A R B := by
    ext u v
    have hh := generator_eq_hold E u.val v.val
    have he : DetStructures.delta u.val v.val = (1 : Matrix (BoxState L A d B) _ ℝ) u v := by
      by_cases he : u = v
      · subst v
        simp [DetStructures.delta]
      · have he' : u.val ≠ v.val := fun hv => he (Subtype.ext hv)
        simp [DetStructures.delta, he, he']
    change E.clock * (hold E u.val v.val - (1 : Matrix (BoxState L A d B) _ ℝ) u v) =
      clockGenerator L A R u.val.val v.val.val
    rw [← he, ← hh]
    apply generator_eq_of_local_rates
    exact fun l i => hR l _ (u.prop l i)
  have h := DetStructures.Path.jointEvent_real_eq_poisson E.clock_pos (hold E)
    (hold_probability E) (boxSafe B) t ht a b
  change (sampleLaw E a.val).real _ = DetStructures.poissonEvolution E.clock q t a b at h
  rw [FiniteBoxComparison.poissonEvolution_finite, hgen] at h
  exact h.symm

theorem finiteKilledMass_eq_jointEvent_of_local_rates (R : Fin d → Rates)
    (E : BoundedArrayRates L A d) (B : ℕ)
    (hR : ∀ l x, x ∈ Icc (-(B : ℤ)) (B : ℤ) →
      (E.rates l).birth x = (R l).birth x ∧ (E.rates l).death x = (R l).death x)
    (t : ℝ) (ht : 0 ≤ t) (a b : BoxState L A d B) :
    finiteKilledMass R B t a.val b.val =
      sampleLaw E a.val (DetStructures.Path.JointEvent (boxSafe B) t b.val) := by
  rw [show finiteKilledMass R B t a.val b.val = ENNReal.ofReal
      (NormedSpace.exp (t • finiteBoxGenerator L A R B) a b) from by
        simp only [finiteKilledMass, dite_eq_left a.prop, dite_eq_left b.prop],
    finiteBoxExp_eq_jointEvent_real_of_local_rates R E B hR t ht a b, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Survival up to the horizon in a finite box, using a larger localized
array law with the same actual clock rates in the smaller box. -/
theorem finiteKilledMass_eq_jointEvent (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) {B C : ℕ} (hBC : B ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (a b : BoxState L A d B) :
    finiteKilledMass R B t a.val b.val =
      sampleLaw (boxEnvironment (A := A) R hR C) a.val
        (DetStructures.Path.JointEvent (boxSafe B) t b.val) := by
  refine finiteKilledMass_eq_jointEvent_of_local_rates R _ B ?_ t ht a b
  intro l x hx
  have hC : x ∈ Icc (-(C : ℤ)) (C : ℤ) :=
    ⟨(neg_le_neg (by exact_mod_cast hBC)).trans hx.1, hx.2.trans (by exact_mod_cast hBC)⟩
  simp only [boxEnvironment, BoundedArrayRates.ofSiteBound, truncateRates, ite_eq_left hC, and_self]

theorem finiteKilledMass_mono (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    {B C : ℕ} (hBC : B ≤ C) (t : ℝ) (ht : 0 ≤ t) (a b : LegalState L A d) :
    finiteKilledMass R B t a b ≤ finiteKilledMass R C t a b := by
  by_cases ha : boxSafe B a
  · by_cases hb : boxSafe B b
    · rw [finiteKilledMass_eq_jointEvent R hR hBC t ht ⟨a,ha⟩ ⟨b,hb⟩,
        finiteKilledMass_eq_jointEvent R hR le_rfl t ht
          ⟨a,boxSafe_mono hBC ha⟩ ⟨b,boxSafe_mono hBC hb⟩]
      apply measure_mono
      exact fun ω hω => ⟨hω.1, fun s hs ht => boxSafe_mono hBC (hω.2 s hs ht)⟩
    · simp [finiteKilledMass, ha, hb]
  · simp [finiteKilledMass, ha]

theorem finiteKilledMass_row_le_one (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (B : ℕ) (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A d) :
    (∑' b, finiteKilledMass R B t a b) ≤ 1 := by
  by_cases ha : boxSafe B a
  · have hz : Function.support (finiteKilledMass R B t a) ⊆ {b | boxSafe B b} := by
      intro b hb
      by_contra h
      exact hb (by simp [finiteKilledMass, ha, show ¬ boxSafe B b from h])
    rw [← tsum_subtype_eq_of_support_subset hz]
    let E : BoundedArrayRates L A d := boxEnvironment R hR B
    let S (b : BoxState L A d B) := DetStructures.Path.JointEvent (boxSafe B) t b.val
    have hm (b : BoxState L A d B) : MeasurableSet (S b) :=
      DetStructures.Path.measurableSet_jointEvent (boxSafe B) t ht b.val
    have hd : Pairwise (fun b c => Disjoint (S b) (S c)) := by
      intro b c h
      apply Set.disjoint_left.2
      intro ω hb hc
      exact h (Subtype.ext (hb.1.symm.trans hc.1))
    have he (b : BoxState L A d B) :
        finiteKilledMass R B t a b.val = (sampleLaw E a) (S b) :=
      finiteKilledMass_eq_jointEvent R hR le_rfl t ht ⟨a,ha⟩ b
    simp_rw [he]
    have hmass := measure_iUnion (μ := sampleLaw E a) hd hm
    exact hmass.ge.trans prob_le_one
  · simp [finiteKilledMass, ha]

theorem minimalMass_row_le_one (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    (t : ℝ) (ht : 0 ≤ t) (a : LegalState L A d) :
    (∑' b, minimalMass R t a b) ≤ 1 :=
  CountableKernelExhaustion.subMarkov_of_exhaustion (fun B => finiteKilledMass R B t a)
    (fun _ _ hBC b => finiteKilledMass_mono R hR hBC t ht a b)
    (fun B => finiteKilledMass_row_le_one R hR B t ht a)


end KM.GeneralGibbs
