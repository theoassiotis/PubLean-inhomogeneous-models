module

public import KM.AdmissibleDoobHorizon
public import KM.Graphical.AdmissibleKilledMarkov
public import KM.FiniteDimensionalAppend

/-! Actual finite-dimensional laws for the eigenfunction tilt. The proof
uses conditioning on a live state in the complete actual killed history
and the normalization of the tilted transition rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.AdmissibleDoobFDD
open Graphical AdmissibleKilledProcess AdmissibleKilledMarkov AdmissibleDoobHorizon

abbrev Sample (R : Rates) (n : ℕ) := AdmissibleDoobHorizon.Sample R n

def pastLive {R : Rates} {n : ℕ} (s : ℝ≥0) (z : Chamber R.lattice n)
    (C : Set (KilledPastSpace R n s)) : Set (Sample R n) :=
  (past R s) ⁻¹' C ∩ atLive s z

theorem measurableSet_pastLive {R : Rates} {n : ℕ} (s : ℝ≥0) (z : Chamber R.lattice n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    MeasurableSet (pastLive s z C) :=
  ((past_measurable R s) hC).inter (measurableSet_atLive s z)

theorem base_past_factor (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (s t : ℝ≥0) (x z y : Chamber R.lattice n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    cadlagLaw R dual x (pastLive s z C ∩ atLive (s+t : ℝ≥0) y) =
      cadlagLaw R dual x (pastLive s z C) * ENNReal.ofReal (kmDet R dual t z y) := by
  rw [← AdmissibleKilledKM.cadlagLaw_liveEndpoint_eq_kmDet R hA dual z y t t.2]
  have heq : pastLive s z C ∩ atLive (s+t : ℝ≥0) y =
      {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
        PathSpace.eval ((s : ℝ)+t) f = some (chamberLive y)} := by
    ext f
    simp only [pastLive, atLive, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      and_assoc, NNReal.coe_add]
  rw [heq]
  exact killed_past_live_bridge R hA dual s t x z (some (chamberLive y)) C hC

theorem law_step (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (s t : ℝ≥0) (x z y : Chamber R.lattice n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    law R dual h c (s+t : ℝ≥0) x (pastLive s z C ∩ atLive (s+t : ℝ≥0) y) =
      law R dual h c s x (pastLive s z C) *
        ENNReal.ofReal (AdmissibleDoobHorizon.kernel R dual h c t z y) := by
  rw [law_inter_atLive _ _ _ _ _ _ _ _ (measurableSet_pastLive s z C hC),
    base_past_factor R hA dual s t x z y C hC, pastLive,
    law_inter_atLive _ _ _ _ _ _ _ _ ((past_measurable R s) hC)]
  simp only [NNReal.coe_add, ← coeff_mul he s t x z y, AdmissibleDoobHorizon.kernel,
    ENNReal.ofReal_mul (coeff_pos he s x z).le,
    ENNReal.ofReal_mul' (coeff_pos he t z y).le]
  ac_rfl

theorem law_past_live_eq (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (s T : ℝ≥0) (hsT : s ≤ T) (x z : Chamber R.lattice n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    law R dual h c T x (pastLive s z C) = law R dual h c s x (pastLive s z C) := by
  let t := T - s
  have hT : T = s+t := (add_tsub_cancel_of_le hsT).symm
  rw [hT, law_apply_eq_tsum R dual h c _ x _ (measurableSet_pastLive s z C hC)]
  simp_rw [← law_inter_atLive R dual h c _ x _ _ (measurableSet_pastLive s z C hC),
    law_step R hA dual he s t x z _ C hC, ENNReal.tsum_mul_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg (kernel_nonneg R hA dual he t t.2 z)
      (kernel_hasSum he t t.2 z).summable, (kernel_hasSum he t t.2 z).tsum_eq,
    ENNReal.ofReal_one, mul_one]

def cylinder {R : Rates} {n m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (a : Fin (m+1) → Chamber R.lattice n) : Set (Sample R n) :=
  {f | ∀ j, PathSpace.eval (times j) f = some (chamberLive (a j))}

theorem cylinder_as_pastLive {R : Rates} {n m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (a : Fin (m+1) → Chamber R.lattice n) (s : ℝ≥0) (hs : times (Fin.last m) = s)
    (hmono : Monotone times) :
    ∃ C : Set (KilledPastSpace R n s), MeasurableSet C ∧
      cylinder times a = pastLive s (a (Fin.last m)) C := by
  let C : Set (KilledPastSpace R n s) :=
    {p | ∀ j, p ⟨times j, (hmono (Fin.le_last j)).trans_eq hs⟩ = some (chamberLive (a j))}
  refine ⟨C, ?_, ?_⟩
  · simp only [C, ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · ext f
    simp only [cylinder, pastLive, atLive, mem_ofPred_eq, mem_inter_iff, mem_preimage, C, past]
    exact ⟨fun hf => ⟨hf, hs ▸ hf (Fin.last m)⟩, And.left⟩

theorem cylinder_snoc {R : Rates} {n m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (a : Fin (m+1) → Chamber R.lattice n) (t : ℝ≥0) (y : Chamber R.lattice n) :
    cylinder (Fin.snoc times t) (Fin.snoc a y) = cylinder times a ∩ atLive t y := by
  ext f
  simp only [cylinder, atLive, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro hf
    refine ⟨fun j => ?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using hf j.castSucc
    · simpa only [Fin.snoc_last] using hf (Fin.last (m+1))
  · rintro ⟨hf, hy⟩ j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.snoc_last] using hy
    · simpa only [Fin.snoc_castSucc] using hf k

theorem fdd_nonneg (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n m : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice n) :
    0 ≤ DetStructures.fdd (AdmissibleDoobHorizon.kernel R dual h c) (DetStructures.delta x)
      (fun j => (times j : ℝ)) a := by
  rw [DetStructures.Path.fdd_delta]
  exact mul_nonneg (kernel_nonneg R hA dual he _ (times 0).2 _ _)
    (Finset.prod_nonneg fun j _ => kernel_nonneg R hA dual he _
      (sub_nonneg.mpr (by exact_mod_cast hmono j.castSucc_le_succ)) _ _)

/-- The entire finite observation law at live states, at every later tilt
horizon. Ordered cuts may coincide, and the first cut need not be zero. -/
theorem law_fdd_live (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual h c)
    (x : Chamber R.lattice n) (m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (hmono : Monotone times) (a : Fin (m+1) → Chamber R.lattice n)
    (T : ℝ≥0) (hT : times (Fin.last m) ≤ T) :
    law R dual h c T x (cylinder times a) =
      ENNReal.ofReal (DetStructures.fdd (AdmissibleDoobHorizon.kernel R dual h c)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a) := by
  have hav (m : ℕ) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
      (a : Fin (m+1) → Chamber R.lattice n) (T : ℝ≥0) (hT : times (Fin.last m) ≤ T) :
      law R dual h c T x (cylinder times a) =
        law R dual h c (times (Fin.last m)) x (cylinder times a) := by
    obtain ⟨C, hC, heq⟩ := cylinder_as_pastLive times a _ rfl hmono
    rw [heq]
    exact law_past_live_eq R hA dual he _ T hT x _ C hC
  induction m generalizing T with
  | zero =>
    rw [hav 0 times hmono a T hT]
    have heq : cylinder times a = atLive (times 0) (a 0) := by
      ext f
      simp only [cylinder, atLive, mem_ofPred_eq]
      refine ⟨fun hf => hf 0, fun hf j => ?_⟩
      have hj : j = 0 := Fin.eq_zero j
      simpa only [hj] using hf
    rw [heq]
    simpa only [Fin.last_zero, DetStructures.Path.fdd_delta, Fin.prod_univ_zero, mul_one] using
      terminal_endpoint R hA dual he (times 0) (times 0).2 x (a 0)
  | succ m ih =>
    rw [hav (m+1) times hmono a T hT]
    let u := Fin.init times
    let b := Fin.init a
    let s := u (Fin.last m)
    let T' := times (Fin.last (m+1))
    let t := T' - s
    have hs : s ≤ T' := hmono (Fin.le_last _)
    have hh : T' = s+t := (add_tsub_cancel_of_le hs).symm
    have hmu : Monotone u := fun _ _ hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    obtain ⟨C, hC, hCeq⟩ := cylinder_as_pastLive u b s rfl hmu
    have hc : cylinder times a = cylinder u b ∩ atLive T' (a (Fin.last (m+1))) := by
      rw [← cylinder_snoc, Fin.snoc_init_self, Fin.snoc_init_self]
    have hstep :
        law R dual h c T' x (cylinder times a) =
          law R dual h c s x (cylinder u b) *
            ENNReal.ofReal (AdmissibleDoobHorizon.kernel R dual h c t (b (Fin.last m))
              (a (Fin.last (m+1)))) := by
      rw [hc, hCeq, hh]
      exact law_step R hA dual he s t x _ _ C hC
    change law R dual h c T' x _ = _
    rw [hstep, ih u hmu b s le_rfl, ← ENNReal.ofReal_mul (fdd_nonneg R hA dual he x u hmu b)]
    have htimes : (fun j => (times j : ℝ)) =
        Fin.snoc (fun j => (u j : ℝ)) (T' : ℝ) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [T']
      · simp [u, Fin.init]
    have hstates : a = Fin.snoc b (a (Fin.last (m+1))) := (Fin.snoc_init_self a).symm
    conv_rhs => rw [htimes, hstates, FiniteDimensionalAppend.fdd_snoc]
    congr 3
    exact NNReal.coe_sub hs

#print axioms law_step
#print axioms law_past_live_eq
#print axioms law_fdd_live

end KM.AdmissibleDoobFDD
