module

public import KM.Graphical.TransitionSemigroup

/-! Actual finite-site graphical transition laws. Exiting the selected
source set leaves the particle fixed outside it, so live-box marginals
are killed marginals rather than reflecting truncations. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.FiniteGraphicalLaw
open DetStructures.Path.Clock ClockRenewal ClockPastFuture FlowShift FutureFlowIndependence
open PastFlowFactorization FiniteFlow InfiniteFlow TransitionSemigroup

/-- Actual finite-driver endpoint law. -/
def transition (R : Rates) (sites : Finset ℤ) (t : ℝ) (x : ℤ) : Measure ℤ :=
  (law R).map (finite R sites 0 t x)

instance transition_probability (R : Rates) (sites : Finset ℤ) (t : ℝ) (x : ℤ) :
    IsProbabilityMeasure (transition R sites t x) := by unfold transition; infer_instance

theorem transition_apply (R : Rates) (sites : Finset ℤ) (t : ℝ) (x : ℤ)
    {A : Set ℤ} (hA : MeasurableSet A) :
    transition R sites t x A = law R {ω | finite R sites 0 t x ω ∈ A} :=
  Measure.map_apply (finite_measurable R sites 0 t x) hA

/-- Finite flow from positive clocks alone. -/
def finitePositiveFactor (R : Rates) (sites : Finset ℤ) (t : ℝ≥0) (ξ : PositiveSample) (x : ℤ) : ℤ :=
  finite R sites 0 t x (completePositive ξ)

theorem finitePositiveFactor_measurable (R : Rates) (sites : Finset ℤ) (t : ℝ≥0) :
    Measurable (finitePositiveFactor R sites t) :=
  Measurable.of_eval fun x => (finite_measurable R sites 0 t x).comp completePositive_measurable

/-- The actual future finite endpoint map. -/
def futureFiniteMap (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0) (ω : Sample) (x : ℤ) : ℤ :=
  finite R sites s ((s : ℝ)+t) x ω

theorem futureFiniteMap_measurable (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0) :
    Measurable (futureFiniteMap R sites s t) :=
  Measurable.of_eval fun x => finite_measurable R sites s ((s : ℝ)+t) x

theorem ae_finite_future_factor (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0) :
    ∀ᵐ ω ∂law R, finitePositiveFactor R sites t (positivePart (residualField s ω)) =
      futureFiniteMap R sites s t ω := by
  have hg : ∀ᵐ ω ∂law R, NoSimultaneous R (futureSample s ω) := by
    apply ae_of_ae_map (futureSample_measurable s).aemeasurable
    rw [map_futureSample R (s := (s : ℝ)) s.2]
    exact ae_noSimultaneous R
  filter_upwards [hg,ae_noSimultaneous R,ae_all_good R] with ω hn' hn hω
  funext x
  have he : positivePart (futureSample s ω) = positivePart (completePositive (positivePart (residualField s ω))) := by
    funext k
    simp only [positivePart,futureSample,residualField,completePositive,↓reduceIte]
  have hf := finite_positive_congr hn' he sites (a := (0 : ℝ)) (b := (t : ℝ)) le_rfl x
  have ht' := finite_translation (s := (s : ℝ)) (a := (0 : ℝ)) (b := (t : ℝ)) s.2 (show (0 : ℝ) ≤ 0 by rfl) hω hn sites x
  change finite R sites 0 t x (completePositive (positivePart (residualField s ω))) = _
  rw [← hf]
  simpa only [futureFiniteMap,add_zero] using ht'

theorem pastField_indep_futureFiniteMap (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0) :
    IndepFun (pastField s) (futureFiniteMap R sites s t) (law R) := by
  have hi := (pastField_indep_residualField R s).comp measurable_id
    ((finitePositiveFactor_measurable R sites t).comp positivePart_measurable)
  exact hi.congr Filter.EventuallyEq.rfl (ae_finite_future_factor R sites s t)

/-- Measurable actual finite endpoint from the observed count prefixes. -/
def finiteEndpointFactor (R : Rates) (sites : Finset ℤ) (s : ℝ≥0) (x : ℤ)
    (T : Index → PastTime s → ℕ) : ℤ := finite R sites 0 s x (completedField s T)

theorem finiteEndpointFactor_measurable (R : Rates) (sites : Finset ℤ) (s : ℝ≥0) (x : ℤ) :
    Measurable (finiteEndpointFactor R sites s x) :=
  (finite_measurable R sites 0 s x).comp (completedField_measurable s)

theorem ae_finiteEndpointFactor (R : Rates) (sites : Finset ℤ) (s : ℝ≥0) (x : ℤ) :
    ∀ᵐ ω ∂law R, finiteEndpointFactor R sites s x (pastField s ω) = finite R sites 0 s x ω := by
  filter_upwards [ae_noSimultaneous R,ae_all_good R] with ω hn hω
  change finite R sites 0 s x (completedField s (pastField s ω)) = _
  rw [completedField_pastField s hω]
  exact (finite_prefixField_eq s hn hω sites le_rfl le_rfl x).symm

theorem finite_transition_stationary (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0) (x : ℤ) :
    (law R).map (fun ω => futureFiniteMap R sites s t ω x) = transition R sites t x := by
  have he : (fun ω => finite R sites 0 t x (futureSample s ω)) =ᵐ[law R]
      (fun ω => futureFiniteMap R sites s t ω x) := by
    filter_upwards [ae_noSimultaneous R,ae_all_good R] with ω hn hω
    simpa only [futureFiniteMap,add_zero] using
      (finite_translation (s := (s : ℝ)) (a := (0 : ℝ)) (b := (t : ℝ)) s.2 (show (0 : ℝ) ≤ 0 by rfl) hω hn sites x)
  unfold transition
  calc
    _ = (law R).map (finite R sites 0 t x ∘ futureSample s) := Measure.map_congr he.symm
    _ = ((law R).map (futureSample s)).map (finite R sites 0 t x) :=
      (Measure.map_map (finite_measurable R sites 0 t x) (futureSample_measurable s)).symm
    _ = _ := by rw [map_futureSample R (s := (s : ℝ)) s.2]

theorem futureFiniteMap_mass (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0) (x y : ℤ) :
    law R {ω | futureFiniteMap R sites s t ω x = y} = transition R sites t x {y} := by
  have he := congrArg (fun μ : Measure ℤ => μ {y}) (finite_transition_stationary R sites s t x)
  rw [Measure.map_apply ((futureFiniteMap_measurable R sites s t).eval (a := x))
    (measurableSet_singleton y)] at he
  exact he

/-- Actual finite-driver CK, without a graphical semigroup assumption. -/
theorem finite_chapman_kolmogorov (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0) (x y : ℤ) :
    transition R sites ((s : ℝ)+t) x {y} =
      ∑' z : ℤ, transition R sites s x {z} * transition R sites t z {y} := by
  let Y := finiteEndpointFactor R sites s x
  have hY : Measurable Y := finiteEndpointFactor_measurable R sites s x
  have hi := (pastField_indep_futureFiniteMap R sites s t).comp hY measurable_id
  have hmass := RandomMapComposition.endpoint_mass (law R) (Y ∘ pastField s)
    (futureFiniteMap R sites s t) (hY.comp (pastField_measurable s))
    (futureFiniteMap_measurable R sites s t) hi y
  have he : {ω | futureFiniteMap R sites s t ω (Y (pastField s ω)) = y}
      =ᵐ[law R] {ω | finite R sites 0 ((s : ℝ)+t) x ω = y} := by
    filter_upwards [ae_finiteEndpointFactor R sites s x,ae_noSimultaneous R] with ω hy hn
    change (finite R sites s ((s : ℝ)+t) (finiteEndpointFactor R sites s x (pastField s ω)) ω = y) = _
    rw [hy]
    have hst : (s : ℝ) ≤ (s : ℝ)+(t : ℝ) := le_add_of_nonneg_right t.2
    exact congrArg (fun z : ℤ => z = y) (finite_comp hn sites s.2 hst x).symm
  rw [transition_apply _ _ _ _ (measurableSet_singleton y)]
  simp only [mem_singleton_iff]
  simp only [Function.comp_def] at hmass
  rw [← measure_congr he,hmass]
  apply tsum_congr
  intro z
  rw [futureFiniteMap_mass R sites s t z y]
  congr 1
  rw [transition_apply _ _ _ _ (measurableSet_singleton z)]
  simp only [mem_singleton_iff]
  apply measure_congr
  filter_upwards [ae_finiteEndpointFactor R sites s x] with ω hω
  exact congrArg (fun w : ℤ => w = z) hω

/-- A driver whose sources avoid x fixes x at every stage. -/
theorem run_fixes_avoided (as : List FiniteArrows.Arrow) (x : ℤ)
    (ha : ∀ a ∈ as, a.site ≠ x) : FiniteArrows.run as x = x := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [FiniteArrows.run_cons,FiniteArrows.update,ite_eq_right (Ne.symm (ha a List.mem_cons_self))]
    exact ih (fun b hb => ha b (List.mem_cons_of_mem a hb))

/-- Once outside the selected source set, the actual finite driver is
absorbing. This is the boundary behavior needed for killed live boxes. -/
theorem finite_fixes_outside (R : Rates) (sites : Finset ℤ) {x : ℤ} (hx : x ∉ sites)
    (a b : ℝ) (ω : Sample) : finite R sites a b x ω = x := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  apply run_fixes_avoided
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  have hsource := ((mem_siteEvents_iff R sites a b ω e).mp he).1
  exact fun h => hx (h ▸ hsource)

/-- Outside sites are actual absorbing states, rather than imposed
reflecting boundary states. -/
theorem transition_outside (R : Rates) (sites : Finset ℤ) {x : ℤ} (hx : x ∉ sites) (t : ℝ) :
    transition R sites t x = Measure.dirac x := by
  unfold transition
  have he : finite R sites 0 t x = fun _ : Sample => x :=
    funext fun ω => finite_fixes_outside R sites hx 0 t ω
  rw [he,Measure.map_const,measure_univ,one_smul]

/-- The actual countable CK sum reduces to the live source set whenever
the terminal site is live: a path frozen outside cannot re-enter. -/
theorem live_chapman_kolmogorov (R : Rates) (sites : Finset ℤ) (s t : ℝ≥0)
    (x y : ℤ) (hy : y ∈ sites) :
    transition R sites ((s : ℝ)+t) x {y} =
      ∑ z ∈ sites, transition R sites s x {z} * transition R sites t z {y} := by
  rw [finite_chapman_kolmogorov]
  apply tsum_eq_sum
  intro z hz
  rw [transition_outside R sites hz]
  have hne : y ≠ z := by intro h; exact hz (h ▸ hy)
  simp [Ne.symm hne]

/-- The literal signed box as a finite source set. -/
def signedSites (B : ℕ) : Finset ℤ := box B

/-- Finite-box killed endpoint kernel, with the source's actual signed
box labels. Its matrix-exponential identification remains a next obligation. -/
def liveMass (R : Rates) (B : ℕ) (t : ℝ) (i j : Fin (2*B+1)) : ℝ≥0∞ :=
  transition R (signedSites B) t (boxSite B i) {boxSite B j}

theorem boxSite_mem (B : ℕ) (i : Fin (2*B+1)) : boxSite B i ∈ signedSites B := by
  simp only [signedSites,box,boxSite,Finset.mem_Icc]
  have hi := i.2
  constructor <;> omega

theorem boxSite_surjective (B : ℕ) {z : ℤ} (hz : z ∈ signedSites B) :
    ∃ i : Fin (2*B+1), boxSite B i = z := by
  have hzb := Finset.mem_Icc.mp hz
  let k := (z+(B : ℤ)).toNat
  have hnonneg : 0 ≤ z+(B : ℤ) := by omega
  have hk : (k : ℤ) = z+(B : ℤ) := Int.toNat_of_nonneg hnonneg
  have hlt : k < 2*B+1 := by omega
  refine ⟨⟨k,hlt⟩,?_⟩
  simp only [boxSite]
  omega

theorem boxSite_injective (B : ℕ) : Function.Injective (boxSite B) := by
  intro i j h
  apply Fin.ext
  dsimp [boxSite] at h
  omega

/-- Actual killed live-box CK as finite matrix multiplication. -/
theorem liveMass_comp (R : Rates) (B : ℕ) (s t : ℝ≥0) (i j : Fin (2*B+1)) :
    liveMass R B ((s : ℝ)+t) i j = ∑ k : Fin (2*B+1), liveMass R B s i k * liveMass R B t k j := by
  rw [liveMass,live_chapman_kolmogorov R (signedSites B) s t _ _ (boxSite_mem B j)]
  symm
  apply Finset.sum_bij (fun k _ => boxSite B k)
  · intro k hk
    exact boxSite_mem B k
  · intro k hk l hl he
    exact boxSite_injective B he
  · intro z hz
    obtain ⟨k,hk⟩ := boxSite_surjective B hz
    exact ⟨k,Finset.mem_univ _,hk⟩
  · intro k hk
    rfl

@[simp] theorem transition_zero (R : Rates) (sites : Finset ℤ) (x : ℤ) :
    transition R sites 0 x = Measure.dirac x := by
  unfold transition
  have he : finite R sites 0 0 x = fun _ : Sample => x :=
    funext fun ω => finite_same_time R sites 0 x ω
  rw [he,Measure.map_const,measure_univ,one_smul]

@[simp] theorem liveMass_zero (R : Rates) (B : ℕ) (i j : Fin (2*B+1)) :
    liveMass R B 0 i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [liveMass,transition_zero]
  · have he : boxSite B i ≠ boxSite B j := fun he => h (boxSite_injective B he)
    simp [liveMass,transition_zero,h,he]

/-- Actual real killed live-box transition matrix. -/
def liveKernel (R : Rates) (B : ℕ) (t : ℝ) : Matrix (Fin (2*B+1)) (Fin (2*B+1)) ℝ :=
  fun i j => (liveMass R B t i j).toReal

theorem liveKernel_nonneg (R : Rates) (B : ℕ) (t : ℝ) (i j : Fin (2*B+1)) :
    0 ≤ liveKernel R B t i j := ENNReal.toReal_nonneg

theorem liveMass_ne_top (R : Rates) (B : ℕ) (t : ℝ) (i j : Fin (2*B+1)) :
    liveMass R B t i j ≠ ∞ := measure_ne_top _ _

@[simp] theorem liveKernel_zero (R : Rates) (B : ℕ) : liveKernel R B 0 = 1 := by
  ext i j
  simp only [liveKernel,liveMass_zero,Matrix.one_apply]
  split_ifs <;> simp

/-- Actual finite real matrix semigroup, proved from the actual arrow law. -/
theorem liveKernel_comp (R : Rates) (B : ℕ) (s t : ℝ≥0) :
    liveKernel R B ((s : ℝ)+t) = liveKernel R B s * liveKernel R B t := by
  ext i j
  change (liveMass R B ((s : ℝ)+t) i j).toReal =
    ∑ k : Fin (2*B+1), (liveMass R B s i k).toReal * (liveMass R B t k j).toReal
  rw [liveMass_comp,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro k hk
    exact ENNReal.mul_ne_top (liveMass_ne_top R B s i k) (liveMass_ne_top R B t k j)

end KM.Graphical.FiniteGraphicalLaw
