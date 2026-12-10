module
public import KM.Graphical.NaturalDualStabilization
public import KM.BilateralNaturalComparisons
/-! Concrete clock and finite-driver comparisons for a bilateral original
chain and its explicit right reflecting half-line auxiliary. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.BilateralClockComparison
open DetStructures.Path.Clock ClockRenewal FiniteArrows FiniteFlow InfiniteFlow FiniteClockLocality
  BilateralNaturalComparisons NaturalGraphicalStabilization FiniteLyapunov

def keepRight (z : ℤ) (d : Direction) : Prop := 0 ≤ z ∧ ¬(z=0 ∧ d=.left)

def eraseLeft (ω : Sample) (k : Index) : ClockSpace :=
  if keepRight k.1 k.2.1 then ω k else defaultClock

theorem eraseLeft_measurable : Measurable eraseLeft := by
  apply Measurable.of_eval
  intro k
  unfold eraseLeft
  split_ifs <;> first | exact measurable_pi_apply k | exact measurable_const

theorem right_channel_kept (R : Rates) (_hL : R.lattice=.bilateral)
    (z : ℤ) (d : Direction) (hk : keepRight z d) :
    channelRate R z d=channelRate (rightReflected R) z d := by
  cases d with
  | right => simp [channelRate,rightReflected,InLattice,hk.1]
  | left =>
    have hz0 : z ≠ 0 := by simpa using hk.2
    simp [channelRate,rightReflected,InLattice,hk.1,hz0]

theorem right_channel_dropped (R : Rates) (z : ℤ) (d : Direction) (hk : ¬keepRight z d) :
    channelRate (rightReflected R) z d=0 := by
  by_cases hz : 0 ≤ z
  · have hw : z=0 ∧ d=.left := by simpa [keepRight,hz] using hk
    rcases hw with ⟨rfl,rfl⟩
    simp [channelRate,rightReflected,InLattice]
  · simp [channelRate,rightReflected,InLattice,hz]

theorem map_eraseLeft_eq (R : Rates) (hL : R.lattice=.bilateral) :
    (law R).map eraseLeft=(law (rightReflected R)).map eraseLeft := by
  have hm : ∀ k : Index, Measurable (fun w : ClockSpace => if keepRight k.1 k.2.1 then w else defaultClock) := by
    intro k
    split_ifs <;> first | exact measurable_id | exact measurable_const
  change (Measure.infinitePi (clockLaw R)).map (fun ω k => if keepRight k.1 k.2.1 then ω k else defaultClock)=
    (Measure.infinitePi (clockLaw (rightReflected R))).map (fun ω k => if keepRight k.1 k.2.1 then ω k else defaultClock)
  rw [Measure.infinitePi_map_pi (clockLaw R) hm,Measure.infinitePi_map_pi (clockLaw (rightReflected R)) hm]
  congr 1
  funext k
  by_cases hk : keepRight k.1 k.2.1
  · simp only [hk,ite_true]
    unfold clockLaw
    rw [right_channel_kept R hL _ _ hk]
  · simp only [hk,ite_false]
    rw [Measure.map_const,Measure.map_const]
    simp

theorem right_arrow_iff (R : Rates) (hL : R.lattice=.bilateral) (ω : Sample)
    (z : ℤ) (d : Direction) (t : ℝ) :
    ArrowAt (rightReflected R) ω z d t ↔ ArrowAt R ω z d t ∧ keepRight z d := by
  by_cases hk : keepRight z d
  · simp only [hk,and_true]
    simp only [ArrowAt,arrowTime,right_channel_kept R hL z d hk]
  · simp [ArrowAt,arrowTime,right_channel_dropped R z d hk,hk]

theorem right_arrow_erase_iff (R : Rates) (ω : Sample) (z : ℤ) (d : Direction) (t : ℝ) :
    ArrowAt (rightReflected R) (eraseLeft ω) z d t ↔ ArrowAt (rightReflected R) ω z d t := by
  by_cases hk : keepRight z d
  · have he (b : Bool) : eraseLeft ω (z,d,b)=ω (z,d,b) := by simp [eraseLeft,hk]
    simp only [ArrowAt,arrowTime,he]
  · simp [ArrowAt,arrowTime,right_channel_dropped R z d hk]

theorem noSimultaneous_right {R : Rates} (hL : R.lattice=.bilateral) {ω : Sample}
    (hn : NoSimultaneous R ω) : NoSimultaneous (rightReflected R) ω := by
  intro x d y e t hx hy
  exact hn x d y e t ((right_arrow_iff R hL ω x d t).mp hx).1 ((right_arrow_iff R hL ω y e t).mp hy).1

theorem right_siteEvents_filter (R : Rates) (hL : R.lattice=.bilateral) {ω : Sample}
    (hn : NoSimultaneous R ω) (sites : Finset ℤ) (s t : ℝ) :
    siteEvents (rightReflected R) sites s t ω=
      (siteEvents R sites s t ω).filter (fun e => decide (keepRight e.2.site e.2.direction)) := by
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _)
    ((siteEvents_nodup _ _ _ _ _).filter _) (siteEvents_sorted _ _ _ _ _)
    ((siteEvents_sorted _ _ _ _ _).filter _)
  · intro e he
    exact ((right_arrow_iff R hL ω _ _ _).mp ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2).1
  · intro e he
    exact ((mem_siteEvents_iff _ _ _ _ _ e).mp (List.mem_filter.mp he).1).2.2.2
  · intro e
    simp only [mem_siteEvents_iff,List.mem_filter,decide_eq_true_eq,right_arrow_iff R hL]
    tauto

theorem right_siteEvents_erase (R : Rates) {ω : Sample} (hn : NoSimultaneous (rightReflected R) ω)
    (sites : Finset ℤ) (s t : ℝ) :
    siteEvents (rightReflected R) sites s t (eraseLeft ω)=siteEvents (rightReflected R) sites s t ω := by
  symm
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he
    exact ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2
  · intro e he
    exact (right_arrow_erase_iff R ω _ _ _).mp ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2
  · intro e
    simp only [mem_siteEvents_iff,right_arrow_erase_iff]

theorem right_finite_erase (R : Rates) {ω : Sample} (hn : NoSimultaneous (rightReflected R) ω)
    (sites : Finset ℤ) (s t : ℝ) (x : ℤ) :
    finite (rightReflected R) sites s t x (eraseLeft ω)=finite (rightReflected R) sites s t x ω := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,right_siteEvents_erase R hn]

theorem right_finiteLaw_eq (R : Rates) (hL : R.lattice=.bilateral)
    (sites : Finset ℤ) (s t : ℝ) (x : ℤ) :
    (law R).map (fun ω => finite (rightReflected R) sites s t x ω)=
      (law (rightReflected R)).map (fun ω => finite (rightReflected R) sites s t x ω) := by
  have hl : (fun ω => finite (rightReflected R) sites s t x ω) =ᵐ[law R]
      (fun ω => finite (rightReflected R) sites s t x (eraseLeft ω)) := by
    filter_upwards [ae_noSimultaneous R] with ω hn
    exact (right_finite_erase R (noSimultaneous_right hL hn) sites s t x).symm
  have hr : (fun ω => finite (rightReflected R) sites s t x ω) =ᵐ[law (rightReflected R)]
      (fun ω => finite (rightReflected R) sites s t x (eraseLeft ω)) := by
    filter_upwards [ae_noSimultaneous (rightReflected R)] with ω hn
    exact (right_finite_erase R hn sites s t x).symm
  calc
    _ = (law R).map (fun ω => finite (rightReflected R) sites s t x (eraseLeft ω)) := Measure.map_congr hl
    _ = ((law R).map eraseLeft).map (fun ω => finite (rightReflected R) sites s t x ω) :=
      (Measure.map_map (finite_measurable _ _ _ _ _) eraseLeft_measurable).symm
    _ = ((law (rightReflected R)).map eraseLeft).map (fun ω => finite (rightReflected R) sites s t x ω) := by
      rw [map_eraseLeft_eq R hL]
    _ = (law (rightReflected R)).map (fun ω => finite (rightReflected R) sites s t x (eraseLeft ω)) :=
      Measure.map_map (finite_measurable _ _ _ _ _) eraseLeft_measurable
    _ = _ := (Measure.map_congr hr).symm

/-- A discarded negative-source arrow can reach at most zero; a discarded
wall-down arrow lowers position. Both preserve the upper comparison. -/
theorem run_le_right_filter (A : List Arrow) (x y : ℤ) (hxy : x ≤ y) (hy : 0 ≤ y) :
    run A x ≤ run (A.filter (fun a => decide (keepRight a.site a.direction))) y := by
  induction A generalizing x y with
  | nil => exact hxy
  | cons a A ih =>
    by_cases hk : keepRight a.site a.direction
    · have ha : OriginalHalfLineArrow a := by
        refine ⟨hk.1,?_⟩
        intro hd
        have : a.site ≠ 0 := fun hz => hk.2 ⟨hz,hd⟩
        have hnonneg := hk.1
        omega
      have hp : decide (keepRight a.site a.direction)=true := by simp [hk]
      simpa only [List.filter_cons,hp,↓reduceIte,run_cons] using
        ih (update a x) (update a y) (update_monotone a hxy) (update_nonneg a ha hy)
    · have hp : decide (keepRight a.site a.direction)=false := by simp [hk]
      have hstep : update a x ≤ y := by
        rcases a with ⟨z,d⟩
        by_cases hx : x=z
        · subst x
          cases d <;> simp_all [keepRight,update] <;> omega
        · simpa [update,hx] using hxy
      simpa only [List.filter_cons,hp,Bool.false_eq_true,↓reduceIte,run_cons] using ih (update a x) y hstep hy

theorem finite_le_right (R : Rates) (hL : R.lattice=.bilateral) {ω : Sample}
    (hn : NoSimultaneous R ω) (sites : Finset ℤ) (s t : ℝ) (x y : ℤ)
    (hxy : x ≤ y) (hy : 0 ≤ y) :
    finite R sites s t x ω ≤ finite (rightReflected R) sites s t y ω := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,right_siteEvents_filter R hL hn]
  have hf : ((siteEvents R sites s t ω).map Prod.snd).filter (fun a => decide (keepRight a.site a.direction)) =
      ((siteEvents R sites s t ω).filter (fun e => decide (keepRight e.2.site e.2.direction))).map Prod.snd := List.filter_map
  rw [← hf]
  exact run_le_right_filter _ x y hxy hy

def swapDirection : Direction → Direction
  | .right => .left
  | .left => .right

@[simp] theorem swapDirection_involution (d : Direction) : swapDirection (swapDirection d)=d := by cases d <;> rfl

def mirrorRates (R : Rates) : Rates :=
  ⟨.bilateral,fun x => R.death (-x),fun x => R.birth (-x)⟩

def mirrorIndex (k : Index) : Index := (-k.1,swapDirection k.2.1,k.2.2)

def mirrorSample (ω : Sample) : Sample := fun k => ω (mirrorIndex k)

theorem mirrorIndex_injective : Function.Injective mirrorIndex := by
  intro a b h
  have h' := congrArg mirrorIndex h
  simpa [mirrorIndex] using h'

theorem mirrorSample_measurable : Measurable mirrorSample := by fun_prop [mirrorSample]

theorem mirror_channel (R : Rates) (hL : R.lattice=.bilateral) (k : Index) :
    channelRate R (mirrorIndex k).1 (mirrorIndex k).2.1=
      channelRate (mirrorRates R) k.1 k.2.1 := by
  rcases k with ⟨z,d,b⟩
  cases d <;> simp [channelRate,mirrorRates,mirrorIndex,swapDirection,InLattice,hL]

theorem map_mirrorSample (R : Rates) (hL : R.lattice=.bilateral) :
    (law R).map mirrorSample=law (mirrorRates R) := by
  change (Measure.infinitePi (clockLaw R)).map (fun ω k => ω (mirrorIndex k))=
    Measure.infinitePi (clockLaw (mirrorRates R))
  rw [Measure.map_infinitePi_infinitePi_of_inj mirrorIndex_injective]
  congr 1
  funext k
  simp only [clockLaw,mirror_channel R hL k]

theorem mirror_arrow_iff (R : Rates) (hL : R.lattice=.bilateral) (ω : Sample)
    (z : ℤ) (d : Direction) (t : ℝ) :
    ArrowAt (mirrorRates R) (mirrorSample ω) z d t ↔ ArrowAt R ω (-z) (swapDirection d) t := by
  unfold ArrowAt arrowTime
  simp only [mirrorSample,mirrorIndex,← mirror_channel R hL (z,d,true)]

theorem noSimultaneous_mirror {R : Rates} (hL : R.lattice=.bilateral) {ω : Sample}
    (hn : NoSimultaneous R ω) : NoSimultaneous (mirrorRates R) (mirrorSample ω) := by
  intro x d y e t hx hy
  have h := hn (-x) (swapDirection d) (-y) (swapDirection e) t
    ((mirror_arrow_iff R hL ω x d t).mp hx) ((mirror_arrow_iff R hL ω y e t).mp hy)
  refine ⟨by omega,?_⟩
  have h' := congrArg swapDirection h.2
  simpa using h'

def mirrorArrow (a : Arrow) : Arrow := ⟨-a.site,swapDirection a.direction⟩
def mirrorEvent (e : TimedArrow) : TimedArrow := (e.1,mirrorArrow e.2)

@[simp] theorem mirrorArrow_involution (a : Arrow) : mirrorArrow (mirrorArrow a)=a := by
  cases a; simp [mirrorArrow]
@[simp] theorem mirrorEvent_involution (e : TimedArrow) : mirrorEvent (mirrorEvent e)=e := by
  cases e; simp [mirrorEvent]

theorem mirrorEvent_injective : Function.Injective mirrorEvent := by
  intro a b h
  simpa using congrArg mirrorEvent h

theorem mirror_box_mem (B : ℕ) (z : ℤ) : -z ∈ box B ↔ z ∈ box B := by
  simp only [box,Finset.mem_Icc]
  omega

theorem mirror_siteEvents (R : Rates) (hL : R.lattice=.bilateral) {ω : Sample}
    (hn : NoSimultaneous R ω) (B : ℕ) (s t : ℝ) :
    siteEvents (mirrorRates R) (box B) s t (mirrorSample ω)=
      (siteEvents R (box B) s t ω).map mirrorEvent := by
  apply actual_events_ext (noSimultaneous_mirror hL hn) (siteEvents_nodup _ _ _ _ _)
    ((siteEvents_nodup _ _ _ _ _).map mirrorEvent_injective) (siteEvents_sorted _ _ _ _ _)
    ((siteEvents_sorted _ _ _ _ _).map mirrorEvent (fun _ _ h => h))
  · intro e he
    exact ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have hw := (mem_siteEvents_iff _ _ _ _ _ a).mp ha
    apply (mirror_arrow_iff R hL ω _ _ _).mpr
    simpa [mirrorEvent,mirrorArrow] using hw.2.2.2
  · intro e
    constructor
    · intro he
      have hw := (mem_siteEvents_iff _ _ _ _ _ e).mp he
      refine List.mem_map.mpr ⟨mirrorEvent e,?_,mirrorEvent_involution e⟩
      apply (mem_siteEvents_iff _ _ _ _ _ _).mpr
      refine ⟨(mirror_box_mem B e.2.site).mpr hw.1,hw.2.1,hw.2.2.1,?_⟩
      exact (mirror_arrow_iff R hL ω _ _ _).mp hw.2.2.2
    · intro he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      have hw := (mem_siteEvents_iff _ _ _ _ _ a).mp ha
      apply (mem_siteEvents_iff _ _ _ _ _ _).mpr
      refine ⟨(mirror_box_mem B a.2.site).mpr hw.1,hw.2.1,hw.2.2.1,?_⟩
      apply (mirror_arrow_iff R hL ω _ _ _).mpr
      simpa [mirrorEvent,mirrorArrow] using hw.2.2.2

theorem update_mirror (a : Arrow) (x : ℤ) : update (mirrorArrow a) (-x)= -update a x := by
  rcases a with ⟨z,d⟩
  cases d <;> simp [mirrorArrow,swapDirection,update] <;> split_ifs <;> omega

theorem run_mirror (A : List Arrow) (x : ℤ) : run (A.map mirrorArrow) (-x)= -run A x := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => simp only [List.map_cons,run_cons,update_mirror,ih]

theorem finite_mirror (R : Rates) (hL : R.lattice=.bilateral) {ω : Sample}
    (hn : NoSimultaneous R ω) (B : ℕ) (s t : ℝ) (x : ℤ) :
    finite (mirrorRates R) (box B) s t (-x) (mirrorSample ω)= -finite R (box B) s t x ω := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,mirror_siteEvents R hL hn]
  simp only [List.map_map,mirrorEvent,Function.comp_def]
  simpa only [List.map_map,Function.comp_def] using
    run_mirror ((siteEvents R (box B) s t ω).map Prod.snd) x

theorem mirror_positive {R : Rates} (hR : PositiveRates R) (hL : R.lattice=.bilateral) :
    PositiveRates (mirrorRates R) := by
  refine ⟨?_,?_,?_⟩
  · intro x _
    exact hR.2.1 (-x) (Or.inl hL) (Or.inl hL)
  · intro x _ _
    exact hR.1 (-x) (Or.inl hL)
  · simp [mirrorRates]

@[simp] theorem right_mirror_eq_left (R : Rates) : rightReflected (mirrorRates R)=leftReflected R := rfl

#print axioms right_finiteLaw_eq
#print axioms finite_le_right
#print axioms map_mirrorSample
#print axioms finite_mirror
end KM.Graphical.BilateralClockComparison
