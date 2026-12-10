module

public import KM.DiscreteCadlag
public import Mathlib.Data.List.Chain
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fintype.Card

/-! A countable finite-oscillation criterion for discrete rational traces.
The bounds count changes rather than the number of distinct values. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory
open scoped Topology
namespace KM.DiscreteCadlagOscillation
open DiscreteCadlag

/-- Strictly ordered rational observations with a change at every step.
Recurrent values are permitted: 0,1,0,1 counts as four observations. -/
def Alternating (f : ℚ → ℕ) (l : List ℚ) : Prop :=
  List.IsChain (fun q r => q < r ∧ f q ≠ f r) l

def BoundedOscillation (f : ℚ → ℕ) (a b : ℚ) : Prop :=
  ∃ N : ℕ, ∀ l : List ℚ, Alternating f l →
    (∀ q ∈ l, a ≤ q ∧ q ≤ b) → l.length ≤ N

/-- Only countably many rational endpoints, finite rational lists and natural
bounds occur in this regularity condition. -/
def FiniteOscillation (f : ℚ → ℕ) : Prop :=
  ∀ a b : ℚ, BoundedOscillation f a b

theorem measurableSet_alternating (l : List ℚ) :
    MeasurableSet {f : ℚ → ℕ | Alternating f l} := by
  induction l with
  | nil => simp [Alternating]
  | cons a l ih =>
    cases l with
    | nil => simp [Alternating]
    | cons b l =>
      simp only [Alternating, List.isChain_cons_cons, ofPred_and]
      exact ((MeasurableSet.const _).inter
        (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl).inter ih

theorem measurableSet_finiteOscillation :
    MeasurableSet {f : ℚ → ℕ | FiniteOscillation f} := by
  simp only [FiniteOscillation, BoundedOscillation, ofPred_forall, ofPred_exists]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro b
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro l
  have hc : MeasurableSet {f : ℚ → ℕ |
      (∀ q ∈ l, a ≤ q ∧ q ≤ b) → l.length ≤ N} := MeasurableSet.const _
  convert (measurableSet_alternating l).compl.union hc using 1
  ext f
  simp [imp_iff_not_or]

/-- A predecessor operation that stays in a domain produces arbitrarily long
finite chains. This is the deterministic contradiction behind local values. -/
theorem chains_of_predecessors {P : ℚ → Prop} {R : ℚ → ℚ → Prop}
    (hseed : ∃ q, P q) (hnext : ∀ q, P q → ∃ r, P r ∧ R r q) (n : ℕ) :
    ∃ l : List ℚ, l.length = n + 1 ∧ List.IsChain R l ∧ ∀ q ∈ l, P q := by
  induction n with
  | zero =>
    obtain ⟨q, hq⟩ := hseed
    exact ⟨[q], rfl, List.isChain_singleton q, by simpa⟩
  | succ n ih =>
    obtain ⟨l, hlen, hchain, hP⟩ := ih
    cases l with
    | nil => simp at hlen
    | cons q tail =>
      obtain ⟨r, hr, hrq⟩ := hnext q (hP q (by simp))
      refine ⟨r :: q :: tail, ?_, List.isChain_cons_cons.mpr ⟨hrq, hchain⟩, ?_⟩
      · simp only [List.length_cons] at hlen ⊢
        omega
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hr
        · exact hP s hs

theorem not_rightValue_predecessor {f : ℚ → ℕ} {t : ℝ}
    (h : ¬ ∃ n, RightValue f t n) (q : ℚ) (htq : t < (q : ℝ)) :
    ∃ r : ℚ, t < (r : ℝ) ∧ r < q ∧ f r ≠ f q := by
  by_contra hn
  apply h
  refine ⟨f q, q, htq, fun r htr hrq => ?_⟩
  by_contra hneq
  exact hn ⟨r, htr, hrq, hneq⟩

theorem not_leftValue_successor {f : ℚ → ℕ} {t : ℝ}
    (h : ¬ ∃ n, LeftValue f t n) (q : ℚ) (hqt : (q : ℝ) < t) :
    ∃ r : ℚ, q < r ∧ (r : ℝ) < t ∧ f r ≠ f q := by
  by_contra hn
  apply h
  refine ⟨f q, q, hqt, fun r hqr hrt => ?_⟩
  by_contra hneq
  exact hn ⟨r, hqr, hrt, hneq⟩

/-- Bounded finite oscillations prohibit arbitrarily near alternating values
to the right of any real time. -/
theorem finiteOscillation_rightValue {f : ℚ → ℕ} (hf : FiniteOscillation f) (t : ℝ) :
    ∃ n, RightValue f t n := by
  by_contra hn
  obtain ⟨a, hat⟩ := exists_rat_lt t
  obtain ⟨b, htb⟩ := exists_rat_gt t
  obtain ⟨N, hN⟩ := hf a b
  have hseed : ∃ q : ℚ, t < (q : ℝ) ∧ q < b := by
    obtain ⟨q, htq, hqb⟩ := exists_rat_btwn htb
    exact ⟨q, htq, by exact_mod_cast hqb⟩
  have hnext : ∀ q : ℚ, (t < (q : ℝ) ∧ q < b) →
      ∃ r : ℚ, (t < (r : ℝ) ∧ r < b) ∧ (r < q ∧ f r ≠ f q) := by
    intro q hq
    obtain ⟨r, htr, hrq, hneq⟩ := not_rightValue_predecessor hn q hq.1
    exact ⟨r, ⟨htr, hrq.trans hq.2⟩, hrq, hneq⟩
  obtain ⟨l, hlen, hchain, hbounds⟩ := chains_of_predecessors hseed hnext N
  have hbound : l.length ≤ N := hN l hchain (by
    intro q hq
    have h := hbounds q hq
    exact ⟨by exact_mod_cast (hat.trans h.1).le, h.2.le⟩)
  omega

/-- The same finite-oscillation bound yields a left limit; a reversed chain
still counts every adjacent change, including repeated values. -/
theorem finiteOscillation_leftValue {f : ℚ → ℕ} (hf : FiniteOscillation f) (t : ℝ) :
    ∃ n, LeftValue f t n := by
  by_contra hn
  obtain ⟨a, hat⟩ := exists_rat_lt t
  obtain ⟨b, htb⟩ := exists_rat_gt t
  obtain ⟨N, hN⟩ := hf a b
  have hseed : ∃ q : ℚ, a < q ∧ (q : ℝ) < t := by
    obtain ⟨q, haq, hqt⟩ := exists_rat_btwn hat
    exact ⟨q, by exact_mod_cast haq, hqt⟩
  have hnext : ∀ q : ℚ, (a < q ∧ (q : ℝ) < t) →
      ∃ r : ℚ, (a < r ∧ (r : ℝ) < t) ∧ (q < r ∧ f r ≠ f q) := by
    intro q hq
    obtain ⟨r, hqr, hrt, hneq⟩ := not_leftValue_successor hn q hq.2
    exact ⟨r, ⟨hq.1.trans hqr, hrt⟩, hqr, hneq⟩
  obtain ⟨l, hlen, hchain, hbounds⟩ := chains_of_predecessors hseed hnext N
  have hinc : Alternating f l.reverse := by
    apply List.isChain_reverse.mpr
    apply hchain.imp
    intro q r h
    exact ⟨h.1, Ne.symm h.2⟩
  have hbound : l.reverse.length ≤ N := hN l.reverse hinc (by
    intro q hq
    have h := hbounds q (List.mem_reverse.mp hq)
    exact ⟨h.1.le, by exact_mod_cast (h.2.trans htb).le⟩)
  simp only [List.length_reverse] at hbound
  omega

/-- A globally measurable, countable trace criterion sufficient for the local
regularity required by the general discrete càdlàg decoder. -/
theorem finiteOscillation_goodTrace {f : ℚ → ℕ} (hf : FiniteOscillation f) :
    GoodTrace f :=
  ⟨finiteOscillation_rightValue hf, finiteOscillation_leftValue hf⟩

theorem finiteOscillation_decode_isCadlag {f : ℚ → ℕ} (hf : FiniteOscillation f) :
    IsCadlag (rightDecode f) :=
  rightDecode_isCadlag (finiteOscillation_goodTrace hf)

/-- Compatibility at every rational coordinate prevents isolated rational
spikes from being silently erased by right-local decoding. -/
def RationalRightCompatible (f : ℚ → ℕ) : Prop :=
  ∀ q : ℚ, RightValue f (q : ℝ) (f q)

def RegularTrace (f : ℚ → ℕ) : Prop :=
  FiniteOscillation f ∧ RationalRightCompatible f

theorem measurableSet_rationalRightCompatible :
    MeasurableSet {f : ℚ → ℕ | RationalRightCompatible f} := by
  have he (q : ℚ) : {f : ℚ → ℕ | RightValue f (q : ℝ) (f q)} =
      ⋃ n : ℕ, {f | f q = n} ∩ {f | RightValue f (q : ℝ) n} := by
    ext f
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h; exact ⟨f q, rfl, h⟩
    · rintro ⟨n, hn, h⟩; simpa only [hn] using h
  simp only [RationalRightCompatible, ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  exact (measurableSet_eq_fun (measurable_pi_apply q) measurable_const).inter
    (measurableSet_rightValue (q : ℝ) n)

theorem measurableSet_regularTrace : MeasurableSet {f : ℚ → ℕ | RegularTrace f} :=
  measurableSet_finiteOscillation.inter measurableSet_rationalRightCompatible

theorem regularTrace_decode_isCadlag {f : ℚ → ℕ} (hf : RegularTrace f) :
    IsCadlag (rightDecode f) := finiteOscillation_decode_isCadlag hf.1

theorem regularTrace_decode_rat {f : ℚ → ℕ} (hf : RegularTrace f) (q : ℚ) :
    rightDecode f (q : ℝ) = f q := rightDecode_eq_of_rightValue (hf.2 q)

theorem cadlag_ratTrace_compatible {g : ℝ → ℕ} (hg : IsCadlag g) :
    RationalRightCompatible (fun q : ℚ => g (q : ℝ)) :=
  fun q => rightValue_ratTrace hg.isRightContinuous (q : ℝ)

/-- Around each point a discrete càdlàg function is continuous except possibly
at that point: both one-sided limits are eventually constant. -/
theorem cadlag_local_continuous_except {g : ℝ → ℕ} (hg : IsCadlag g) (t : ℝ) :
    ∃ l r : ℝ, l < t ∧ t < r ∧
      ∀ s ∈ Ioo l r, s ≠ t → ContinuousAt g s := by
  obtain ⟨n, hn⟩ := hg.tendsto_nhdsLT t
  rw [nhds_discrete, tendsto_pure] at hn
  obtain ⟨l, hlt, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  have he : ∀ᶠ s in 𝓝[>] t, g s = g t := by
    have h := hg.isRightContinuous t
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at h
    exact h
  obtain ⟨r, htr, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨l, r, hlt, htr, fun s hs hst => ?_⟩
  rcases lt_or_gt_of_ne hst with hst | hts
  · have heq : ∀ᶠ u in 𝓝 s, g u = g s := by
      filter_upwards [Ioo_mem_nhds hs.1 hst] with u hu
      exact (hl hu).trans (hl ⟨hs.1, hst⟩).symm
    exact Filter.EventuallyEq.tendsto heq
  · have heq : ∀ᶠ u in 𝓝 s, g u = g s := by
      filter_upwards [Ioo_mem_nhds hts hs.2] with u hu
      exact (hr hu).trans (hr ⟨hts, hs.2⟩).symm
    exact Filter.EventuallyEq.tendsto heq

                                                                           
                                                                                  
theorem cadlag_finite_exceptional {g : ℝ → ℕ} (hg : IsCadlag g) (a b : ℝ) :
    ∃ S : Finset ℝ, ∀ t ∈ Icc a b, t ∉ S → ContinuousAt g t := by
  choose l r hlt htr hc using cadlag_local_continuous_except hg
  obtain ⟨S, hS⟩ := (isCompact_Icc : IsCompact (Icc a b)).elim_finite_subcover
    (fun t => Ioo (l t) (r t)) (fun _ => isOpen_Ioo) (by
      intro t ht
      exact mem_iUnion.mpr ⟨t, hlt t, htr t⟩)
  refine ⟨S, fun t ht htS => ?_⟩
  obtain ⟨s, hsS, hts⟩ := mem_iUnion₂.mp (hS ht)
  exact hc s t hts (fun h => htS (h ▸ hsS))

/-- A finite exceptional set must meet any interval whose endpoint values
differ, because continuous maps from intervals to a discrete space are constant. -/
theorem value_ne_exists_exceptional {g : ℝ → ℕ} {a b p q : ℝ} {S : Finset ℝ}
    (hc : ∀ t ∈ Icc a b, t ∉ S → ContinuousAt g t)
    (hp : a ≤ p) (hq : q ≤ b) (hpq : p < q) (hne : g p ≠ g q) :
    ∃ d ∈ S, p ≤ d ∧ d ≤ q := by
  by_contra hn
  have hcont : ContinuousOn g (Icc p q) := by
    intro t ht
    apply (hc t ⟨hp.trans ht.1, ht.2.trans hq⟩ ?_).continuousWithinAt
    intro htS
    exact hn ⟨t, htS, ht⟩
  exact hne (isPreconnected_Icc.constant hcont ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩)

                                                                              
def cutRank (S : Finset ℝ) (t : ℝ) : ℕ :=
  (S.filter (fun d => d < t)).card + (S.filter (fun d => d ≤ t)).card

theorem cutRank_le (S : Finset ℝ) (t : ℝ) : cutRank S t ≤ 2 * S.card := by
  have h₁ := Finset.card_le_card (Finset.filter_subset (fun d => d < t) S)
  have h₂ := Finset.card_le_card (Finset.filter_subset (fun d => d ≤ t) S)
  dsimp only [cutRank]
  omega

theorem cutRank_lt_of_cut {S : Finset ℝ} {p q : ℝ} (hpq : p < q)
    (hcut : ∃ d ∈ S, p ≤ d ∧ d ≤ q) : cutRank S p < cutRank S q := by
  have hlt : S.filter (fun d => d < p) ⊆ S.filter (fun d => d < q) := by
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.trans hpq⟩
  have hle : S.filter (fun d => d ≤ p) ⊆ S.filter (fun d => d ≤ q) := by
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.trans hpq.le⟩
  obtain ⟨d, hdS, hpd, hdq⟩ := hcut
  by_cases hdp : d = p
  · subst d
    have hne : S.filter (fun d => d < p) ≠ S.filter (fun d => d < q) := by
      intro heq
      have hmem : p ∈ S.filter (fun d => d < q) := Finset.mem_filter.mpr ⟨hdS, hpq⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2.false
    have hc₁ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hlt, hne⟩)
    have hc₂ := Finset.card_le_card hle
    dsimp only [cutRank]
    omega
  · have hpd' : p < d := lt_of_le_of_ne hpd (Ne.symm hdp)
    have hne : S.filter (fun d => d ≤ p) ≠ S.filter (fun d => d ≤ q) := by
      intro heq
      have hmem : d ∈ S.filter (fun d => d ≤ q) := Finset.mem_filter.mpr ⟨hdS, hdq⟩
      rw [← heq] at hmem
      exact (not_le_of_gt hpd') (Finset.mem_filter.mp hmem).2
    have hc₁ := Finset.card_le_card hlt
    have hc₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hle, hne⟩)
    dsimp only [cutRank]
    omega

/-- Every genuine discrete càdlàg path has finitely many oscillations on
compact intervals. This counts changes, not merely its finite range. -/
theorem cadlag_ratTrace_finiteOscillation {g : ℝ → ℕ} (hg : IsCadlag g) :
    FiniteOscillation (fun q : ℚ => g (q : ℝ)) := by
  intro a b
  obtain ⟨S, hc⟩ := cadlag_finite_exceptional hg (a : ℝ) (b : ℝ)
  refine ⟨2 * S.card + 1, fun l hl hb => ?_⟩
  let code : ℚ → Fin (2 * S.card + 1) :=
    fun q => ⟨cutRank S (q : ℝ), Nat.lt_succ_of_le (cutRank_le S (q : ℝ))⟩
  have hcode : List.IsChain (fun p q => code p < code q) l := by
    apply hl.imp_of_mem_imp
    intro p q hp hq hpq
    change cutRank S (p : ℝ) < cutRank S (q : ℝ)
    apply cutRank_lt_of_cut (by exact_mod_cast hpq.1)
    apply value_ne_exists_exceptional hc
      (by exact_mod_cast (hb p hp).1) (by exact_mod_cast (hb q hq).2)
      (by exact_mod_cast hpq.1) hpq.2
  have hmap : List.IsChain (· < ·) (l.map code) := (List.isChain_map code).mpr hcode
  have hnodup : (l.map code).Nodup := (List.isChain_iff_pairwise.mp hmap).nodup
  have hlen := hnodup.length_le_card
  simpa only [List.length_map, Fintype.card_fin] using hlen

theorem cadlag_ratTrace_regular {g : ℝ → ℕ} (hg : IsCadlag g) :
    RegularTrace (fun q : ℚ => g (q : ℝ)) :=
  ⟨cadlag_ratTrace_finiteOscillation hg, cadlag_ratTrace_compatible hg⟩

/-- Exact globally measurable rational-trace criterion for the existence of a
natural-valued càdlàg extension with all rational coordinates preserved. -/
theorem regularTrace_iff_exists_cadlag (f : ℚ → ℕ) :
    RegularTrace f ↔ ∃ g : ℝ → ℕ, IsCadlag g ∧ ∀ q : ℚ, g (q : ℝ) = f q := by
  constructor
  · intro hf
    exact ⟨rightDecode f, regularTrace_decode_isCadlag hf, regularTrace_decode_rat hf⟩
  · rintro ⟨g, hg, htrace⟩
    have he : f = fun q : ℚ => g (q : ℝ) := by funext q; exact (htrace q).symm
    rw [he]
    exact cadlag_ratTrace_regular hg

theorem regularTrace_iff_existsUnique_cadlag (f : ℚ → ℕ) :
    RegularTrace f ↔ ∃! g : ℝ → ℕ, IsCadlag g ∧ ∀ q : ℚ, g (q : ℝ) = f q := by
  constructor
  · intro hf
    refine ⟨rightDecode f,
      ⟨regularTrace_decode_isCadlag hf, regularTrace_decode_rat hf⟩, ?_⟩
    intro g hg
    exact cadlag_ext_rat hg.1 (regularTrace_decode_isCadlag hf)
      (fun q => (hg.2 q).trans (regularTrace_decode_rat hf q).symm)
  · rintro ⟨g, hg, _⟩
    exact (regularTrace_iff_exists_cadlag f).mpr ⟨g, hg⟩

                                                                         
                                                                         
                                                               
abbrev CadlagSpace := {g : ℝ → ℕ // IsCadlag g}

def eval (t : ℝ) (g : CadlagSpace) : ℕ := g.val t

theorem measurable_eval (t : ℝ) : Measurable (eval t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

/-- A concrete total function decoder, constant zero on irregular traces. -/
def decodeFunction (f : ℚ → ℕ) (t : ℝ) : ℕ :=
  if RegularTrace f then rightDecode f t else 0

theorem decodeFunction_isCadlag (f : ℚ → ℕ) : IsCadlag (decodeFunction f) := by
  by_cases h : RegularTrace f
  · have he : decodeFunction f = rightDecode f := by
      funext t; exact ite_eq_left h
    rw [he]
    exact regularTrace_decode_isCadlag h
  · have he : decodeFunction f = fun _ => 0 := by
      funext t; exact ite_eq_right h
    rw [he]
    exact IsCadlag.const

/-- Total actual path-valued decoder. Irregular traces receive constant zero. -/
def decodePath (f : ℚ → ℕ) : CadlagSpace :=
  ⟨decodeFunction f, decodeFunction_isCadlag f⟩

theorem measurable_decodePath : Measurable decodePath := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact (measurable_rightDecode t).ite measurableSet_regularTrace measurable_const

def rationalTrace (g : CadlagSpace) : ℚ → ℕ := fun q => eval (q : ℝ) g

theorem measurable_rationalTrace : Measurable rationalTrace :=
  Measurable.of_eval (fun q => measurable_eval (q : ℝ))

theorem decodePath_rationalTrace (g : CadlagSpace) : decodePath (rationalTrace g) = g := by
  apply Subtype.ext
  funext t
  have hr : RegularTrace (rationalTrace g) := cadlag_ratTrace_regular g.property
  simp only [decodePath, decodeFunction, ite_eq_left hr]
  exact rightDecode_cadlag_ratTrace g.property t

theorem rationalTrace_decodePath {f : ℚ → ℕ} (hf : RegularTrace f) :
    rationalTrace (decodePath f) = f := by
  funext q
  change decodeFunction f (q : ℝ) = f q
  rw [decodeFunction, ite_eq_left hf]
  exact regularTrace_decode_rat hf q

/-- Conditional preservation of the whole rational trace law, not merely its
one-time marginals. The support premise names the explicit Borel criterion. -/
theorem map_decodePath_rationalTrace (μ : Measure (ℚ → ℕ))
    (hμ : ∀ᵐ f ∂μ, RegularTrace f) :
    (μ.map decodePath).map rationalTrace = μ := by
  rw [Measure.map_map measurable_rationalTrace measurable_decodePath]
  have he : rationalTrace ∘ decodePath =ᵐ[μ] id := by
    filter_upwards [hμ] with f hf
    exact rationalTrace_decodePath hf
  rw [Measure.map_congr he, Measure.map_id]

/-- Every genuine càdlàg path is recovered; this holds without a measure or
support hypothesis on the path side. -/
theorem map_rationalTrace_decodePath (μ : Measure CadlagSpace) :
    (μ.map rationalTrace).map decodePath = μ := by
  rw [Measure.map_map measurable_decodePath measurable_rationalTrace]
  have he : decodePath ∘ rationalTrace = id := by
    funext g
    exact decodePath_rationalTrace g
  rw [he, Measure.map_id]

#print axioms measurableSet_finiteOscillation
#print axioms finiteOscillation_goodTrace
#print axioms finiteOscillation_decode_isCadlag
#print axioms measurableSet_regularTrace
#print axioms cadlag_ratTrace_finiteOscillation
#print axioms regularTrace_iff_existsUnique_cadlag
#print axioms measurable_decodePath
#print axioms decodePath_rationalTrace
#print axioms map_decodePath_rationalTrace
#print axioms map_rationalTrace_decodePath
end KM.DiscreteCadlagOscillation
