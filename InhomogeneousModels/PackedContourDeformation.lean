module

public import InhomogeneousModels.PackedKernelBirth

@[expose] public section

open Set Metric
open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

private theorem differentiableOn_inverseProduct (nodes : List ℂ) {U : Set ℂ}
    (havoid : ∀ b ∈ nodes, b ∉ U) :
    DifferentiableOn ℂ (inverseProduct nodes) U := by
  induction nodes with
  | nil =>
    change DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) U
    exact differentiableOn_const 1
  | cons b bs ih =>
    change DifferentiableOn ℂ (fun z => (z-b)⁻¹ * inverseProduct bs z) U
    have hsub : DifferentiableOn ℂ (fun z : ℂ => z - b) U :=
      differentiableOn_id.sub_const b
    exact (hsub.inv (fun z hz => sub_ne_zero.mpr
      (fun h => havoid b (List.mem_cons_self) (h ▸ hz)))).mul
      (ih (fun c hc => havoid c (List.mem_cons_of_mem _ hc)))

/-- A holomorphic numerator and finitely many exterior poles give zero
by deforming to a small circle around any interior point. -/
theorem Contour.integral_mul_inverseProduct_eq_zero_of_outside (C : Contour)
    {c : ℂ} (hc : c ∈ C.inside) (nodes : List ℂ) (hout : ∀ b ∈ nodes, b ∈ C.outside)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    C.integral (fun z => f z * inverseProduct nodes z) = 0 := by
  classical
  let U : Set ℂ := (↑nodes.toFinset : Set ℂ)ᶜ
  have hU : IsOpen U := nodes.toFinset.finite_toSet.isClosed.isOpen_compl
  have hcU : c ∈ U := by
    change c ∉ (↑nodes.toFinset : Set ℂ)
    intro h
    have ho := hout c (List.mem_toFinset.mp (Finset.mem_coe.mp h))
    exact zero_ne_one (ho.2.symm.trans hc.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c hcU
  let D := circleContour c (ε / 2) (by positivity)
  have hD (b : ℂ) (hb : b ∈ nodes) : b ∈ D.outside := by
    simp only [D, circleContour_outside, mem_compl_iff, mem_closedBall]
    intro h
    have hu := hball (show b ∈ ball c ε by
      exact mem_ball.mpr (h.trans_lt (by linarith)))
    exact hu (Finset.mem_coe.mpr (List.mem_toFinset.mpr hb))
  rw [C.integral_mul_inverseProduct_eq_of_entire D nodes
    (fun b hb => ⟨(hout b hb).1, (hD b hb).1⟩)
    (fun b hb => (hout b hb).2.trans (hD b hb).2.symm) hf]
  apply D.integral_eq_zero_of_differentiableOn (convex_ball c ε) isOpen_ball
  · intro z hz
    simp only [D, circleContour_trace, mem_sphere] at hz
    exact mem_ball.mpr (hz.trans_lt (by linarith))
  · exact hf.differentiableOn.mul (differentiableOn_inverseProduct nodes
      (fun b hb h => (hball h) (Finset.mem_coe.mpr (List.mem_toFinset.mpr hb))))

private theorem eq_winding_of_outside {C D : Contour} {z : ℂ}
    (hC : z ∈ C.outside) (hD : z ∈ D.outside) :
    winding C.curve z = winding D.curve z :=
  hC.2.trans hD.2.symm

private theorem inverseProduct_zero (k : ℕ) (z : ℂ) :
    inverseProduct (List.replicate k 0) z = (z ^ k)⁻¹ := by
  simp [inverseProduct, inv_pow]

/-- Transfer a contour coefficient whose poles are the rate nodes,
zero with the indicated multiplicity, and specified exterior nodes. -/
theorem Contour.integral_div_rate_pow_mul_inverseProduct_eq (C D : Contour) (a : Rates)
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside)
    (h0C : (0 : ℂ) ∈ C.inside) (h0D : (0 : ℂ) ∈ D.inside) (n k : ℕ)
    (nodes : List ℂ) (hNodes : ∀ b ∈ nodes, b ∈ C.outside ∧ b ∈ D.outside)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    C.integral (fun z => (f z / (p a n z * z ^ k)) * inverseProduct nodes z) =
      D.integral (fun z => (f z / (p a n z * z ^ k)) * inverseProduct nodes z) := by
  let c : ℂ := ∏ j ∈ Finset.range n, -(a.atSite j : ℂ)
  let poles := (ratePoles a n ++ List.replicate k 0) ++ nodes
  have hp (z : ℂ) : (f z / (p a n z * z ^ k)) * inverseProduct nodes z =
      c * (f z * inverseProduct poles z) := by
    unfold c poles
    rw [div_eq_mul_inv, mul_inv_rev, p_inv_eq_inverseProduct, inverseProduct_append,
      inverseProduct_append, inverseProduct_zero]
    ring
  simp_rw [hp, Contour.integral_const_mul]
  congr 1
  have hpos (z : ℂ) (hz : z ∈ poles) :
      (z ∈ C.inside ∧ z ∈ D.inside) ∨ (z ∈ C.outside ∧ z ∈ D.outside) := by
    rcases List.mem_append.mp hz with h | h
    · apply Or.inl
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
        exact ⟨hC j, hD j⟩
      · have he : z = 0 := List.eq_of_mem_replicate h
        exact he ▸ ⟨h0C, h0D⟩
    · exact Or.inr (hNodes z h)
  apply C.integral_mul_inverseProduct_eq_of_entire D poles _ _ hf
  · intro z hz
    rcases hpos z hz with h | h
    · exact ⟨h.1.1, h.2.1⟩
    · exact ⟨h.1.1, h.2.1⟩
  · intro z hz
    rcases hpos z hz with h | h
    · exact h.1.2.trans h.2.2.symm
    · exact eq_winding_of_outside h.1 h.2

/-- The nonzero Bernoulli parameters supply the reciprocal poles of
the inverse symbol. -/
def bernoulliPoles (α : List ℝ) : List ℂ :=
  (α.filter (fun r => r ≠ 0)).map (fun (r : ℝ) => (r : ℂ)⁻¹)

/-- The nonzero geometric parameters supply the poles of the symbol. -/
def geometricPoles (β : List ℝ) : List ℂ :=
  (β.filter (fun r => r ≠ 0)).map (fun (r : ℝ) => -(r : ℂ)⁻¹)

private def bernoulliPoleConstant (α : List ℝ) : ℂ :=
  ((α.filter (fun r => r ≠ 0)).map (fun (r : ℝ) => -(r : ℂ)⁻¹)).prod

private def geometricPoleConstant (β : List ℝ) : ℂ :=
  ((β.filter (fun r => r ≠ 0)).map (fun (r : ℝ) => (r : ℂ)⁻¹)).prod

private def geometricPolynomial (β : List ℝ) (z : ℂ) : ℂ :=
  (β.map (fun (r : ℝ) => 1 + (r : ℂ) * z)).prod

private theorem geometricPoleFactor (β : List ℝ) (z : ℂ) :
    (β.map (fun r => geometricSymbol r z)).prod =
      geometricPoleConstant β * inverseProduct (geometricPoles β) z := by
  classical
  induction β with
  | nil => simp [geometricPoleConstant, geometricPoles]
  | cons b β ih =>
    by_cases h : b = 0
    · subst b
      simpa [geometricPoleConstant, geometricPoles, geometricSymbol] using ih
    · have hn : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      have hb : geometricSymbol b z = (b : ℂ)⁻¹ * (z - (-(b : ℂ)⁻¹))⁻¹ := by
        have he : 1 + (b : ℂ) * z = (b : ℂ) * (z - (-(b : ℂ)⁻¹)) := by
          rw [sub_neg_eq_add, mul_add, mul_inv_cancel₀ hn, add_comm]
        rw [geometricSymbol, he, mul_inv_rev, mul_comm]
      simp only [List.map_cons, List.prod_cons, geometricPoleConstant, geometricPoles,
        List.filter_cons, h, ne_eq, not_false_eq_true, decide_true, ite_true]
      change _ = (b : ℂ)⁻¹ * geometricPoleConstant β *
        ((z - (-(b : ℂ)⁻¹))⁻¹ * inverseProduct (geometricPoles β) z)
      rw [hb, ih]
      ring

private theorem bernoulliPoleFactor (α : List ℝ) (z : ℂ) :
    ((α.map (fun r => bernoulliSymbol r z)).prod)⁻¹ =
      bernoulliPoleConstant α * inverseProduct (bernoulliPoles α) z := by
  classical
  induction α with
  | nil => simp [bernoulliPoleConstant, bernoulliPoles]
  | cons b α ih =>
    by_cases h : b = 0
    · subst b
      simpa [bernoulliPoleConstant, bernoulliPoles, bernoulliSymbol] using ih
    · have hn : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      have hb : (bernoulliSymbol b z)⁻¹ = -(b : ℂ)⁻¹ * (z - (b : ℂ)⁻¹)⁻¹ := by
        have he : 1 - (b : ℂ) * z = -(b : ℂ) * (z - (b : ℂ)⁻¹) := by
          rw [mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ hn]
          ring
        rw [bernoulliSymbol, he, mul_inv_rev, inv_neg, mul_comm]
      simp only [List.map_cons, List.prod_cons, bernoulliPoleConstant, bernoulliPoles,
        List.filter_cons, h, ne_eq, not_false_eq_true, decide_true, ite_true,
        mul_inv_rev]
      change _ = -(b : ℂ)⁻¹ * bernoulliPoleConstant α *
        ((z - (b : ℂ)⁻¹)⁻¹ * inverseProduct (bernoulliPoles α) z)
      rw [hb, ih]
      ring

private theorem geometricProduct_inv (β : List ℝ) (z : ℂ) :
    ((β.map (fun r => geometricSymbol r z)).prod)⁻¹ = geometricPolynomial β z := by
  induction β with
  | nil => simp [geometricPolynomial]
  | cons b β ih =>
    rw [List.map_cons, List.prod_cons, mul_inv_rev, ih]
    change geometricPolynomial β z * ((1 + (b : ℂ) * z)⁻¹)⁻¹ =
      (1 + (b : ℂ) * z) * geometricPolynomial β z
    rw [inv_inv, mul_comm]

private theorem filter_mem_parameters {l : List ℝ} {r : ℝ}
    (h : r ∈ l.filter (fun b => b ≠ 0)) : r ∈ l ∧ r ≠ 0 := by
  simpa only [List.mem_filter, decide_eq_true_eq] using h

private theorem packedSymbol_factor (α β : List ℝ) (t : ℝ) (z : ℂ) :
    packedSymbol α β t z =
      (geometricPoleConstant β * (α.map (fun r => bernoulliSymbol r z)).prod *
        birthSymbol t z) * inverseProduct (geometricPoles β) z := by
  rw [packedSymbol, geometricPoleFactor]
  ring

private theorem packedSymbol_inv_factor (α β : List ℝ) (t : ℝ) (z : ℂ) :
    (packedSymbol α β t z)⁻¹ =
      (bernoulliPoleConstant α * geometricPolynomial β z * birthSymbol (-t) z) *
        inverseProduct (bernoulliPoles α) z := by
  have ht : (birthSymbol t z)⁻¹ = birthSymbol (-t) z := by
    simp only [birthSymbol, Complex.ofReal_neg, neg_neg, ← Complex.exp_neg]
    ring_nf
  unfold packedSymbol
  rw [mul_inv_rev, mul_inv_rev, bernoulliPoleFactor, geometricProduct_inv, ht]
  ring

private theorem differentiable_list_prod {ι : Type*} (f : ι → ℂ → ℂ) {l : List ι}
    (h : ∀ i ∈ l, Differentiable ℂ (f i)) : Differentiable ℂ (fun z => (l.map (fun i => f i z)).prod) := by
  induction l with
  | nil => simp [differentiable_const]
  | cons i is ih =>
    change Differentiable ℂ (f i * fun z => (is.map (fun j => f j z)).prod)
    exact (h i List.mem_cons_self).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem differentiable_bernoulliProduct (α : List ℝ) :
    Differentiable ℂ (fun z => (α.map (fun r => bernoulliSymbol r z)).prod) := by
  apply differentiable_list_prod bernoulliSymbol
  intro r _
  unfold bernoulliSymbol
  fun_prop

private theorem differentiable_geometricPolynomial (β : List ℝ) :
    Differentiable ℂ (geometricPolynomial β) := by
  unfold geometricPolynomial
  apply differentiable_list_prod (fun (r : ℝ) (z : ℂ) => 1 + (r : ℂ) * z)
  intro r _
  fun_prop

/-- The symbol and its reciprocal have entire numerators after removing the
finite geometric and Bernoulli pole lists, including their multiplicities. -/
theorem packedSymbol_finite_poles (α β : List ℝ) (t : ℝ) :
    ∃ F G : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ G ∧
      (∀ z, packedSymbol α β t z = F z * inverseProduct (geometricPoles β) z) ∧
      (∀ z, (packedSymbol α β t z)⁻¹ = G z * inverseProduct (bernoulliPoles α) z) := by
  refine ⟨fun z => geometricPoleConstant β * (α.map (fun r => bernoulliSymbol r z)).prod *
      birthSymbol t z,
    fun z => bernoulliPoleConstant α * geometricPolynomial β z * birthSymbol (-t) z,
    ?_, ?_, packedSymbol_factor α β t, packedSymbol_inv_factor α β t⟩
  · exact ((differentiable_const _).mul (differentiable_bernoulliProduct α)).mul
      (differentiable_birthSymbol t)
  · exact ((differentiable_const _).mul (differentiable_geometricPolynomial β)).mul
      (differentiable_birthSymbol (-t))

theorem Contour.integral_div_pow_mul_inverseProduct_eq (C D : Contour)
    (h0C : (0 : ℂ) ∈ C.inside) (h0D : (0 : ℂ) ∈ D.inside) (k : ℕ)
    (nodes : List ℂ) (hNodes : ∀ b ∈ nodes, b ∈ C.outside ∧ b ∈ D.outside)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    C.integral (fun z => (f z * inverseProduct nodes z) / z ^ k) =
      D.integral (fun z => (f z * inverseProduct nodes z) / z ^ k) := by
  let poles := nodes ++ List.replicate k 0
  have he (z : ℂ) : (f z * inverseProduct nodes z) / z ^ k = f z * inverseProduct poles z := by
    simp [poles, inverseProduct_append, inverseProduct_zero, div_eq_mul_inv, mul_assoc]
  simp_rw [he]
  apply C.integral_mul_inverseProduct_eq_of_entire D poles _ _ hf
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨(hNodes b hb).1.1, (hNodes b hb).2.1⟩
    · have he : b = 0 := List.eq_of_mem_replicate hb
      exact he ▸ ⟨h0C.1, h0D.1⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact eq_winding_of_outside (hNodes b hb).1 (hNodes b hb).2
    · have he : b = 0 := List.eq_of_mem_replicate hb
      exact he ▸ h0C.2.trans h0D.2.symm

/-- A contour enclosing zero and excluding the finite pole list computes
Taylor coefficients of the rational factor at zero. -/
theorem Contour.taylor_coefficients_mul_inverseProduct (C : Contour)
    (h0 : (0 : ℂ) ∈ C.inside) (nodes : List ℂ) (hout : ∀ b ∈ nodes, b ∈ C.outside)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    AnalyticAt ℂ (fun z => f z * inverseProduct nodes z) 0 ∧
      ∀ j : ℕ, C.integral (fun z => (f z * inverseProduct nodes z) / z ^ (j + 1)) =
        iteratedDeriv j (fun z => f z * inverseProduct nodes z) 0 / (j.factorial : ℂ) := by
  classical
  let U : Set ℂ := (↑nodes.toFinset : Set ℂ)ᶜ
  have hU : IsOpen U := nodes.toFinset.finite_toSet.isClosed.isOpen_compl
  have h0U : (0 : ℂ) ∈ U := by
    intro he
    have ho := hout 0 (List.mem_toFinset.mp (Finset.mem_coe.mp he))
    exact zero_ne_one (ho.2.symm.trans h0.2)
  let g : ℂ → ℂ := fun z => f z * inverseProduct nodes z
  have hdiff : DifferentiableOn ℂ g U := hf.differentiableOn.mul
    (differentiableOn_inverseProduct nodes (fun b hb h => h (Finset.mem_coe.mpr (List.mem_toFinset.mpr hb))))
  refine ⟨hdiff.analyticOnNhd hU 0 h0U, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hr : 0 < ε / 2 := by positivity
  let D := circleContour 0 (ε / 2) hr
  have h0D : (0 : ℂ) ∈ D.inside := by rw [circleContour_inside]; exact mem_ball_self hr
  have hcl : closedBall (0 : ℂ) (ε / 2) ⊆ U := by
    intro z hz
    exact hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
  have hD (b : ℂ) (hb : b ∈ nodes) : b ∈ D.outside := by
    rw [circleContour_outside]
    exact fun h => (hcl h) (Finset.mem_coe.mpr (List.mem_toFinset.mpr hb))
  intro j
  rw [C.integral_div_pow_mul_inverseProduct_eq D h0 h0D _ _ (fun b hb => ⟨hout b hb, hD b hb⟩) hf,
    circleContour_integral]
  have hc := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    (f := g) (c := 0) (R := ε / 2) (s := (∅ : Set ℂ)) hr j countable_empty
    (hdiff.continuousOn.mono hcl)
    (fun z hz => (hdiff z (hcl (ball_subset_closedBall hz.1))).differentiableAt
      (hU.mem_nhds (hcl (ball_subset_closedBall hz.1))))
  have he : (fun z : ℂ => (1 / (z - 0) ^ (j + 1)) • g z) =
      (fun z => g z / z ^ (j + 1)) := by
    funext z
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he] at hc
  change (∮ z in C(0, ε / 2), g z / z ^ (j + 1)) / twoPiI = _
  rw [hc]
  simp only [smul_eq_mul]
  change (twoPiI / (j.factorial : ℂ) * iteratedDeriv j g 0) / twoPiI =
    iteratedDeriv j g 0 / (j.factorial : ℂ)
  field_simp [twoPiI_ne_zero]

theorem Contour.integral_div_sub_mul_inverseProduct_zero (C : Contour)
    (h0 : (0 : ℂ) ∈ C.inside) {w : ℂ} (hw : w ∈ C.outside)
    (nodes : List ℂ) (hout : ∀ b ∈ nodes, b ∈ C.outside)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    C.integral (fun z => f z * inverseProduct nodes z / (w - z)) = 0 := by
  have he (z : ℂ) : f z * inverseProduct nodes z / (w-z) =
      (-1 : ℂ) * (f z * inverseProduct (w :: nodes) z) := by
    rw [show w-z = -(z-w) by ring, div_eq_mul_inv, inv_neg, inverseProduct_cons]
    ring
  simp_rw [he, C.integral_const_mul]
  rw [C.integral_mul_inverseProduct_eq_zero_of_outside h0 _ _ hf, mul_zero]
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hw
  · exact hout b hb

theorem geometricPoles_outside {a : Rates} {C I : Contour} {α β : List ℝ}
    (h : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β}) :
    ∀ z ∈ geometricPoles β, z ∈ C.outside := by
  intro z hz
  rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  exact h.2.2.2.2.1 r (filter_mem_parameters hr).1 (filter_mem_parameters hr).2

theorem bernoulliPoles_outside {a : Rates} {C I : Contour} {α β : List ℝ}
    (h : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β}) :
    ∀ z ∈ bernoulliPoles α, z ∈ I.outside := by
  intro z hz
  rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  exact h.2.2.2.2.2 r (filter_mem_parameters hr).1 (filter_mem_parameters hr).2

/-- The full finite mixed symbol in (11) has the same kernel on any two
Figure 4 contour pairs. The outer rate poles and each inner zero coefficient
are transferred separately after a finite geometric expansion. -/
theorem packedKernel_contour_eq {a : Rates} {C I D J : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {r | r ∈ α} {r | r ∈ β})
    (hDJ : CorrelationContours a D J {r | r ∈ α} {r | r ∈ β})
    (t : ℝ) (q r : ArraySite) :
    packedKernel a C I (packedSymbol α β t) q r =
      packedKernel a D J (packedSymbol α β t) q r := by
  let F : ℂ → ℂ := fun w =>
    (geometricPoleConstant β * (α.map (fun s => bernoulliSymbol s w)).prod *
      birthSymbol t w) * w ^ q.1.val
  let G : ℂ → ℂ := fun u =>
    p a r.2 u * (bernoulliPoleConstant α * geometricPolynomial β u * birthSymbol (-t) u)
  have hF : Differentiable ℂ F := by
    exact ((differentiable_const _ |>.mul (differentiable_bernoulliProduct α)).mul
      (differentiable_birthSymbol t)).mul (differentiable_id.pow _)
  have hG : Differentiable ℂ G := by
    exact (differentiable_p a r.2).mul
      (((differentiable_const _).mul (differentiable_geometricPolynomial β)).mul
        (differentiable_birthSymbol (-t)))
  let A : ℂ → ℂ := fun w => (F w / p a (q.2 + 1) w) * inverseProduct (geometricPoles β) w
  let B : ℂ → ℂ := fun u => G u * inverseProduct (bernoulliPoles α) u
  have hA (E : Contour) (ha : ∀ k, (a.atSite k : ℂ) ∈ E.inside)
      (hg : ∀ z ∈ geometricPoles β, z ∈ E.outside) : ContinuousOn A E.trace :=
    (hF.continuous.continuousOn.div (differentiable_p a (q.2 + 1)).continuous.continuousOn
      (fun w hw => p_ne_zero_of_ne_rates a _ (fun k _ he => (ha k).1 (he ▸ hw)))).mul
        (inverseProduct_continuousOn E _ (fun z hz => (hg z hz).1))
  have hB (E : Contour) (hb : ∀ z ∈ bernoulliPoles α, z ∈ E.outside) :
      ContinuousOn B E.trace :=
    hG.continuous.continuousOn.mul (inverseProduct_continuousOn E _ (fun z hz => (hb z hz).1))
  have hdouble (E H : Contour) :
      E.integral (fun w => H.integral (fun u =>
        (p a r.2 u * packedSymbol α β t w) / (p a (q.2 + 1) w * packedSymbol α β t u) *
          (w ^ q.1.val / u ^ r.1.val) / (w - u))) =
      E.integral (fun w => A w * H.integral (fun u => B u / u ^ r.1.val / (w - u))) := by
    apply congrArg E.integral
    funext w
    rw [← H.integral_const_mul]
    congr 1
    funext u
    dsimp [A, B, F, G]
    simp only [div_eq_mul_inv, mul_inv_rev, packedSymbol_inv_factor]
    rw [packedSymbol_factor α β t w]
    ring
  have hsum (E H : Contour) (h : CorrelationContours a E H {s | s ∈ α} {s | s ∈ β}) :
      E.integral (fun w => A w * H.integral (fun u => B u / u ^ r.1.val / (w - u))) =
      ∑ j ∈ Finset.range r.1.val, H.integral (fun u => B u / u ^ (j + 1)) *
        E.integral (fun w => (F w / (p a (q.2 + 1) w * w ^ (r.1.val - j))) *
          inverseProduct (geometricPoles β) w) := by
    rw [E.nested_integral_separate H h.2.1 h.2.2.1 h.2.2.2.1
      (hA E h.1 (geometricPoles_outside h)) (hB H (bernoulliPoles_outside h)) (fun w hw => ?_)]
    · apply Finset.sum_congr rfl
      intro j hj
      congr 1
      apply congrArg E.integral
      funext w
      simp only [A, div_eq_mul_inv, mul_inv_rev]
      ring
    · exact H.integral_div_sub_mul_inverseProduct_zero h.2.2.1 (nested_outer_trace_outside h.2.2.2.1 hw)
        _ (bernoulliPoles_outside h) hG
  unfold packedKernel
  dsimp
  rw [C.integral_div_rate_pow_eq_of_entire D a hCI.1 hDJ.1 hCI.2.1 hDJ.2.1 _ _
    (differentiable_p a r.2), hdouble, hdouble, hsum C I hCI, hsum D J hDJ]
  simp_rw [show ∀ j : ℕ, I.integral (fun u => B u / u ^ (j + 1)) =
      J.integral (fun u => B u / u ^ (j + 1)) from fun j =>
    I.integral_div_pow_mul_inverseProduct_eq J hCI.2.2.1 hDJ.2.2.1 (j + 1) _
      (fun z hz => ⟨bernoulliPoles_outside hCI z hz, bernoulliPoles_outside hDJ z hz⟩) hG]
  simp_rw [C.integral_div_rate_pow_mul_inverseProduct_eq D a hCI.1 hDJ.1 hCI.2.1 hDJ.2.1 _ _ _
    (fun z hz => ⟨geometricPoles_outside hCI z hz, geometricPoles_outside hDJ z hz⟩) hF]

end InhomogeneousModels
