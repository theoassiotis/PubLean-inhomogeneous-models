module

public import InhomogeneousModels.EdgeCoordinates
public import InhomogeneousModels.RowIntertwining

/-! Scalar finite-difference powers for Proposition9.4 and support (110),
arXiv:2310.18055v2. Only the audited left inverse of Lemma9.3 is used;
the corrected opposite left composition at zero is not assumed to be an inverse. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace EdgeLinkInverse

private theorem tsum_zero_of_terms {f : ℕ → ℂ} (hf : ∀ n, f n = 0) : (∑' n, f n) = 0 := by
  simp only [hf,tsum_zero]

def differenceKernel (c : ℕ → ℂ) (x y : ℕ) : ℂ := c x * (delta x y - delta (x+1) y)

theorem compose_delta_left (F : ℕ → ℕ → ℂ) (x y : ℕ) : compose delta F x y = F x y := by
  simp [compose, delta]

theorem compose_delta_right (F : ℕ → ℕ → ℂ) (x y : ℕ) : compose F delta x y = F x y := by
  simp [compose, delta]

theorem kernelPower_one (F : ℕ → ℕ → ℂ) (x y : ℕ) : kernelPower F 1 x y = F x y := by
  exact compose_delta_right F x y

theorem kernelPower_one_eq (F : ℕ → ℕ → ℂ) : kernelPower F 1 = F := by
  funext x y
  exact kernelPower_one F x y

theorem kernelPower_zero_of_lt {F : ℕ → ℕ → ℂ}
    (hF : ∀ x y, y < x → F x y = 0) (k x y : ℕ) (hxy : y < x) :
    kernelPower F k x y = 0 := by
  induction k generalizing x with
  | zero => simp [kernelPower, delta, ne_of_gt hxy]
  | succ k ih =>
    unfold kernelPower compose
    apply tsum_zero_of_terms
    intro z
    by_cases hz : z < x
    · rw [hF x z hz, zero_mul]
    · rw [ih z (by omega), mul_zero]

theorem differencePower_zero_of_large (c : ℕ → ℂ) (k x y : ℕ) (hxy : x+k < y) :
    kernelPower (differenceKernel c) k x y = 0 := by
  induction k generalizing x with
  | zero => simp [kernelPower, delta, show x ≠ y by omega]
  | succ k ih =>
    unfold kernelPower compose
    apply tsum_zero_of_terms
    intro z
    by_cases hz : x+1 < z
    · have hD : differenceKernel c x z = 0 := by
        simp [differenceKernel, delta, show x ≠ z by omega, show x+1 ≠ z by omega]
      rw [hD,zero_mul]
    · rw [ih z (by omega),mul_zero]

theorem differencePower_zero_of_lt (c : ℕ → ℂ) (k x y : ℕ) (hxy : y < x) :
    kernelPower (differenceKernel c) k x y = 0 :=
  kernelPower_zero_of_lt (fun x y h => by
    simp [differenceKernel,delta,show x ≠ y by omega,show x+1 ≠ y by omega]) k x y hxy

theorem differencePower_mul_summable (c : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (k x y : ℕ) :
    Summable (fun z => kernelPower (differenceKernel c) k x z * F z y) :=
  summable_of_ne_finset_zero (s := Finset.range (x+k+1)) (by
    intro z hz
    rw [differencePower_zero_of_large c k x z (by have := Finset.mem_range.not.mp hz; omega),zero_mul])

theorem compose_difference_apply (c : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (x y : ℕ) :
    compose (differenceKernel c) F x y = c x * (F x y - F (x+1) y) := by
  have hs (z : ℕ) : Summable (fun n => c x * delta z n * F n y) := by
    apply (hasSum_single z (fun n hn => ?_)).summable
    simp [delta,Ne.symm hn]
  unfold compose differenceKernel
  simp only [mul_sub,sub_mul]
  rw [(hs x).tsum_sub (hs (x+1))]
  simp [delta]

/-- Finite support (110) justifies applying any inverse power to an arbitrary
kernel; this step rearranges only finitely supported rows. -/
theorem compose_differencePower_succ (c : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (k x y : ℕ) :
    compose (kernelPower (differenceKernel c) (k+1)) F x y =
      c x * (compose (kernelPower (differenceKernel c) k) F x y -
        compose (kernelPower (differenceKernel c) k) F (x+1) y) := by
  have he (z : ℕ) : kernelPower (differenceKernel c) (k+1) x z =
      c x * (kernelPower (differenceKernel c) k x z - kernelPower (differenceKernel c) k (x+1) z) :=
    compose_difference_apply c _ x z
  unfold compose
  simp_rw [he,mul_sub,sub_mul,mul_assoc]
  rw [((differencePower_mul_summable c F k x y).mul_left (c x)).tsum_sub
    ((differencePower_mul_summable c F k (x+1) y).mul_left (c x)),tsum_mul_left,tsum_mul_left]


theorem differencePower_cancel_succ (c : ℕ → ℂ) (F : ℕ → ℕ → ℂ)
    (hrec : ∀ q x y, compose (differenceKernel c) (kernelPower F (q+1)) x y = kernelPower F q x y)
    (p q x y : ℕ) :
    compose (kernelPower (differenceKernel c) (p+1)) (kernelPower F (q+1)) x y =
      compose (kernelPower (differenceKernel c) p) (kernelPower F q) x y := by
  induction p generalizing x with
  | zero =>
    change compose (kernelPower (differenceKernel c) 1) (kernelPower F (q+1)) x y =
      compose delta (kernelPower F q) x y
    rw [kernelPower_one_eq,compose_delta_left]
    exact hrec q x y
  | succ p ih =>
    rw [compose_differencePower_succ c (kernelPower F (q+1)) (p+1) x y,
      compose_differencePower_succ c (kernelPower F q) p x y,ih x,ih (x+1)]

/-- Successive one-sided scalar cancellations, with their actual finite
support justification, produce the source signed-power matrix entries. -/
theorem differencePower_compose_power (c : ℕ → ℂ) (F : ℕ → ℕ → ℂ)
    (hrec : ∀ q x y, compose (differenceKernel c) (kernelPower F (q+1)) x y = kernelPower F q x y)
    (p q x y : ℕ) :
    compose (kernelPower (differenceKernel c) p) (kernelPower F q) x y =
      if p ≤ q then kernelPower F (q-p) x y else kernelPower (differenceKernel c) (p-q) x y := by
  induction p generalizing q with
  | zero => simp [kernelPower,compose_delta_left]
  | succ p ih =>
    cases q with
    | zero => simp [kernelPower,compose_delta_right]
    | succ q =>
      rw [differencePower_cancel_succ c F hrec]
      simpa only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub] using ih q

@[simp] theorem differenceKernel_right (a : Rates) :
    differenceKernel (fun x => (a.atSite x : ℂ)) = psiRightInv a := rfl

@[simp] theorem differenceKernel_left (a : Rates) :
    differenceKernel (fun x => -(a.atSite x : ℂ)) = psiLeftInv a := by
  funext x y
  simp only [differenceKernel,psiLeftInv]
  ring

theorem rightPower_zero_of_lt (a : Rates) (k x y : ℕ) (hxy : y < x) :
    kernelPower (psiRight a) k x y = 0 :=
  kernelPower_zero_of_lt (fun x y h => by simp [psiRight,not_le.mpr h]) k x y hxy

theorem leftPower_zero_of_gt (a : Rates) (k x y : ℕ) (hxy : x < y) :
    kernelPower (psiLeft a) k x y = 0 := by
  induction k generalizing x with
  | zero => simp [kernelPower,delta,ne_of_lt hxy]
  | succ k ih =>
    unfold kernelPower compose
    apply tsum_zero_of_terms
    intro z
    by_cases hz : z < x
    · rw [ih z (by omega),mul_zero]
    · simp [psiLeft,hz]

theorem leftPower_succ_zero_of_le (a : Rates) (k x y : ℕ) (hxy : x ≤ y) :
    kernelPower (psiLeft a) (k+1) x y = 0 := by
  unfold kernelPower compose
  apply tsum_zero_of_terms
  intro z
  by_cases hz : z < x
  · rw [leftPower_zero_of_gt a k z y (by omega),mul_zero]
  · simp [psiLeft,hz]

/-- The right difference of the forward power telescopes. The sums are
finite at the terminal site, so the half-line boundary causes no term. -/
theorem right_inverse_power_step (a : Rates) (q x y : ℕ) :
    compose (psiRightInv a) (kernelPower (psiRight a) (q+1)) x y =
      kernelPower (psiRight a) q x y := by
  have hs (u : ℕ) : Summable (fun z => psiRight a u z * kernelPower (psiRight a) q z y) :=
    summable_of_ne_finset_zero (s := Finset.range (y+1)) (by
      intro z hz
      rw [rightPower_zero_of_lt a q z y (by have := Finset.mem_range.not.mp hz; omega),mul_zero])
  rw [compose_psiRightInv_apply]
  simp only [kernelPower,compose]
  rw [← (hs x).tsum_sub (hs (x+1)),tsum_eq_single x]
  · simp [psiRight,a.atSite_ne_zero]
  · intro z hz
    by_cases hxz : x ≤ z
    · have hxz' : x+1 ≤ z := by omega
      simp [psiRight,hxz,hxz']
    · have hxz' : ¬x+1 ≤ z := by omega
      simp [psiRight,hxz,hxz']

/-- The forward left difference telescopes with the strict left order
kernel. This uses the actual left-inverse orientation from Lemma9.3. -/
theorem left_inverse_power_step (a : Rates) (q x y : ℕ) :
    compose (psiLeftInv a) (kernelPower (psiLeft a) (q+1)) x y =
      kernelPower (psiLeft a) q x y := by
  have hs (u : ℕ) : Summable (fun z => psiLeft a u z * kernelPower (psiLeft a) q z y) :=
    summable_of_ne_finset_zero (s := Finset.range u) (by
      intro z hz
      simp [psiLeft,show ¬z<u from Finset.mem_range.not.mp hz])
  rw [compose_psiLeftInv_apply]
  simp only [kernelPower,compose]
  rw [← (hs (x+1)).tsum_sub (hs x),tsum_eq_single x]
  · simp [psiLeft,a.atSite_ne_zero]
  · intro z hz
    by_cases hzx : z < x
    · have hzx' : z < x+1 := by omega
      simp [psiLeft,hzx,hzx']
    · have hzx' : ¬z<x+1 := by omega
      simp [psiLeft,hzx,hzx']

theorem right_power_contraction (a : Rates) (p q x y : ℕ) :
    compose (kernelPower (psiRightInv a) p) (kernelPower (psiRight a) q) x y =
      if p ≤ q then kernelPower (psiRight a) (q-p) x y else kernelPower (psiRightInv a) (p-q) x y := by
  simpa only [differenceKernel_right] using differencePower_compose_power
    (fun x => (a.atSite x : ℂ)) (psiRight a) (fun q x y => right_inverse_power_step a q x y) p q x y

theorem left_power_contraction (a : Rates) (p q x y : ℕ) :
    compose (kernelPower (psiLeftInv a) p) (kernelPower (psiLeft a) q) x y =
      if p ≤ q then kernelPower (psiLeft a) (q-p) x y else kernelPower (psiLeftInv a) (p-q) x y := by
  simpa only [differenceKernel_left] using differencePower_compose_power
    (fun x => -(a.atSite x : ℂ)) (psiLeft a)
    (fun q x y => by simpa only [differenceKernel_left] using left_inverse_power_step a q x y) p q x y


theorem rightInvPower_zero_of_large (a : Rates) (k x y : ℕ) (hxy : x+k<y) :
    kernelPower (psiRightInv a) k x y = 0 := by
  simpa only [differenceKernel_right] using differencePower_zero_of_large
    (fun x => (a.atSite x : ℂ)) k x y hxy

theorem leftInvPower_zero_of_large (a : Rates) (k x y : ℕ) (hxy : x+k<y) :
    kernelPower (psiLeftInv a) k x y = 0 := by
  simpa only [differenceKernel_left] using differencePower_zero_of_large
    (fun x => -(a.atSite x : ℂ)) k x y hxy

theorem rightInvPower_zero_of_lt (a : Rates) (k x y : ℕ) (hxy : y<x) :
    kernelPower (psiRightInv a) k x y = 0 := by
  simpa only [differenceKernel_right] using differencePower_zero_of_lt
    (fun x => (a.atSite x : ℂ)) k x y hxy

theorem leftInvPower_zero_of_lt (a : Rates) (k x y : ℕ) (hxy : y<x) :
    kernelPower (psiLeftInv a) k x y = 0 := by
  simpa only [differenceKernel_left] using differencePower_zero_of_lt
    (fun x => -(a.atSite x : ℂ)) k x y hxy

end EdgeLinkInverse
end InhomogeneousModels
