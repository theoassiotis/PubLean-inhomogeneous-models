module
public import DetStructures.EynardMehta.VirtualFredholm
public import DetStructures.EynardMehta.FinitePointProcess

/-! All determinantal inclusion correlations of the actual finite
increasing-particle virtual-row ensemble, with its concrete resolvent kernel. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.EynardMehta

/-- Actual occupied level-site pairs; levels use zero-based storage. -/
def chainOccupied {M : ℕ} : (N : ℕ) → VirtualChain M N → Finset (LevelSite N M)
  | 0, _ => ∅
  | n+1, q => (chainOccupied n q.1).image (fun p => (p.1.castSucc,p.2)) ∪
      Finset.univ.image (fun j : Fin (n+1) => (Fin.last n,q.2.val j))

theorem chainObservable_eq_prod {R : Type*} [CommRing R] {M : ℕ}
    (g : ℕ → Fin M → R) (N : ℕ) (q : VirtualChain M N) :
    chainObservable g N q = ∏ s ∈ chainOccupied N q, (1 + g (s.1.val+1) s.2) := by
  induction N with
  | zero => simp [chainObservable, chainOccupied]
  | succ n ih =>
    have hd : Disjoint ((chainOccupied n q.1).image (fun p => (p.1.castSucc,p.2)))
        (Finset.univ.image (fun j : Fin (n+1) => (Fin.last n,q.2.val j))) := by
      apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hs
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
      have he : p.1.castSucc = Fin.last n := congrArg Prod.fst (hp.trans hj.symm)
      exact (Fin.ne_of_lt (Fin.castSucc_lt_last p.1)) he
    have hinj₁ : Set.InjOn (fun p : LevelSite n M => (p.1.castSucc,p.2)) ↑(chainOccupied n q.1) := by
      intro p hp r hr he
      exact Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst he)) (congrArg (fun x : Fin (n+1) × Fin M => x.2) he)
    have hinj₂ : Set.InjOn (fun j : Fin (n+1) => (Fin.last n,q.2.val j)) ↑(Finset.univ : Finset (Fin (n+1))) := by
      intro i hi j hj he
      exact q.2.property.injective (congrArg Prod.snd he)
    simp only [chainOccupied, Finset.prod_union hd, Finset.prod_image hinj₁, Finset.prod_image hinj₂,
      Fin.val_castSucc, Fin.val_last, chainObservable]
    rw [ih]

/-- Extend a finite level-site multiplier by zero outside the actual levels. -/
def siteFunction {R : Type*} [Zero R] {N M : ℕ} (f : LevelSite N M → R) (k : ℕ) (y : Fin M) : R :=
  if h : 0 < k ∧ k ≤ N then f (⟨k-1, by omega⟩,y) else 0

theorem blockMultiplier_siteFunction {R : Type*} [CommRing R] {N M : ℕ}
    (f : LevelSite N M → R) : blockMultiplier (siteFunction f) = f := by
  funext s
  have h : 0 < s.1.val+1 ∧ s.1.val+1 ≤ N := by have := s.1.isLt; omega
  simp [blockMultiplier, siteFunction, h]

theorem chainObservable_siteFunction {N M : ℕ} (f : LevelSite N M → ℝ) (q : VirtualChain M N) :
    chainObservable (siteFunction f) N q = ∏ s ∈ chainOccupied N q, (1 + f s) := by
  rw [chainObservable_eq_prod]
  apply Finset.prod_congr rfl
  intro s hs
  exact congrArg (fun z => 1+z) (congrFun (blockMultiplier_siteFunction f) s)

/-- Actual finite multilevel virtual-row inclusion correlations, proved from
the chain determinant product and its block-transfer Fredholm identity. -/
theorem virtualEnsemble_correlations {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (v : ℕ → Fin M → ℝ) (Ψ : Matrix (Fin M) (Fin N) ℝ)
    (hZ : (virtualBasis φ v N * Ψ).det ≠ 0) (s : Finset (LevelSite N M)) :
    inclusionMass (virtualEnsemble φ v N Ψ) (chainOccupied N) s =
      principalMinor (virtualKernel φ v Ψ) s := by
  apply finite_process_correlations (virtualEnsemble φ v N Ψ) (chainOccupied N) (virtualKernel φ v Ψ)
  intro f
  have h := virtualEnsemble_fredholm φ v (siteFunction f) Ψ hZ
  simp_rw [chainObservable_siteFunction] at h
  rw [blockMultiplier_siteFunction] at h
  exact h

/-- A positive finite increasing-particle virtual-row ensemble is an honest
probability with its complete determinantal inclusion-correlation law. -/
theorem finite_virtual_dpp {N M : ℕ} (φ : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (v : ℕ → Fin M → ℝ) (Ψ : Matrix (Fin M) (Fin N) ℝ)
    (hZ : (virtualBasis φ v N * Ψ).det ≠ 0)
    (hnonneg : ∀ q, 0 ≤ virtualEnsemble φ v N Ψ q) :
    CountingProbability (virtualEnsemble φ v N Ψ) ∧
      ∀ s : Finset (LevelSite N M),
        (∑' q : VirtualChain M N, if s ⊆ chainOccupied N q then virtualEnsemble φ v N Ψ q else 0) =
          principalMinor (virtualKernel φ v Ψ) s := by
  refine ⟨virtualEnsemble_countingProbability φ v N Ψ hZ hnonneg, ?_⟩
  intro s
  rw [tsum_fintype]
  exact virtualEnsemble_correlations φ v Ψ hZ s

end DetStructures.EynardMehta
