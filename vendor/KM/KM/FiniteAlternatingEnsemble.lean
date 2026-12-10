module

public import KM.CanonicalGibbsLaw
public import KM.GibbsDeterminantalDensity
public import KM.UpIntertwining
public import KM.BlockBorder
public import DetStructures.EynardMehta.TestPoints

   
                                                        

                                                                          
                                                                             
                                                                        
                                                                       
                             

                                                                      
                                                                           
                                                                           
                                                                          
                  

                                                                    
                                                                            
                                                                            
                                                                
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped BigOperators ENNReal
namespace KM.FiniteAlternatingEnsemble
open DetStructures.EynardMehta

abbrev FiniteRow (m B : ℕ) := FiniteConfiguration m B

/-- Real coordinates followed by the initial consecutive distinct dummy IDs.
The physical row has `m` real particles and the augmented row has rank `r`. -/
def paddedValues {B Q m r : ℕ} (hm : m ≤ r) (hq : r - m ≤ Q)
    (x : FiniteRow m B) (i : Fin r) : Fin (B + Q) :=
  if hi : i.val < m then
    ⟨(x.val ⟨i.val, hi⟩).val, by have := (x.val ⟨i.val, hi⟩).isLt; omega⟩
  else ⟨B + (i.val - m), by have := i.isLt; omega⟩

theorem paddedValues_strictMono {B Q m r : ℕ} (hm : m ≤ r) (hq : r - m ≤ Q)
    (x : FiniteRow m B) : StrictMono (paddedValues hm hq x) := by
  intro i j hij
  change (paddedValues hm hq x i).val < (paddedValues hm hq x j).val
  dsimp only [paddedValues]
  split_ifs with hi hj
  · exact x.property (show (⟨i.val, hi⟩ : Fin m) < ⟨j.val, hj⟩ from hij)
  · change (x.val ⟨i.val, hi⟩).val < B + (j.val - m)
    have hx := (x.val ⟨i.val, hi⟩).isLt
    omega
  · omega
  · change B + (i.val - m) < B + (j.val - m)
    have := i.isLt
    have := j.isLt
    change i.val < j.val at hij
    omega

def pad {B Q m r : ℕ} (hm : m ≤ r) (hq : r - m ≤ Q)
    (x : FiniteRow m B) : FiniteRow r (B + Q) :=
  ⟨paddedValues hm hq x, paddedValues_strictMono hm hq x⟩

@[simp] theorem pad_real {B Q m r : ℕ} (hm : m ≤ r) (hq : r - m ≤ Q)
    (x : FiniteRow m B) (i : Fin m) :
    (pad hm hq x).val (Fin.castLE hm i) = Fin.castAdd Q (x.val i) := by
  apply Fin.ext
  simp [pad, paddedValues, i.isLt]

@[simp] theorem pad_virtual {B Q m r : ℕ} (hm : m ≤ r) (hq : r - m ≤ Q)
    (x : FiniteRow m B) (j : Fin (r - m)) :
    ((pad hm hq x).val ⟨m + j.val, by have := j.isLt; omega⟩).val = B + j.val := by
  simp [pad, paddedValues]

/-- Padding written with explicit real and dummy counts. -/
def padRow {B Q m : ℕ} (q : ℕ) (hq : q ≤ Q) (x : FiniteRow m B) :
    FiniteRow (m + q) (B + Q) :=
  pad (by omega) (by omega) x

@[simp] theorem padRow_left {B Q m q : ℕ} (hq : q ≤ Q) (x : FiniteRow m B) (i : Fin m) :
    (padRow q hq x).val (Fin.castAdd q i) = Fin.castAdd Q (x.val i) := by
  apply Fin.ext
  simp [padRow, pad, paddedValues, i.isLt]

@[simp] theorem padRow_right {B Q m q : ℕ} (hq : q ≤ Q) (x : FiniteRow m B) (i : Fin q) :
    (padRow q hq x).val (Fin.natAdd m i) = Fin.natAdd B (Fin.castLE hq i) := by
  apply Fin.ext
  simp [padRow, pad, paddedValues]

/-- A concrete real-row transfer with fixed dummy identities and zero
real-to-dummy or dummy-to-real transfer. -/
def paddedTransfer {B Q : ℕ} (A : Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Fin (B + Q)) (Fin (B + Q)) ℝ :=
  fun a b => if ha : a.val < B then
    if hb : b.val < B then A ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
  else if a = b then 1 else 0

/-- A padded transfer minor is the real minor times a literal identity
block on the occupied dummy IDs. -/
theorem paddedTransfer_minor_det {B Q m q : ℕ} (hq : q ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x y : FiniteRow m B) :
    (Matrix.of fun i j : Fin (m + q) =>
      paddedTransfer A ((padRow q hq x).val i) ((padRow q hq y).val j)).det =
      (Matrix.of fun i j : Fin m => A (x.val i) (y.val j)).det := by
  let M : Matrix (Fin (m + q)) (Fin (m + q)) ℝ := Matrix.of fun i j =>
    paddedTransfer A ((padRow q hq x).val i) ((padRow q hq y).val j)
  have he : M.submatrix (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m + q)) finSumFinEquiv =
      Matrix.fromBlocks (Matrix.of fun i j : Fin m => A (x.val i) (y.val j)) 0 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [M, paddedTransfer, (x.val i).isLt, (y.val j).isLt]
    · have hj : ¬ B + j.val < B := by omega
      simp [M, paddedTransfer, (x.val i).isLt, hj]
    · have hi : ¬ B + i.val < B := by omega
      have hij : (Fin.natAdd B (Fin.castLE hq i)) ≠ Fin.castAdd Q (y.val j) := by
        intro h
        have hh := congrArg Fin.val h
        have hy := (y.val j).isLt
        simp only [Fin.val_natAdd, Fin.val_castLE, Fin.val_castAdd] at hh
        omega
      simp [M, paddedTransfer, hi, hij]
    · have hi : ¬ B + i.val < B := by omega
      simp [M, paddedTransfer, hi, Matrix.one_apply]
  rw [show (Matrix.of fun i j : Fin (m + q) =>
      paddedTransfer A ((padRow q hq x).val i) ((padRow q hq y).val j)).det = M.det by rfl,
    ← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m + q)),
    he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Source Same factor, in lower-row to upper-row orientation. -/
def sameReal (R : Rates) (B : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  fun a b => weight R a.val * if a ≤ b then 1 else 0

/-- Source signed Up factor `hatφ(a,b) = -hatπ(a) 1(a<b)`. -/
def upReal (R : Rates) (B : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  fun a b => -dualWeight R a.val * if a < b then 1 else 0

/-- A Same step injects exactly its new designated permanent dummy. -/
def sameInjection (B Q q : ℕ) (a : Fin (B + Q)) : ℝ :=
  if a.val = B + q then 1 else 0

/-- An Up step injects a real row. The sign compensates for moving the last
bordered row past `q` existing dummy rows. -/
def upInjection (B Q q : ℕ) (a : Fin (B + Q)) : ℝ :=
  if a.val < B then (-1 : ℝ) ^ q else 0

/-- Bottom singleton injection, with no dummy initially occupied. -/
def initialInjection (B Q : ℕ) (a : Fin (B + Q)) : ℝ :=
  if a.val < B then 1 else 0

/-- The next Same row has the same real count and one new last dummy. -/
def samePadRow {B Q m : ℕ} (q : ℕ) (hq : q + 1 ≤ Q) (x : FiniteRow m B) :
    FiniteRow ((m + q) + 1) (B + Q) := pad (by omega) (by omega) x

@[simp] theorem samePadRow_castSucc {B Q m q : ℕ} (hq : q + 1 ≤ Q)
    (x : FiniteRow m B) (i : Fin (m + q)) :
    (samePadRow q hq x).val i.castSucc = (padRow q (by omega) x).val i := by
  apply Fin.ext
  simp [samePadRow, padRow, pad, paddedValues]

@[simp] theorem samePadRow_last {B Q m q : ℕ} (hq : q + 1 ≤ Q) (x : FiniteRow m B) :
    ((samePadRow q hq x).val (Fin.last (m + q))).val = B + q := by
  have hm : ¬ m + q < m := by omega
  simp [samePadRow, pad, paddedValues, hm]

theorem padRow_lt_nextVirtual {B Q m q : ℕ} (hq : q ≤ Q) (x : FiniteRow m B)
    (i : Fin (m + q)) : ((padRow q hq x).val i).val < B + q := by
  dsimp only [padRow, pad, paddedValues]
  split_ifs with hi
  · change (x.val ⟨i.val, hi⟩).val < B + q
    have := (x.val ⟨i.val, hi⟩).isLt
    omega
  · change B + (i.val - m) < B + q
    have := i.isLt
    omega

/-- Exact Same bordered minor: the new dummy contributes one and all earlier
dummy IDs form an identity block. There is no parity or sign left implicit. -/
theorem same_virtualTransition {B Q m q : ℕ} (hq : q + 1 ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x y : FiniteRow m B) :
    virtualTransition (paddedTransfer A) (sameInjection B Q q)
      (padRow q (by omega) x) (samePadRow q hq y) =
        (Matrix.of fun i j : Fin m => A (x.val i) (y.val j)).det := by
  rw [virtualTransition, det_borderRow, Finset.sum_eq_single (Fin.last (m + q))]
  · have hs : (-1 : ℝ) ^ ((m + q) + (m + q)) = 1 := Even.neg_one_pow ⟨m + q, rfl⟩
    simp only [Fin.val_last, hs, sameInjection, samePadRow_last, ite_true, one_mul]
    simp only [Fin.succAbove_last]
    change (Matrix.of fun i j : Fin (m + q) => paddedTransfer A
      ((padRow q (by omega) x).val i) ((samePadRow q hq y).val j.castSucc)).det = _
    simp only [samePadRow_castSucc]
    exact paddedTransfer_minor_det (by omega) A x y
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    have hb := padRow_lt_nextVirtual (show q ≤ Q by omega) y j
    have hn : ((samePadRow q hq y).val j.castSucc).val ≠ B + q := by
      simpa only [samePadRow_castSucc] using hb.ne
    simp only [sameInjection, hn, ite_false, mul_zero, zero_mul]
  · simp

/-- The next Up row has one more real coordinate and the same dummy IDs. -/
def upPadRow {B Q m : ℕ} (q : ℕ) (hq : q ≤ Q) (x : FiniteRow (m + 1) B) :
    FiniteRow ((m + q) + 1) (B + Q) := pad (by omega) (by omega) x

@[simp] theorem upPadRow_real {B Q m q : ℕ} (hq : q ≤ Q)
    (x : FiniteRow (m + 1) B) (i : Fin (m + 1)) :
    (upPadRow q hq x).val (BlockBorder.realIndex m q i) = Fin.castAdd Q (x.val i) := by
  apply Fin.ext
  simp [upPadRow, pad, paddedValues, BlockBorder.realIndex, i.isLt]

@[simp] theorem upPadRow_dummy {B Q m q : ℕ} (hq : q ≤ Q)
    (x : FiniteRow (m + 1) B) (i : Fin q) :
    (upPadRow q hq x).val (BlockBorder.dummyIndex m q i) = Fin.natAdd B (Fin.castLE hq i) := by
  apply Fin.ext
  simp [upPadRow, pad, paddedValues, BlockBorder.dummyIndex,
    show ¬ m + 1 + i.val ≤ m by omega]

/-- Exact Up bordered minor, including the compensating virtual sign. -/
theorem up_virtualTransition {B Q m q : ℕ} (hq : q ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B) (y : FiniteRow (m + 1) B) :
    virtualTransition (paddedTransfer A) (upInjection B Q q)
      (padRow q hq x) (upPadRow q hq y) =
        (borderRow (Matrix.of fun i j => A (x.val i) (y.val j)) (fun _ => 1)).det := by
  let M : Matrix (Fin m) (Fin (m + 1)) ℝ := Matrix.of fun i j => A (x.val i) (y.val j)
  have hr : (paddedTransfer A).submatrix (padRow q hq x).val (upPadRow q hq y).val =
      BlockBorder.paddedRect M q := by
    ext i j
    obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m + q)).surjective i
    obtain ⟨j, rfl⟩ := (BlockBorder.columns m q).surjective j
    rcases i with i | i <;> rcases j with j | j
    · simp [M, paddedTransfer, (x.val i).isLt, (y.val j).isLt]
    · have hj : ¬ B + j.val < B := by omega
      simp [paddedTransfer, (x.val i).isLt, hj]
    · have hi : ¬ B + i.val < B := by omega
      have hij : Fin.natAdd B (Fin.castLE hq i) ≠ Fin.castAdd Q (y.val j) := by
        intro h
        have hh := congrArg Fin.val h
        have hy := (y.val j).isLt
        simp only [Fin.val_natAdd, Fin.val_castLE, Fin.val_castAdd] at hh
        omega
      simp [paddedTransfer, hi, hij]
    · have hi : ¬ B + i.val < B := by omega
      simp [paddedTransfer, hi]
  have hv : (fun j => upInjection B Q q ((upPadRow q hq y).val j)) =
      BlockBorder.paddedVector (fun _ : Fin (m + 1) => (-1 : ℝ) ^ q) q := by
    funext j
    obtain ⟨j, rfl⟩ := (BlockBorder.columns m q).surjective j
    rcases j with j | j
    · simp [upInjection, (y.val j).isLt]
    · have hj : ¬ B + j.val < B := by omega
      simp [upInjection, hj]
  rw [virtualTransition, hr, hv]
  simpa only [mul_one] using BlockBorder.det_borderRow_padded_signed M (fun _ => 1) q

/-- Physical finite rows embedded into the actual half-line chamber. -/
def realChamber (R : Rates) (hL : R.lattice = .halfLine) {m B : ℕ}
    (x : FiniteRow m B) : Chamber R.lattice m :=
  HalfLineChambers.sourceOrdered R hL ⟨fun i => (x.val i).val, x.property⟩

theorem sameReal_det_eq_link (R : Rates) (hL : R.lattice = .halfLine) {m B : ℕ}
    (x y : FiniteRow m B) :
    (Matrix.of fun i j : Fin m => sameReal R B (x.val i) (y.val j)).det =
      linkSame R (realChamber R hL y) (realChamber R hL x) := by
  rw [LinkIntertwining.linkSame_eq_det, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, sameReal, realChamber,
    HalfLineChambers.sourceOrdered_apply, HalfLineChambers.natSite_val]
  congr 1
  simp only [HalfLineChambers.natSite_le_natSite]
  rfl

theorem upReal_det_eq_link (R : Rates) (hL : R.lattice = .halfLine) {m B : ℕ}
    (x : FiniteRow m B) (y : FiniteRow (m + 1) B) :
    (borderRow (Matrix.of fun i j => upReal R B (x.val i) (y.val j)) (fun _ => 1)).det =
      linkUp R (realChamber R hL y) (realChamber R hL x) := by
  let U := (UpIntertwining.upMatrix R (realChamber R hL y) (realChamber R hL x)).transpose
  let V := borderRow (Matrix.of fun i j => upReal R B (x.val i) (y.val j)) (fun _ => 1)
  have hUV : U.det = V.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (Fin.lastCases 0 (fun i => dualWeight R (x.val i).val)) (Fin.last m) (by simp)
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [U, V, UpIntertwining.upMatrix]
    · simp only [U, V, Matrix.transpose_apply, UpIntertwining.upMatrix,
        Fin.lastCases_castSucc, borderRow_castSucc, borderRow_last, Matrix.of_apply,
        upReal, UpIntertwining.upperLink, realChamber, HalfLineChambers.sourceOrdered_apply,
        HalfLineChambers.natSite_val, mul_one]
      simp only [HalfLineChambers.natSite_le_natSite]
      by_cases h : x.val i < y.val j
      · simp [h, not_le_of_gt h]
      · simp [h, le_of_not_gt h]
  calc
    _ = U.det := hUV.symm
    _ = _ := by
      change (UpIntertwining.upMatrix R (realChamber R hL y) (realChamber R hL x)).transpose.det = _
      rw [Matrix.det_transpose, ← UpIntertwining.linkUp_eq_det]

/-- Explicit finite-model transfer and injection data for the physical
alternating levels. Transition zero only uses the initial injection. -/
def phi (R : Rates) (B Q : ℕ) (l : ℕ) :
    Matrix (Fin (B + Q)) (Fin (B + Q)) ℝ :=
  paddedTransfer (if l % 2 = 1 then sameReal R B else upReal R B)

def injection (B Q : ℕ) (l : ℕ) : Fin (B + Q) → ℝ :=
  if l = 0 then initialInjection B Q
  else if l % 2 = 1 then sameInjection B Q (l / 2)
  else upInjection B Q (l / 2)

/-- The bottom transition is exactly a real singleton injection; a dummy
singleton has zero weight. -/
theorem initial_virtualTransition {B Q : ℕ}
    (A : Matrix (Fin (B + Q)) (Fin (B + Q)) ℝ) (y : FiniteRow 0 (B + Q))
    (x : FiniteRow 1 (B + Q)) :
    virtualTransition A (initialInjection B Q) y x =
      if (x.val 0).val < B then 1 else 0 := by
  let : Unique (Fin (0 + 1)) := by
    simpa only [Nat.zero_add] using (inferInstance : Unique (Fin 1))
  rw [virtualTransition, Matrix.det_eq_elem_of_subsingleton _ (Fin.last 0), borderRow_last]
  rfl

/-- Every occupied site is real or one of exactly the first `q` dummy IDs. -/
def DummyPrefix {M r : ℕ} (B q : ℕ) (y : FiniteRow r M) : Prop :=
  (∀ j, (y.val j).val < B + q) ∧ ∀ d < q, ∃ j, (y.val j).val = B + d

private theorem paddedTransfer_late_virtual {B Q m q : ℕ} (hq : q ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B) (i : Fin (m + q))
    (b : Fin (B + Q)) (hb : B + q ≤ b.val) :
    paddedTransfer A ((padRow q hq x).val i) b = 0 := by
  have ha := padRow_lt_nextVirtual hq x i
  have hb' : ¬ b.val < B := by omega
  have hn : (padRow q hq x).val i ≠ b := by
    intro h
    have := congrArg Fin.val h
    omega
  simp [paddedTransfer, hb', hn]

/-- A nonzero transition must preserve every already occupied dummy ID;
otherwise that dummy's source row is identically zero. -/
theorem virtualTransition_preserves_dummies {B Q m q : ℕ} (hq : q ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (v : Fin (B + Q) → ℝ)
    (x : FiniteRow m B) (y : FiniteRow ((m + q) + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) v (padRow q hq x) y ≠ 0) (d : Fin q) :
    ∃ j, (y.val j).val = B + d.val := by
  by_contra he
  apply hn
  apply Matrix.det_eq_zero_of_row_eq_zero (Fin.natAdd m d).castSucc
  intro j
  simp only [borderRow_castSucc, Matrix.submatrix_apply, padRow_right]
  have hd : ¬ B + d.val < B := by omega
  have hij : Fin.natAdd B (Fin.castLE hq d) ≠ y.val j := by
    intro h
    apply he
    refine ⟨j, ?_⟩
    simpa only [Fin.val_natAdd, Fin.val_castLE] using (congrArg Fin.val h).symm
  simp [paddedTransfer, hd, hij]

/-- Exact dummy support for a nonzero Same determinant. -/
theorem same_virtualTransition_support {B Q m q : ℕ} (hq : q + 1 ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow ((m + q) + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (sameInjection B Q q) (padRow q (by omega) x) y ≠ 0) :
    DummyPrefix B (q + 1) y := by
  constructor
  · intro j
    by_contra hj
    have hj' : B + q + 1 ≤ (y.val j).val := by omega
    apply hn
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [borderRow_last, sameInjection]
      have hneq : (y.val j).val ≠ B + q := by omega
      simp [hneq]
    · simp only [borderRow_castSucc, Matrix.submatrix_apply]
      exact paddedTransfer_late_virtual (by omega) A x i (y.val j) (by omega)
  · intro d hd
    by_cases hlt : d < q
    · exact virtualTransition_preserves_dummies (by omega) A (sameInjection B Q q) x y hn ⟨d, hlt⟩
    · have heq : d = q := by omega
      subst d
      by_contra he
      apply hn
      apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last (m + q))
      intro j
      simp only [borderRow_last, sameInjection]
      have hj : (y.val j).val ≠ B + q := by intro h; exact he ⟨j, h⟩
      simp [hj]

/-- Exact dummy support for a nonzero Up determinant. The real injection
cannot create any new dummy ID. -/
theorem up_virtualTransition_support {B Q m q : ℕ} (hq : q ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow ((m + q) + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (upInjection B Q q) (padRow q hq x) y ≠ 0) :
    DummyPrefix B q y := by
  constructor
  · intro j
    by_contra hj
    have hj' : B + q ≤ (y.val j).val := by omega
    apply hn
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [borderRow_last, upInjection]
      have hneq : ¬ (y.val j).val < B := by omega
      simp [hneq]
    · simp only [borderRow_castSucc, Matrix.submatrix_apply]
      exact paddedTransfer_late_virtual hq A x i (y.val j) hj'
  · intro d hd
    exact virtualTransition_preserves_dummies hq A (upInjection B Q q) x y hn ⟨d, hd⟩

def castFiniteRow {a b M : ℕ} (h : a = b) (x : FiniteRow a M) : FiniteRow b M :=
  ⟨fun i => x.val (Fin.cast h.symm i), fun _i _j hij => x.property hij⟩

theorem pad_castFiniteRow {B Q m m' r : ℕ} (h : m = m')
    (hm : m ≤ r) (hq : r - m ≤ Q) (hm' : m' ≤ r) (hq' : r - m' ≤ Q)
    (x : FiniteRow m B) :
    pad hm' hq' (castFiniteRow h x) = pad hm hq x := by
  subst m'
  rfl

/-- Sorted rows with exactly the prescribed dummy prefix have a genuine
real-row/padding decomposition. This is a support theorem, not an assumed
representation of the ensemble. -/
theorem exists_realRow_of_dummyPrefix {B Q r q : ℕ} (hq : q ≤ Q) (hqr : q ≤ r)
    (y : FiniteRow r (B + Q)) (hy : DummyPrefix B q y) :
    ∃ x : FiniteRow (r - q) B, y = pad (by omega) (by omega) x := by
  induction q generalizing r with
  | zero =>
    have hb (i : Fin r) : (y.val i).val < B := by simpa using hy.1 i
    let x : FiniteRow r B := ⟨fun i => ⟨(y.val i).val, hb i⟩,
      fun i j h => y.property h⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp [pad, paddedValues, x, i.isLt]
  | succ q ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hq' : q ≤ Q := by omega
      have hqr' : q ≤ r := by omega
      have hlast : (y.val (Fin.last r)).val = B + q := by
        obtain ⟨j, hj⟩ := hy.2 q (by omega)
        have hle := y.property.monotone (Fin.le_last j)
        have hb := hy.1 (Fin.last r)
        change (y.val j).val ≤ (y.val (Fin.last r)).val at hle
        omega
      let z : FiniteRow r (B + Q) :=
        ⟨fun i => y.val i.castSucc, y.property.comp (fun _ _ h => h)⟩
      have hz : DummyPrefix B q z := by
        constructor
        · intro i
          have hlt := y.property (Fin.castSucc_lt_last i)
          change (y.val i.castSucc).val < (y.val (Fin.last r)).val at hlt
          change (y.val i.castSucc).val < B + q
          omega
        · intro d hd
          obtain ⟨j, hj⟩ := hy.2 d (by omega)
          have hn : j ≠ Fin.last r := by
            intro he
            rw [he, hlast] at hj
            omega
          obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hn
          exact ⟨j, hj⟩
      obtain ⟨x, hx⟩ := ih hq' hqr' z hz
      have hcount : r + 1 - (q + 1) = r - q := by omega
      change ∃ x : FiniteRow (r + 1 - (q + 1)) B, y = pad _ _ x
      refine ⟨castFiniteRow hcount.symm x, ?_⟩
      rw [pad_castFiniteRow hcount.symm (by omega) (by omega)]
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · apply Fin.ext
        have hm : ¬ r < r - q := by omega
        simp only [pad, paddedValues, Fin.val_last, hm, dite_false]
        change (y.val (Fin.last r)).val = B + (r - (r - q))
        omega
      · have hi := congrArg (fun a : FiniteRow r (B + Q) => (a.val i).val) hx
        apply Fin.ext
        change (y.val i.castSucc).val = _
        simpa only [z, pad, paddedValues, Fin.val_castSucc] using hi

theorem exists_realRow_of_dummyPrefix_count {B Q r q m : ℕ}
    (hq : q ≤ Q) (hqr : q ≤ r) (hcount : r - q = m)
    (y : FiniteRow r (B + Q)) (hy : DummyPrefix B q y) :
    ∃ x : FiniteRow m B, y = pad (by omega) (by omega) x := by
  obtain ⟨z, hz⟩ := exists_realRow_of_dummyPrefix hq hqr y hy
  refine ⟨castFiniteRow hcount z, ?_⟩
  rw [pad_castFiniteRow hcount (by omega) (by omega)]
  exact hz

/-- No non-padded Same target can have nonzero determinant weight. -/
theorem same_virtualTransition_target_padded {B Q m q : ℕ} (hq : q + 1 ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow ((m + q) + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (sameInjection B Q q) (padRow q (by omega) x) y ≠ 0) :
    ∃ z : FiniteRow m B, y = samePadRow q hq z :=
  exists_realRow_of_dummyPrefix_count hq (by omega) (by omega) y
    (same_virtualTransition_support hq A x y hn)

/-- No non-padded Up target can have nonzero determinant weight. -/
theorem up_virtualTransition_target_padded {B Q m q : ℕ} (hq : q ≤ Q)
    (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow ((m + q) + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (upInjection B Q q) (padRow q hq x) y ≠ 0) :
    ∃ z : FiniteRow (m + 1) B, y = upPadRow q hq z :=
  exists_realRow_of_dummyPrefix_count hq (by omega) (by omega) y
    (up_virtualTransition_support hq A x y hn)

private theorem same_support_general {B Q r m q : ℕ} (hr : r = m + q)
    (hq : q + 1 ≤ Q) (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow (r + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (sameInjection B Q q)
      (pad (show m ≤ r by omega) (show r - m ≤ Q by omega) x) y ≠ 0) :
    DummyPrefix B (q + 1) y := by
  subst r
  exact same_virtualTransition_support hq A x y hn

private theorem up_support_general {B Q r m q : ℕ} (hr : r = m + q)
    (hq : q ≤ Q) (A : Matrix (Fin B) (Fin B) ℝ) (x : FiniteRow m B)
    (y : FiniteRow (r + 1) (B + Q))
    (hn : virtualTransition (paddedTransfer A) (upInjection B Q q)
      (pad (show m ≤ r by omega) (show r - m ≤ Q by omega) x) y ≠ 0) :
    DummyPrefix B q y := by
  subst r
  exact up_virtualTransition_support hq A x y hn

private theorem initial_support {B Q : ℕ}
    (A : Matrix (Fin (B + Q)) (Fin (B + Q)) ℝ) (y : FiniteRow 0 (B + Q))
    (x : FiniteRow 1 (B + Q))
    (hn : virtualTransition A (initialInjection B Q) y x ≠ 0) : DummyPrefix B 0 x := by
  rw [initial_virtualTransition] at hn
  have hb : (x.val 0).val < B := by
    by_contra hb
    simp [hb] at hn
  constructor
  · intro j
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst j
    simpa using hb
  · intro d hd
    omega

/-- Every augmented level has precisely its required initial dummy prefix.
Consequently its number of real particles is `1,1,2,2,...`. -/
def PaddedChain (B Q : ℕ) : (L : ℕ) → VirtualChain (B + Q) L → Prop
  | 0, _ => True
  | L + 1, p => PaddedChain B Q L p.1 ∧ DummyPrefix B ((L + 1) / 2) p.2

/-- Nonzero actual transfer products enforce the entire physical rank
pattern, rather than merely checking it on a chosen encoded configuration. -/
theorem chainWeight_padded (R : Rates) (B Q : ℕ) (L : ℕ) (hL : L ≤ Q)
    (p : VirtualChain (B + Q) L)
    (hn : chainWeight (phi R B Q) (injection B Q) L p ≠ 0) : PaddedChain B Q L p := by
  induction L with
  | zero => trivial
  | succ L ih =>
    have hp : chainWeight (phi R B Q) (injection B Q) L p.1 ≠ 0 ∧
        virtualTransition (phi R B Q L) (injection B Q L) (chainTop (B + Q) L p.1) p.2 ≠ 0 :=
      mul_ne_zero_iff.mp hn
    have hprev := ih (by omega) p.1 hp.1
    refine ⟨hprev, ?_⟩
    cases L with
    | zero =>
      simpa only [injection, ite_true, Nat.zero_add, Nat.div_eq_of_lt (by omega : 1 < 2)] using
        initial_support (phi R B Q 0) (chainTop (B + Q) 0 p.1) p.2 hp.2
    | succ L =>
      have hs : DummyPrefix B ((L + 1) / 2) (chainTop (B + Q) (L + 1) p.1) := hprev.2
      obtain ⟨x, hx⟩ := exists_realRow_of_dummyPrefix
        (show (L + 1) / 2 ≤ Q by omega) (show (L + 1) / 2 ≤ L + 1 by omega)
        (chainTop (B + Q) (L + 1) p.1) hs
      have hstep := hp.2
      rw [hx] at hstep
      by_cases ho : (L + 1) % 2 = 1
      · simp only [phi, injection, ite_eq_right (by omega : L + 1 ≠ 0), ite_eq_left ho] at hstep
        have hz := same_support_general (show L + 1 = (L + 1 - (L + 1) / 2) + (L + 1) / 2 by omega)
          (show (L + 1) / 2 + 1 ≤ Q by omega) (sameReal R B) x p.2 hstep
        simpa only [show (L + 1 + 1) / 2 = (L + 1) / 2 + 1 by omega] using hz
      · simp only [phi, injection, ite_eq_right (by omega : L + 1 ≠ 0), ite_eq_right ho] at hstep
        have hz := up_support_general (show L + 1 = (L + 1 - (L + 1) / 2) + (L + 1) / 2 by omega)
          (show (L + 1) / 2 ≤ Q by omega) (upReal R B) x p.2 hstep
        simpa only [show (L + 1 + 1) / 2 = (L + 1) / 2 by omega] using hz

theorem chainWeight_eq_zero_of_not_padded (R : Rates) (B Q L : ℕ) (hL : L ≤ Q)
    (p : VirtualChain (B + Q) L) (hp : ¬ PaddedChain B Q L p) :
    chainWeight (phi R B Q) (injection B Q) L p = 0 := by
  by_contra hn
  exact hp (chainWeight_padded R B Q L hL p hn)

/-- The top rank in the padded chain contains exactly `rowSize L` genuine
real coordinates at physical level `L`, with every dummy explicitly appended. -/
theorem paddedChain_top_real_count {B Q L : ℕ} (hL : L + 1 ≤ Q)
    (p : VirtualChain (B + Q) (L + 1)) (hp : PaddedChain B Q (L + 1) p) :
    ∃ x : FiniteRow (rowSize L) B, p.2 = pad (by unfold rowSize; omega) (by unfold rowSize; omega) x :=
  exists_realRow_of_dummyPrefix_count (by omega) (by omega)
    (by unfold rowSize; omega) p.2 hp.2

/-- Physical finite-window tower with the actual alternating particle counts. -/
def FiniteOriginalTower (B : ℕ) : ℕ → Type
  | 0 => FiniteRow 1 B
  | n + 1 => (FiniteOriginalTower B n × FiniteRow (n + 1) B) × FiniteRow (n + 2) B

abbrev FiniteDualTower (B n : ℕ) := FiniteOriginalTower B n × FiniteRow (n + 1) B

def finiteOriginalTop (B : ℕ) : (n : ℕ) → FiniteOriginalTower B n → FiniteRow (n + 1) B
  | 0, x => x
  | _ + 1, p => p.2

def sourceOriginalTower (R : Rates) (hL : R.lattice = .halfLine) (B : ℕ) :
    (n : ℕ) → FiniteOriginalTower B n → GibbsTower.OriginalTower R n
  | 0, x => realChamber R hL x
  | n + 1, p => ((sourceOriginalTower R hL B n p.1.1, realChamber R hL p.1.2),
      realChamber R hL p.2)

def sourceDualTower (R : Rates) (hL : R.lattice = .halfLine) (B n : ℕ)
    (p : FiniteDualTower B n) : GibbsTower.DualTower R n :=
  (sourceOriginalTower R hL B n p.1, realChamber R hL p.2)

@[simp] theorem sourceOriginalTower_top (R : Rates) (hL : R.lattice = .halfLine) (B n : ℕ)
    (p : FiniteOriginalTower B n) :
    GibbsTower.originalTop R n (sourceOriginalTower R hL B n p) =
      realChamber R hL (finiteOriginalTop B n p) := by cases n <;> rfl

def castChain {a b M : ℕ} (h : a = b) (p : VirtualChain M a) : VirtualChain M b := h ▸ p

@[simp] theorem chainTop_castChain {a b M : ℕ} (h : a = b) (p : VirtualChain M a) :
    chainTop M b (castChain h p) = castFiniteRow h (chainTop M a p) := by subst b; rfl

@[simp] theorem chainWeight_castChain {a b M : ℕ} (h : a = b) (p : VirtualChain M a)
    (f : ℕ → Matrix (Fin M) (Fin M) ℝ) (v : ℕ → Fin M → ℝ) :
    chainWeight f v b (castChain h p) = chainWeight f v a p := by subst b; rfl

@[simp] theorem castFiniteRow_pad_total {B Q m r s : ℕ} (h : r = s)
    (hm : m ≤ r) (hq : r - m ≤ Q) (hm' : m ≤ s) (hq' : s - m ≤ Q) (x : FiniteRow m B) :
    castFiniteRow h (pad hm hq x) = pad hm' hq' x := by subst s; rfl

/-- Encode a physical original tower by adding a fixed dummy on every Same
step and one real particle on every Up step. -/
def encodeOriginal (B Q : ℕ) : (n : ℕ) → (2 * n + 1 ≤ Q) →
    FiniteOriginalTower B n → VirtualChain (B + Q) (2 * n + 1)
  | 0, _, x => ((), pad (Q := Q) (m := 1) (r := 1) (by omega) (by omega) x)
  | n + 1, hQ, p => castChain (a := ((2 * n + 1) + 1) + 1) (b := 2 * (n + 1) + 1) (by omega)
      ((encodeOriginal B Q n (by omega) p.1.1,
        pad (Q := Q) (m := n + 1) (r := (2 * n + 1) + 1) (by omega) (by omega) p.1.2),
        pad (Q := Q) (m := n + 2) (r := ((2 * n + 1) + 1) + 1) (by omega) (by omega) p.2)

def encodeDual (B Q n : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    VirtualChain (B + Q) (2 * n + 2) := castChain (a := (2 * n + 1) + 1) (b := 2 * n + 2) (by omega)
  (encodeOriginal B Q n (by omega) p.1,
    pad (Q := Q) (m := n + 1) (r := (2 * n + 1) + 1) (by omega) (by omega) p.2)

@[simp] theorem encodeOriginal_top (B Q n : ℕ) (hQ : 2 * n + 1 ≤ Q)
    (p : FiniteOriginalTower B n) :
    chainTop (B + Q) (2 * n + 1) (encodeOriginal B Q n hQ p) =
      pad (m := n + 1) (r := 2 * n + 1) (by omega) (by omega) (finiteOriginalTop B n p) := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases p with ⟨⟨p, y⟩, z⟩
    rw [encodeOriginal, chainTop_castChain]
    simp only [chainTop, finiteOriginalTop]
    exact castFiniteRow_pad_total _ _ _ _ _ _

@[simp] theorem encodeDual_top (B Q n : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    chainTop (B + Q) (2 * n + 2) (encodeDual B Q n hQ p) =
      pad (m := n + 1) (r := 2 * n + 2) (by omega) (by omega) p.2 := by
  rcases p with ⟨p, y⟩
  rw [encodeDual, chainTop_castChain]
  simp only [chainTop]
  exact castFiniteRow_pad_total _ _ _ _ _ _

@[simp] theorem phi_same (R : Rates) (B Q n : ℕ) :
    phi R B Q (2 * n + 1) = paddedTransfer (sameReal R B) := by
  simp only [phi, ite_eq_left (by omega : (2 * n + 1) % 2 = 1)]

@[simp] theorem phi_up (R : Rates) (B Q n : ℕ) :
    phi R B Q (2 * n + 2) = paddedTransfer (upReal R B) := by
  simp only [phi, ite_eq_right (by omega : (2 * n + 2) % 2 ≠ 1)]

@[simp] theorem injection_same (B Q n : ℕ) :
    injection B Q (2 * n + 1) = sameInjection B Q n := by
  simp only [injection, ite_eq_right (by omega : 2 * n + 1 ≠ 0),
    ite_eq_left (by omega : (2 * n + 1) % 2 = 1), show (2 * n + 1) / 2 = n by omega]

@[simp] theorem injection_up (B Q n : ℕ) :
    injection B Q (2 * n + 2) = upInjection B Q (n + 1) := by
  simp only [injection, ite_eq_right (by omega : 2 * n + 2 ≠ 0),
    ite_eq_right (by omega : (2 * n + 2) % 2 ≠ 1), show (2 * n + 2) / 2 = n + 1 by omega]

private theorem same_link_general (R : Rates) (hL : R.lattice = .halfLine)
    {B Q r m q : ℕ} (hr : r = m + q) (hq : q + 1 ≤ Q) (x y : FiniteRow m B) :
    virtualTransition (paddedTransfer (sameReal R B)) (sameInjection B Q q)
      (pad (show m ≤ r by omega) (show r - m ≤ Q by omega) x)
      (pad (show m ≤ r + 1 by omega) (show (r + 1) - m ≤ Q by omega) y) =
      linkSame R (realChamber R hL y) (realChamber R hL x) := by
  subst r
  exact (same_virtualTransition hq (sameReal R B) x y).trans (sameReal_det_eq_link R hL x y)

private theorem up_link_general (R : Rates) (hL : R.lattice = .halfLine)
    {B Q r m q : ℕ} (hr : r = m + q) (hq : q ≤ Q)
    (x : FiniteRow m B) (y : FiniteRow (m + 1) B) :
    virtualTransition (paddedTransfer (upReal R B)) (upInjection B Q q)
      (pad (show m ≤ r by omega) (show r - m ≤ Q by omega) x)
      (pad (show m + 1 ≤ r + 1 by omega) (show (r + 1) - (m + 1) ≤ Q by omega) y) =
      linkUp R (realChamber R hL y) (realChamber R hL x) := by
  subst r
  exact (up_virtualTransition hq (upReal R B) x y).trans (upReal_det_eq_link R hL x y)

/-- The encoded growing-rank determinant product is exactly the actual
original raw Gibbs link product, with every Same/Up direction retained. -/
theorem encodeOriginal_weight (R : Rates) (hL : R.lattice = .halfLine)
    (B Q n : ℕ) (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) :
    chainWeight (phi R B Q) (injection B Q) (2 * n + 1) (encodeOriginal B Q n hQ p) =
      GibbsDeterminantalDensity.originalRawWeight R n (sourceOriginalTower R hL B n p) := by
  induction n with
  | zero =>
    simp only [encodeOriginal, GibbsDeterminantalDensity.originalRawWeight,
      chainWeight, injection, ite_true]
    rw [initial_virtualTransition]
    simp [pad, paddedValues, (p.val 0).isLt]
  | succ n ih =>
    rcases p with ⟨⟨p, y⟩, z⟩
    rw [encodeOriginal, chainWeight_castChain]
    change (chainWeight (phi R B Q) (injection B Q) (2 * n + 1) (encodeOriginal B Q n _ p) *
      virtualTransition (phi R B Q (2 * n + 1)) (injection B Q (2 * n + 1))
        (chainTop (B + Q) (2 * n + 1) (encodeOriginal B Q n _ p)) _ ) *
      virtualTransition (phi R B Q ((2 * n + 1) + 1)) (injection B Q ((2 * n + 1) + 1)) _ _ = _
    rw [ih, encodeOriginal_top, phi_same, injection_same]
    simp only [chainTop]
    have hf : phi R B Q (2 * n + 1 + 1) = paddedTransfer (upReal R B) := by
      simpa only [show 2 * n + 1 + 1 = 2 * n + 2 by omega] using phi_up R B Q n
    have hv : injection B Q (2 * n + 1 + 1) = upInjection B Q (n + 1) := by
      simpa only [show 2 * n + 1 + 1 = 2 * n + 2 by omega] using injection_up B Q n
    rw [hf, hv]
    rw [same_link_general R hL (show 2 * n + 1 = (n + 1) + n by omega) (by omega),
      up_link_general R hL (show 2 * n + 1 + 1 = (n + 1) + (n + 1) by omega) (by omega)]
    simp only [sourceOriginalTower, GibbsDeterminantalDensity.originalRawWeight, sourceOriginalTower_top]
    ring

/-- Exact dual-top raw Gibbs product for the padded finite chain. -/
theorem encodeDual_weight (R : Rates) (hL : R.lattice = .halfLine)
    (B Q n : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    chainWeight (phi R B Q) (injection B Q) (2 * n + 2) (encodeDual B Q n hQ p) =
      GibbsDeterminantalDensity.dualRawWeight R n (sourceDualTower R hL B n p) := by
  rcases p with ⟨p, y⟩
  rw [encodeDual, chainWeight_castChain]
  change chainWeight (phi R B Q) (injection B Q) (2 * n + 1) (encodeOriginal B Q n _ p) *
    virtualTransition (phi R B Q (2 * n + 1)) (injection B Q (2 * n + 1))
      (chainTop (B + Q) (2 * n + 1) (encodeOriginal B Q n _ p)) _ = _
  rw [encodeOriginal_weight R hL, encodeOriginal_top, phi_same, injection_same,
    same_link_general R hL (show 2 * n + 1 = (n + 1) + n by omega) (by omega)]
  simp only [sourceDualTower, GibbsDeterminantalDensity.dualRawWeight, sourceOriginalTower_top]
  ring

/-- The terminal rows are the actual monomial spectral moments on real sites
and distinct Kronecker functions on virtual IDs. -/
def terminal (E : BoundedPaths.Environment) (dual : Bool) (w : Measure ℝ) (t : ℝ)
    (B Q m q : ℕ) : Matrix (Fin (B + Q)) (Fin (m + q)) ℝ :=
  fun a j => if _hj : j.val < m then
    if a.val < B then weight (activeRates E.rates dual) a.val *
      ∫ u, Real.exp (-t * u) * u ^ j.val * (KM.Q E.rates dual a.val).eval u ∂w
    else 0
  else if a.val = B + (j.val - m) then 1 else 0

/-- The padded terminal minor is exactly the physical monomial-moment
determinant; dummy identities add no factor. -/
theorem terminal_padded_det (E : BoundedPaths.Environment) (dual : Bool) (w : Measure ℝ)
    (t : ℝ) {B Q m q : ℕ} (hq : q ≤ Q) (x : FiniteRow m B) :
    ((terminal E dual w t B Q m q).submatrix (padRow q hq x).val id).det =
      (PackedSpectralLaw.momentMatrix E dual w t (fun i => (x.val i).val)).det := by
  let M : Matrix (Fin (m + q)) (Fin (m + q)) ℝ :=
    (terminal E dual w t B Q m q).submatrix (padRow q hq x).val id
  let A : Matrix (Fin m) (Fin m) ℝ :=
    (PackedSpectralLaw.momentMatrix E dual w t (fun i => (x.val i).val)).transpose
  have he : M.submatrix (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m + q)) finSumFinEquiv =
      Matrix.fromBlocks A 0 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [M, terminal, A, PackedSpectralLaw.momentMatrix, j.isLt, (x.val i).isLt]
    · have hj : ¬ m + j.val < m := by omega
      have hi : (x.val i).val ≠ B + j.val := by have := (x.val i).isLt; omega
      simp [M, terminal, hj, hi]
    · have hi : ¬ B + i.val < B := by omega
      simp [M, terminal, j.isLt, hi]
    · have hj : ¬ m + j.val < m := by omega
      simp [M, terminal, hj, Matrix.one_apply, Fin.ext_iff]
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m + q)),
    he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  exact Matrix.det_transpose _

/-- The canonical terminal uses the already constructed active spectral
measure, rather than an assumed biorthogonal family. -/
def canonicalTerminal (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (B Q m q : ℕ) : Matrix (Fin (B + Q)) (Fin (m + q)) ℝ :=
  terminal E dual (BoundedSpectralMeasure.activeMeasure E dual) t B Q m q

theorem canonicalTerminal_real_integrable (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (i a : ℕ) :
    Integrable (fun u => Real.exp (-t * u) * u ^ i * (Q E.rates dual a).eval u)
      (BoundedSpectralMeasure.activeMeasure E dual) :=
  PackedSpectralLaw.integrable_monomial_moment E dual
    (BoundedSpectralMeasure.active_specification E dual)
    (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual) t i a


def castTerminal {a b M : ℕ} (h : a = b) (Ψ : Matrix (Fin M) (Fin a) ℝ) :
    Matrix (Fin M) (Fin b) ℝ := fun i j => Ψ i (Fin.cast h.symm j)

@[simp] theorem castTerminal_minor {a b M : ℕ} (h : a = b)
    (Ψ : Matrix (Fin M) (Fin a) ℝ) (x : FiniteRow a M) :
    ((castTerminal h Ψ).submatrix (castFiniteRow h x).val id).det =
      (Ψ.submatrix x.val id).det := by subst b; rfl

/-- Actual original-top moment rows, with the augmented column count. -/
def originalTerminal (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :
    Matrix (Fin (B + Q)) (Fin (2 * n + 1)) ℝ :=
  castTerminal (by omega : (n + 1) + n = 2 * n + 1)
    (terminal E false (BoundedSpectralMeasure.measure E) t B Q (n + 1) n)

/-- Actual dual-top moment rows, retaining the dual spectral measure. -/
def dualTerminal (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :
    Matrix (Fin (B + Q)) (Fin (2 * n + 2)) ℝ :=
  castTerminal (by omega : (n + 1) + (n + 1) = 2 * n + 2)
    (terminal E true (BoundedSpectralMeasure.dualMeasure E) t B Q (n + 1) (n + 1))

theorem encodeOriginal_terminal (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) :
    ((originalTerminal E t B Q n).submatrix
      (chainTop (B + Q) (2 * n + 1) (encodeOriginal B Q n hQ p)).val id).det =
      (PackedSpectralLaw.momentMatrix E false (BoundedSpectralMeasure.measure E) t
        (fun i => ((finiteOriginalTop B n p).val i).val)).det := by
  rw [encodeOriginal_top]
  have hrow : pad (Q := Q) (m := n + 1) (r := 2 * n + 1) (by omega) (by omega)
      (finiteOriginalTop B n p) = castFiniteRow (by omega : (n + 1) + n = 2 * n + 1)
        (padRow n (by omega) (finiteOriginalTop B n p)) := by
    symm
    exact castFiniteRow_pad_total _ _ _ _ _ _
  rw [hrow]
  change ((castTerminal _ _).submatrix (castFiniteRow _ _).val id).det = _
  rw [castTerminal_minor]
  exact terminal_padded_det E false _ t (by omega) _

theorem encodeDual_terminal (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    ((dualTerminal E t B Q n).submatrix
      (chainTop (B + Q) (2 * n + 2) (encodeDual B Q n hQ p)).val id).det =
      (PackedSpectralLaw.momentMatrix E true (BoundedSpectralMeasure.dualMeasure E) t
        (fun i => (p.2.val i).val)).det := by
  rw [encodeDual_top]
  have hrow : pad (Q := Q) (m := n + 1) (r := 2 * n + 2) (by omega) (by omega) p.2 =
      castFiniteRow (by omega : (n + 1) + (n + 1) = 2 * n + 2)
        (padRow (n + 1) (by omega) p.2) := by
    symm
    exact castFiniteRow_pad_total _ _ _ _ _ _
  rw [hrow]
  change ((castTerminal _ _).submatrix (castFiniteRow _ _).val id).det = _
  rw [castTerminal_minor]
  exact terminal_padded_det E true _ t (by omega) _

/-- Literal unnormalized determinant product of the augmented finite chain. -/
def determinantWeight {B Q L : ℕ} (R : Rates) (Ψ : Matrix (Fin (B + Q)) (Fin L) ℝ)
    (p : VirtualChain (B + Q) L) : ℝ :=
  chainWeight (phi R B Q) (injection B Q) L p * (Ψ.submatrix (chainTop (B + Q) L p).val id).det

/-- Exact pointwise correspondence with the actual canonical original Gibbs
mass, before finite-window conditioning or partition normalization. -/
theorem encodedOriginal_canonical_mass (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) (p : FiniteOriginalTower B n) :
    CanonicalGibbsLaw.original E n t ht
      (GibbsState.originalState E.rates E.halfLine n (sourceOriginalTower E.rates E.halfLine B n p)) =
      ENNReal.ofReal (determinantWeight E.rates (originalTerminal E t B Q n)
        (encodeOriginal B Q n hQ p) / PackedPolynomial.scalar E.rates (n + 1)) := by
  rw [determinantWeight, encodeOriginal_weight E.rates E.halfLine, encodeOriginal_terminal]
  simpa only [sourceOriginalTower_top, realChamber, HalfLineChambers.toNatOrdered_sourceOrdered] using
    GibbsDeterminantalDensity.canonical_original_density E n t ht (sourceOriginalTower E.rates E.halfLine B n p)

/-- Exact pointwise correspondence with the actual canonical dual Gibbs mass. -/
theorem encodedDual_canonical_mass (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) (p : FiniteDualTower B n) :
    CanonicalGibbsLaw.dual E n t ht
      (GibbsState.dualState E.rates E.halfLine n (sourceDualTower E.rates E.halfLine B n p)) =
      ENNReal.ofReal (determinantWeight E.rates (dualTerminal E t B Q n)
        (encodeDual B Q n hQ p) / PackedPolynomial.scalar E.rates (n + 1)) := by
  rw [determinantWeight, encodeDual_weight E.rates E.halfLine, encodeDual_terminal]
  simpa only [sourceDualTower, GibbsTower.dualTop, realChamber,
    HalfLineChambers.toNatOrdered_sourceOrdered] using
    GibbsDeterminantalDensity.canonical_dual_density E n t ht (sourceDualTower E.rates E.halfLine B n p)


/-- The finite normalized determinant ensemble with the actual padded data.
Its identification with a normalized finite-window restriction requires the
separate global encoding/normalization argument. -/
def originalEnsemble (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :
    VirtualChain (B + Q) (2 * n + 1) → ℝ :=
  virtualEnsemble (phi E.rates B Q) (injection B Q) (2 * n + 1) (originalTerminal E t B Q n)

def dualEnsemble (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :
    VirtualChain (B + Q) (2 * n + 2) → ℝ :=
  virtualEnsemble (phi E.rates B Q) (injection B Q) (2 * n + 2) (dualTerminal E t B Q n)

def originalGram (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  virtualBasis (phi E.rates B Q) (injection B Q) (2 * n + 1) * originalTerminal E t B Q n

def dualGram (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ :=
  virtualBasis (phi E.rates B Q) (injection B Q) (2 * n + 2) * dualTerminal E t B Q n

/-- The actual finite resolvent/inverse-Gram kernel; no chosen biorthogonal
functions or contour expression are assumed. -/
def originalKernel (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :=
  virtualKernel (phi E.rates B Q) (injection B Q) (originalTerminal E t B Q n)

def dualKernel (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ) :=
  virtualKernel (phi E.rates B Q) (injection B Q) (dualTerminal E t B Q n)

/-- Embed a physical real test point; dummy IDs are excluded from observations. -/
def realTestPoint {B Q L : ℕ} (z : Fin L × Fin B) : LevelSite L (B + Q) :=
  (z.1, Fin.castAdd Q z.2)

theorem realTestPoint_injective (B Q L : ℕ) :
    Function.Injective (@realTestPoint B Q L) := by
  rintro ⟨l, a⟩ ⟨m, b⟩ h
  apply Prod.ext
  · exact congrArg (fun z : LevelSite L (B + Q) => z.1) h
  · apply Fin.ext
    exact congrArg (fun z : LevelSite L (B + Q) => z.2.val) h

/-- Finite inverse-Gram correlations for the explicit original padded
ensemble. The nonzero finite Gram determinant is stated explicitly. -/
theorem original_correlations (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (hZ : (originalGram E t B Q n).det ≠ 0) {k : ℕ}
    (z : Fin k → Fin (2 * n + 1) × Fin B) (hz : Function.Injective z) :
    (∑' p : VirtualChain (B + Q) (2 * n + 1),
      if ∀ i, realTestPoint (Q := Q) (z i) ∈ chainOccupied (2 * n + 1) p
      then originalEnsemble E t B Q n p else 0) =
      (Matrix.of fun i j : Fin k => originalKernel E t B Q n
        (realTestPoint (Q := Q) (z i)) (realTestPoint (Q := Q) (z j))).det :=
  virtualEnsemble_testPoints (phi E.rates B Q) (injection B Q) (originalTerminal E t B Q n)
    hZ (fun i => realTestPoint (Q := Q) (z i)) ((realTestPoint_injective B Q _).comp hz)

theorem dual_correlations (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (hZ : (dualGram E t B Q n).det ≠ 0) {k : ℕ}
    (z : Fin k → Fin (2 * n + 2) × Fin B) (hz : Function.Injective z) :
    (∑' p : VirtualChain (B + Q) (2 * n + 2),
      if ∀ i, realTestPoint (Q := Q) (z i) ∈ chainOccupied (2 * n + 2) p
      then dualEnsemble E t B Q n p else 0) =
      (Matrix.of fun i j : Fin k => dualKernel E t B Q n
        (realTestPoint (Q := Q) (z i)) (realTestPoint (Q := Q) (z j))).det :=
  virtualEnsemble_testPoints (phi E.rates B Q) (injection B Q) (dualTerminal E t B Q n)
    hZ (fun i => realTestPoint (Q := Q) (z i)) ((realTestPoint_injective B Q _).comp hz)


end KM.FiniteAlternatingEnsemble
