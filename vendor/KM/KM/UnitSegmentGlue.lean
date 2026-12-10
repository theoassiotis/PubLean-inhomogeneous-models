module
public import KM.PathSpace
public import Mathlib.Algebra.Order.Floor.Semiring

                                                                      
                                                                       
                                                                           
                                                                     

                                                                         
                                                     
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KM.UnitSegmentGlue
variable {α : Type*} [TopologicalSpace α]

                                                                    
                                                    
def glue (f : ℕ → PathSpace.Space α) (t : ℝ) : α :=
  if 0 ≤ t then (f ⌊t⌋₊).val (t-(⌊t⌋₊ : ℝ)) else (f 0).val 0

theorem glue_before (f : ℕ → PathSpace.Space α) (t : ℝ) (ht : t < 0) :
    glue f t=(f 0).val 0 := ite_eq_right (not_le.mpr ht)

@[simp] theorem glue_natCast (f : ℕ → PathSpace.Space α) (k : ℕ) :
    glue f (k : ℝ)=(f k).val 0 := by simp only [glue,Nat.cast_nonneg,ite_true,Nat.floor_natCast,sub_self]

theorem glue_in_unit (f : ℕ → PathSpace.Space α) (k : ℕ) (u : ℝ)
    (hu : 0 ≤ u) (hu1 : u < 1) : glue f ((k : ℝ)+u)=(f k).val u := by
  have hku : 0 ≤ (k : ℝ)+u := add_nonneg (Nat.cast_nonneg _) hu
  have hf : ⌊(k : ℝ)+u⌋₊=k := (Nat.floor_eq_iff hku).mpr ⟨by linarith,by linarith⟩
  simp only [glue,ite_eq_left hku,hf,add_sub_cancel_left]

/-- Exact closed-unit restriction when adjacent actual segments match. -/
theorem glue_closed_unit (f : ℕ → PathSpace.Space α)
    (hmatch : ∀ k, (f (k+1)).val 0=(f k).val 1) (k : ℕ) (u : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) : glue f ((k : ℝ)+u)=(f k).val u := by
  rcases hu1.eq_or_lt with h | h
  · subst u
    rw [← Nat.cast_add_one,glue_natCast,hmatch]
  · exact glue_in_unit f k u hu h

private theorem shift_right (t c : ℝ) :
    Tendsto (fun v : ℝ => v-c) (𝓝[>] t) (𝓝[>] (t-c)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact sub_lt_sub_right hv c

private theorem shift_left (t c : ℝ) :
    Tendsto (fun v : ℝ => v-c) (𝓝[<] t) (𝓝[<] (t-c)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact sub_lt_sub_right hv c

theorem glue_isCadlag (f : ℕ → PathSpace.Space α) : IsCadlag (glue f) := by
  constructor
  · intro t
    by_cases ht : 0 ≤ t
    · let n := ⌊t⌋₊
      have hn : (n : ℝ) ≤ t := Nat.floor_le ht
      have htn : t < (n : ℝ)+1 := Nat.lt_floor_add_one t
      have he : glue f =ᶠ[𝓝[>] t] (fun v => (f n).val (v-(n : ℝ))) := by
        filter_upwards [(show ∀ᶠ v in 𝓝 t, v < (n : ℝ)+1 from Iio_mem_nhds htn).filter_mono
          nhdsWithin_le_nhds,self_mem_nhdsWithin]
          with v hv htv
        have hv0 : 0 ≤ v := ht.trans htv.le
        have hf : ⌊v⌋₊=n := (Nat.floor_eq_iff hv0).mpr ⟨hn.trans htv.le,hv⟩
        simp only [glue,ite_eq_left hv0,hf]
      have hcr : Tendsto (f n).val (𝓝[>] (t-(n : ℝ))) (𝓝 ((f n).val (t-(n : ℝ)))) :=
        (f n).property.isRightContinuous (t-(n : ℝ))
      have hc := hcr.comp (shift_right t n)
      change Tendsto (glue f) (𝓝[>] t) (𝓝 (glue f t))
      have hv : glue f t=(f n).val (t-(n : ℝ)) := ite_eq_left ht
      rw [hv]
      exact hc.congr' he.symm
    · have ht0 : t < 0 := not_le.mp ht
      have he : glue f =ᶠ[𝓝[>] t] (fun _ => (f 0).val 0) := by
        filter_upwards [(show ∀ᶠ v in 𝓝 t, v < 0 from Iio_mem_nhds ht0).filter_mono
          nhdsWithin_le_nhds] with v hv
        exact glue_before f v hv
      change Tendsto (glue f) (𝓝[>] t) (𝓝 (glue f t))
      rw [glue_before f t ht0]
      exact tendsto_const_nhds.congr' he.symm
  · intro t
    by_cases ht : 0 < t
    · let n := ⌈t⌉₊-1
      have hcpos : ⌈t⌉₊ ≠ 0 := (Nat.ceil_pos.mpr ht).ne'
      have hceil := (Nat.ceil_eq_iff hcpos).mp (rfl : ⌈t⌉₊=⌈t⌉₊)
      have hn : (n : ℝ) < t := hceil.1
      have hnt : t ≤ (n : ℝ)+1 := by
        have hnat : n+1=⌈t⌉₊ := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hcpos)
        have heq : (n : ℝ)+1=(⌈t⌉₊ : ℝ) := by exact_mod_cast hnat
        rw [heq]
        exact hceil.2
      have he : glue f =ᶠ[𝓝[<] t] (fun v => (f n).val (v-(n : ℝ))) := by
        filter_upwards [(show ∀ᶠ v in 𝓝 t, (n : ℝ) < v from Ioi_mem_nhds hn).filter_mono
          nhdsWithin_le_nhds,self_mem_nhdsWithin]
          with v hv hvt
        have hv0 : 0 ≤ v := (Nat.cast_nonneg n).trans hv.le
        have hf : ⌊v⌋₊=n := (Nat.floor_eq_iff hv0).mpr ⟨hv.le,hvt.trans_le hnt⟩
        simp only [glue,ite_eq_left hv0,hf]
      obtain ⟨a,ha⟩ := (f n).property.tendsto_nhdsLT (t-(n : ℝ))
      exact ⟨a,(ha.comp (shift_left t n)).congr' he.symm⟩
    · have ht0 : t ≤ 0 := not_lt.mp ht
      refine ⟨(f 0).val 0,?_⟩
      have he : glue f =ᶠ[𝓝[<] t] (fun _ => (f 0).val 0) := by
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact glue_before f v (hv.trans_le ht0)
      exact tendsto_const_nhds.congr' he.symm

theorem glue_measurable [MeasurableSpace α] (t : ℝ) :
    Measurable (fun f : ℕ → PathSpace.Space α => glue f t) := by
  by_cases ht : 0 ≤ t
  · simpa only [glue,ite_eq_left ht,Function.comp_def,PathSpace.eval] using
      (PathSpace.measurable_eval (t-(⌊t⌋₊ : ℝ))).comp (measurable_pi_apply ⌊t⌋₊)
  · simpa only [glue,ite_eq_right ht,Function.comp_def,PathSpace.eval] using
      (PathSpace.measurable_eval (α := α) 0).comp (measurable_pi_apply (0 : ℕ))

def pathMap (f : ℕ → PathSpace.Space α) : PathSpace.Space α := ⟨glue f,glue_isCadlag f⟩

theorem pathMap_measurable [MeasurableSpace α] : Measurable (pathMap (α := α)) :=
  (Measurable.of_eval fun t => glue_measurable t).subtype_mk

end KM.UnitSegmentGlue
