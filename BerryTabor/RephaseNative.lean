module

public import BerryTabor.RephaseChart

@[expose] public section


/-! # Conversion back to the original configuration chart -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d} {L R : Set (Input d)}
    {w : E d → ℂ} {A C : Input d → ℂ}

theorem chart_restrict {e : Map d} {x : Input d} (hx : x ∈ (chart e).source)
    (hr : R ∈ 𝓝 (chart e x)) :
    ∃ U ∈ 𝓝 x, U ⊆ (chart e).source ∧ chart e '' U ⊆ R := by
  have hc : ContinuousAt (chart e) x :=
    (chart e).continuousOn.continuousAt ((chart e).open_source.mem_nhds hx)
  exact ⟨_,inter_mem ((chart e).open_source.mem_nhds hx) (hc hr),
    inter_subset_left,image_subset_iff.mpr inter_subset_right⟩

namespace Base
variable (B : Base F w)

theorem at_source (hf : Change q p Q P a F) (hx : q a ∈ B.e.source) :
    chart B.e (sourcePoint q Q P s a) = focus Q P s a := by
  rw [chart_apply,sourcePoint,focus]
  simp only [B.agrees hx,hf.lifted.self_of_nhds.1]

theorem unmove {v : E d × E d} {x : E d} (hx : x ∈ B.e.source)
    (A : Input d → ℂ) (h : ℝ) :
    w x * move B.e.symm B.back A (h,F x,v) = A (h,x,v) := by
  rw [← B.agrees hx, move_inside (show B.e (x) ∈ B.e.symm.source from B.e.map_source hx)]
  simp only [back,B.e.left_inv hx]
  rw [← mul_assoc,mul_inv_cancel₀ (B.unit x hx),one_mul]

theorem unmove_zero (ha : tsupport A ⊆ (chart B.e).target)
    (he : ∀ y : Point d, C (0,y) = move B.e w A (0,y))
    (y : Point d) :
    move B.e.symm B.back C (0,y) = A (0,y) := by
  by_cases hy : y.1 ∈ B.e.target
  · have hx := B.e.map_target hy
    rw [move_inside (show y.1 ∈ B.e.symm.source from hy)]
    simp only [he]
    rw [move_inside (show B.e.symm y.1 ∈ B.e.source from hx)]
    simp only [back,B.e.right_inv hy,Prod.mk.eta]
    rw [← mul_assoc,inv_mul_cancel₀ (B.unit _ hx),one_mul]
  rw [move_outside (show y.1 ∉ B.e.symm.source from hy)]
  exact (image_eq_zero_of_notMem_tsupport (fun h => hy (chart_target.mp (ha h)))).symm

theorem emit_right (S : E d × E d → ℝ) (s : ℝ) (C : Input d → ℂ) (h : ℝ)
    (J x : E d) (hx : x ∈ B.e.source) :
    emit (moved F S s) C h J x = w x * state S s (move B.e.symm B.back C) h J (F x) := by
  rw [emit,state,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [Left.wave,Left.wave,← mul_assoc,B.unmove hx]
  rfl

theorem push_right (hC : ContDiff ℝ ∞ C) (hc : HasCompactSupport C)
    (hi : tsupport C ⊆ (chart B.e).source) (hr : chart B.e '' tsupport C ⊆ R) :
    ContDiff ℝ ∞ (move B.e.symm B.back C) ∧ HasCompactSupport (move B.e.symm B.back C) ∧
      tsupport (move B.e.symm B.back C) ⊆ R := by
  obtain ⟨h,hk,hs⟩ := move_regular (e := B.e.symm) B.inverse B.back_smooth hC hc
    (by rwa [chart_symm])
  rw [chart_symm,OpenPartialHomeomorph.symm_symm] at hs
  exact ⟨h,hk,hs.trans hr⟩

end Base
end BerryTabor.Canonical.Transport.Rephase
