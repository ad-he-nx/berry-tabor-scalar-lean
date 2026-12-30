module

public import BerryTabor.MatchingParameter
public import BerryTabor.JetBase

@[expose] public section


/-!
# Uniform estimates for the response to an affine perturbation

Joint continuity on a compact family gives one bound for the full first
and second derivatives. Parameter derivatives are restrictions of these
derivatives to a coordinate subspace. The cutoff is only in the action
variable, so it leaves parameter differentiability intact everywhere.
-/

noncomputable section

namespace BerryTabor.Jet

open Filter MeasureTheory Set Topology Probe
open scoped ContDiff
open Rare.Box (Point core)
open Matching.Parameter (partial_apply partial_second partial_mixed partial_continuous contract)

variable {d : ℕ}

theorem Bounds.mono {Y : Point d → Parameters d → ℝ} {D E : ℝ} (h : Bounds Y D)
    (hle : D ≤ E) : Bounds Y E where
  correction := h.correction
  jacobian := h.jacobian
  regular x := ⟨(h.regular x).nonneg.trans hle, (h.regular x).smooth,
    fun w hw => ((h.regular x).first w hw).trans hle,
    fun w hw => ((h.regular x).second w hw).trans hle⟩
  size x hx w hw := (h.size x hx w hw).trans hle
  lip x hx y hy w hw := (h.lip x hx y hy w hw).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  mixed x hx y hy w hw := (h.mixed x hx y hy w hw).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

namespace Estimate

variable {f : Params d → ℝ} {x : Point d}

theorem on_cube (hx : x ∈ core 0 1) : cut f x = fun w => f (x,w) :=
  funext fun _ => indicator_of_mem hx _

theorem off_cube (hx : x ∉ core 0 1) : cut f x = 0 :=
  funext fun _ => indicator_of_notMem hx _

def support (d : ℕ) : Set (Params d) := Prod.fst ⁻¹' core 0 1

theorem correction (hf : ContDiff ℝ ∞ f) : Measurable (Function.uncurry (cut f)) := by
  have he : Function.uncurry (cut f) = (support d).indicator f := by
    funext p
    by_cases h : p.1 ∈ core 0 1
    · rw [Function.uncurry,on_cube h,indicator_of_mem (show p ∈ support d from h)]
    · rw [Function.uncurry,off_cube h,indicator_of_notMem (show p ∉ support d from h)]
      rfl
  rw [he]
  exact hf.continuous.measurable.indicator (measurable_fst measurableSet_Icc)

theorem jacobian (hf : ContDiff ℝ ∞ f) :
    Measurable (fun z : Params d => fderiv ℝ (cut f z.1) z.2) := by
  have he : (fun z : Params d => fderiv ℝ (cut f z.1) z.2) =
      (support d).indicator (fun z => fderiv ℝ (fun w => f (z.1,w)) z.2) := by
    funext p
    by_cases h : p.1 ∈ core 0 1
    · rw [on_cube h,indicator_of_mem (show p ∈ support d from h)]
    · rw [off_cube h,indicator_of_notMem (show p ∉ support d from h),fderiv_zero]
      rfl
  rw [he]
  exact (partial_continuous hf).measurable.indicator (measurable_fst measurableSet_Icc)

def box (d : ℕ) : Set (Params d) :=
  core 0 1 ×ˢ Icc (fun _ => -1) (fun _ => 1)

theorem convex (d : ℕ) : Convex ℝ (box d) := (convex_Icc _ _).prod (convex_Icc _ _)

theorem prod_norm (x y : Point d) (w : Parameters d) :
    ‖(y,w) - (x,w)‖ = ‖y - x‖ := by
  simp [Prod.norm_def]

theorem of_derivatives (hf : ContDiff ℝ ∞ f) {D : ℝ} (hD : 0 ≤ D)
    (h₀ : ∀ p ∈ box d, ‖f p‖ ≤ D) (h₁ : ∀ p ∈ box d, ‖fderiv ℝ f p‖ ≤ D)
    (h₂ : ∀ p ∈ box d, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ D) :
    Bounds (cut f) D where
  correction := correction hf
  jacobian := jacobian hf
  regular x := by
    by_cases hx : x ∈ core 0 1
    · rw [on_cube hx]
      refine ⟨hD,(hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),?_,?_⟩
      · intro w hw
        rw [partial_apply hf]
        exact (contract _).trans (h₁ (x,w) ⟨hx,hw⟩)
      · exact fun w hw => (partial_second hf x w).trans (h₂ (x,w) ⟨hx,hw⟩)
    · rw [off_cube hx]
      exact ⟨hD,contDiff_const,fun _ _ => by simpa using hD,
        fun _ _ => by
          rw [fderiv_zero,fderiv_zero]
          change ‖(0 : Parameters d →L[ℝ] Parameters d →L[ℝ] ℝ)‖ ≤ D
          exact (norm_zero (E := Parameters d →L[ℝ] Parameters d →L[ℝ] ℝ)).trans_le hD⟩
  size x hx w hw := by
    rw [on_cube hx,← Real.norm_eq_abs]
    exact h₀ (x,w) ⟨hx,hw⟩
  lip x hx y hy w hw := by
    rw [on_cube hx,on_cube hy,← Real.norm_eq_abs,← prod_norm x y w]
    exact (convex d).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z) h₁ ⟨hx,hw⟩ ⟨hy,hw⟩
  mixed x hx y hy w hw := by
    rw [on_cube hx,on_cube hy,← prod_norm x y w]
    have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact (partial_mixed hf x y w).trans ((convex d).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable one_ne_zero z) h₂ ⟨hx,hw⟩ ⟨hy,hw⟩)

end Estimate

theorem bounds {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {Y : Z → Params d → ℝ}
    (hs : ∀ z, ContDiff ℝ ∞ (Y z)) (hj : Cube.Joint Y) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z, Bounds (cut (Y z)) D := by
  let S : Set (Z × Params d) := univ ×ˢ Estimate.box d
  have hc : IsCompact S := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hj.continuous.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hj.derivative.continuous.continuousOn
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hj.derivative.derivative.continuous.continuousOn
  let D := max 0 (max A (max B C))
  have hD : 0 ≤ D := le_max_left _ _
  have ha : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc' : C ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨D,hD,fun z => Estimate.of_derivatives (hs z) hD ?_ ?_ ?_⟩
  · exact fun p hp => (hA (z,p) ⟨mem_univ _,hp⟩).trans ha
  · exact fun p hp => (hB (z,p) ⟨mem_univ _,hp⟩).trans hb
  · exact fun p hp => (hC (z,p) ⟨mem_univ _,hp⟩).trans hc'

end BerryTabor.Jet
