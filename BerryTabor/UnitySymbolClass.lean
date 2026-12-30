module

public import BerryTabor.DivisionWindowBound
public import BerryTabor.PhysicalSymbolLaw

@[expose] public section


/-!
# Joint smooth symbol estimates in physical coordinates

For the localization of an elliptic scalar operator it suffices to bound
every joint derivative by the original weight. One additional momentum
derivative must gain one power of momentum. This formulation also controls
the Taylor remainder in the semiclassical parameter.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}


def momentumInclusion (d : ℕ) : E d →L[ℝ] Left.Data d :=
  (ContinuousLinearMap.inr ℝ ℝ (PhasePoint d)).comp (ContinuousLinearMap.inr ℝ (E d) (E d))

structure JointBounds (a : ℝ → PhasePoint d → ℂ) (δ r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry a)
  estimate : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 δ, ∀ w : PhasePoint d,
    ‖iteratedFDeriv ℝ n (uncurry a) (h,w)‖ ≤ C * symbolWeight r (coord d w.2)

structure ClassicalEstimates (W : ChartWindow P) (a : ℝ → PhasePoint d → ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  elliptic : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ x ∈ tsupport W.ρ.val, ∀ ξ,
      symbolWeight r (coord d ξ) ≤ C * ((a 0 (x,ξ)).re + c)
  uniform : ∃ δ : ℝ, 0 < δ ∧ JointBounds a δ r ∧
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 δ, ∀ w : PhasePoint d,
      ‖(fderiv ℝ (iteratedFDeriv ℝ n (uncurry a)) (h,w)).comp (momentumInclusion d)‖ ≤
        C * symbolWeight (r-1) (coord d w.2)

namespace JointBounds

theorem poly (d : ℕ) (hr : 0 < r) :
    ∃ k : ℕ, ∀ ξ : E d, symbolWeight r (coord d ξ) ≤ (1+‖ξ‖)^k := by
  obtain ⟨k,hk⟩ := exists_nat_gt r
  refine ⟨k,fun ξ => ?_⟩
  have he : bracket (coord d ξ) ≤ 1+‖ξ‖ := by
    rw [bracket,ContinuousLinearEquiv.symm_apply_apply]
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [norm_nonneg ξ]
  have hu := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1+‖ξ‖ from le_add_of_nonneg_right (norm_nonneg _)) hk.le
  rw [Real.rpow_natCast] at hu
  exact (Real.rpow_le_rpow (bracket_pos _).le he hr.le).trans hu

variable (ha : JointBounds a δ r)

include ha

theorem smooth_slices (h : ℝ) : ContDiff ℝ ∞ (a h) :=
  ha.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_h (w : PhasePoint d) : ContDiff ℝ ∞ (fun h => a h w) :=
  ha.smooth.comp (contDiff_id.prodMk contDiff_const)

theorem growth (hr : 0 < r) {h : ℝ} (hh : h ∈ Icc 0 δ) : HasTemperateGrowth (a h) := by
  obtain ⟨k,hk⟩ := poly d hr
  refine ⟨ha.smooth_slices h,fun n => ?_⟩
  obtain ⟨C,hC,hc⟩ := ha.estimate n
  let L := ContinuousLinearMap.inr ℝ ℝ (PhasePoint d)
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => L)
  refine ⟨k,‖A‖*C,fun w => ?_⟩
  have hs : ContDiff ℝ ∞ (fun z => uncurry a (z+(h,0))) :=
    ha.smooth.comp (contDiff_id.add contDiff_const)
  have he : a h = (fun z => uncurry a (z+(h,0))) ∘ L := by
    funext w
    change _ = uncurry a ((0,w)+(h,0))
    simp
  rw [he,L.iteratedFDeriv_comp_right hs _ (by simp),iteratedFDeriv_comp_add_right,
    show L w + (h,0) = (h,w) by change (0,w)+(h,0) = _; simp,mul_assoc]
  apply (A.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hc _ hh w).trans (mul_le_mul_of_nonneg_left ((hk w.2).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_snd_le _) _) _)) hC)

end JointBounds
end BerryTabor.Canonical.Unity
