module

public import BerryTabor.UnityBlending

@[expose] public section


/-! # Joint smoothness of the angular extension -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

open Stationary
variable {q : ℝ → E d → E d → ℂ} {O V : Set (E d)} {o : Point d}

namespace EuclideanEstimates

namespace Frame

variable (W : Frame V O o)


theorem smooth_lift {u : Point d → Point d → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : Point d × Point d => u z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : Point d × Point d => W.lift (u z.1) z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨t,ht⟩ := W.translate z.2
  have hh : ContDiff ℝ ∞ (fun w : Point d × Point d => W.blend (u w.1) (w.2 + t)) := by
    have hc : ContDiff ℝ ∞ (fun w : Point d × Point d => u w.1 W.center) :=
      hu.comp (contDiff_fst.prodMk contDiff_const)
    have hf : ContDiff ℝ ∞ (fun w : Point d × Point d => u w.1 (w.2+t)) :=
      hu.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
    exact hc.add ((Complex.ofRealCLM.contDiff.comp
      (W.smooth.comp (contDiff_snd.add contDiff_const))).mul (hf.sub hc))
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually ht] with w hw
  exact hw (u w.1)

theorem lift_partial {u : Point d → Point d → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : Point d × Point d => u z.1 z.2)) (n : ℕ) (y : Point d) :
    Differentiable ℝ (fun ξ => iteratedFDeriv ℝ n (W.lift (u ξ)) y) := by
  let g (w : Point d × Point d) := W.lift (u w.1) w.2
  have hg : ContDiff ℝ ∞ g := W.smooth_lift hu
  let L := ContinuousLinearMap.inr ℝ (Point d) (Point d)
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => L)
  have he : (fun ξ => iteratedFDeriv ℝ n (W.lift (u ξ)) y) =
      fun ξ => A (iteratedFDeriv ℝ n g (ξ,y)) := by
    funext ξ
    have hh : ContDiff ℝ ∞ (fun z => g (z + (ξ,0))) := hg.comp (contDiff_id.add contDiff_const)
    have hs : W.lift (u ξ) = (fun z => g (z + (ξ,0))) ∘ L := by
      funext z
      change _ = g ((0,z) + (ξ,0))
      simp [g]
    rw [hs,L.iteratedFDeriv_comp_right hh y (by simp),iteratedFDeriv_comp_add_right]
    change A (iteratedFDeriv ℝ n g ((0,y)+(ξ,0))) = _
    simp
  rw [he]
  exact A.differentiable.comp ((hg.differentiable_iteratedFDeriv (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).comp
    (differentiable_id.prodMk (differentiable_const _)))

end Frame
end EuclideanEstimates
end BerryTabor.Toroidal.FourierLocal
