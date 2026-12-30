module

public import BerryTabor.TestApplied

@[expose] public section


/-! # The cut operator at each positive scale is a continuous test-symbol map -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Test
open Stationary MeasureTheory Set Topology Filter ContDiffMapSupportedIn
open scoped FourierTransform Distributions ContDiff BoundedContinuousFunction
variable {d n : ℕ} {S : TopologicalSpace.Compacts (Left.Data d)} {h : ℝ}

variable (hh : 0 < h) (i : Fin n)
variable (u : Amp d)

theorem term_add (b c : Symbols n S) (s : E d) :
    Plane.term (smooth_part i (b+c)) (compact_part i (b+c)) hh u s =
      Plane.term (smooth_part i b) (compact_part i b) hh u s +
        Plane.term (smooth_part i c) (compact_part i c) hh u s := by
  simp only [Plane.term,← smul_add]
  congr 1
  apply Lp.ext
  filter_upwards [leaf_ae hh i (b+c) s,Lp.coeFn_add (leaf hh i b s) (leaf hh i c s),
    leaf_ae hh i b s,leaf_ae hh i c s] with x hx hy hz ht
  change leaf hh i (b+c) s x = (leaf hh i b s + leaf hh i c s) x
  rw [hx,hy,Pi.add_apply,hz,ht]
  simp [Plane.profile,part,add_mul]

theorem term_smul (t : ℝ) (b : Symbols n S) (s : E d) :
    Plane.term (smooth_part i (t • b)) (compact_part i (t • b)) hh u s =
      t • Plane.term (smooth_part i b) (compact_part i b) hh u s := by
  simp only [Plane.term,smul_comm t ((𝓕 u) s)]
  congr 1
  apply Lp.ext
  filter_upwards [leaf_ae hh i (t • b) s,Lp.coeFn_smul t (leaf hh i b s),
    leaf_ae hh i b s] with x hx hy hz
  change leaf hh i (t • b) s x = (t • leaf hh i b s) x
  rw [hx,hy,Pi.smul_apply,hz]
  simp [Plane.profile,part,mul_assoc]

def mapping (S : TopologicalSpace.Compacts (Left.Data d)) : Symbols n S →ₗ[ℝ] PhysicalSpace d where
  toFun b := applyTest hh i b u
  map_add' b c := by
    unfold applyTest
    simp_rw [term_add]
    exact integral_add (Plane.integrable_term _ _ _ _) (Plane.integrable_term _ _ _ _)
  map_smul' t b := by
    unfold applyTest
    simp_rw [term_smul]
    exact integral_smul _ _

def continuousMap (S : TopologicalSpace.Compacts (Left.Data d)) :
    Symbols n S →L[ℝ] PhysicalSpace d where
  toLinearMap := mapping hh i u S
  cont := by
    refine continuous_of_continuousAt_zero (mapping hh i u S) ?_
    obtain ⟨C,hC⟩ := estimate hh i S u
    have hc : Continuous (fun b : Symbols n S => ‖toBoundedContinuousFunctionCLM ℝ b‖ * C) :=
      (toBoundedContinuousFunctionCLM ℝ).continuous.norm.mul continuous_const
    rw [ContinuousAt,map_zero]
    apply squeeze_zero_norm' (.of_forall hC)
    simpa only [map_zero,norm_zero,zero_mul] using hc.tendsto 0

end BerryTabor.Canonical.Transport.Test
