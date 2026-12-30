module

public import BerryTabor.ScalarActionHessian
public import BerryTabor.MatchingProjection
public import BerryTabor.CanonicalExtension

@[expose] public section


/-!
# Absolute continuity of the energy on the regular part of an action chart

Outside a null set a preimage of a Lebesgue null target has vanishing
first derivatives. Applying the same observation to the first derivatives
forces the entire Hessian to vanish almost everywhere on this preimage.
-/
noncomputable section
namespace BerryTabor.Probe.Jets
open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

variable {d : ℕ} {D : Set (Action d)} {f : Action d → ℝ} {S : Set ℝ}

theorem projection_regular (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (i : Fin d) (hs : MeasurableSet S) (hz : volume S = 0) :
    ∀ᵐ x ∂volume.restrict D, f x ∈ S → part i f x = 0 := by
  rw [ae_iff,Measure.restrict_apply' ho.measurableSet]
  apply measure_null_of_locally_null
  intro x hx
  have hn : part i f x ≠ 0 := fun h => hx.1 (fun _ => h)
  obtain ⟨g,hg,he⟩ := Canonical.smooth_extension
    ((ho.eventually_mem hx.2).mono fun _ hy => hf.contDiffAt (ho.mem_nhds hy))
  have hm : part i g x ≠ 0 := by
    unfold part at hn ⊢
    rwa [he.fderiv_eq (𝕜 := ℝ)]
  have hu : ∀ᶠ y in 𝓝 x, g y = f y ∧ part i g y ≠ 0 :=
    he.and ((isOpen_ne_fun (smooth_part i hg).continuous continuous_const).eventually_mem hm)
  obtain ⟨r,hp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨K,-,hk⟩ := Matching.convex_projection_bound volume
    (ContinuousLinearEquiv.refl ℝ (Action d)) (hg.of_le (by simp))
    (isCompact_closedBall x r) (convex_closedBall x r) i (fun y hy => by
      rw [Pi.basisFun_apply]
      exact (hr hy).2)
  refine ⟨_,inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x hp),?_⟩
  have he' : volume (g ⁻¹' S ∩ Metric.closedBall x r) = 0 :=
    le_zero_iff.mp ((hk S hs).trans_eq (by rw [hz,mul_zero]))
  refine measure_mono_null (t := g ⁻¹' S ∩ Metric.closedBall x r) ?_ he'
  intro y hy
  refine ⟨?_,hy.2⟩
  have hy' : f y ∈ S := by_contra fun h => hy.1.1 fun hu => False.elim (h hu)
  change g y ∈ S
  exact (hr hy.2).1.symm ▸ hy'

theorem projection_null [NeZero d] (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (hh : ∀ᵐ x ∂volume.restrict D, (hessian f x).det ≠ 0)
    (hs : MeasurableSet S) (hz : volume S = 0) :
    ∀ᵐ x ∂volume.restrict D, f x ∉ S := by
  have hg (j : Fin d) : ContDiffOn ℝ ∞ (part j f) D := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact ((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const
  have h₁ := ae_all_iff.mpr (fun i => projection_regular ho hf i hs hz)
  have h₂ := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
    projection_regular ho (hg j) i (measurableSet_singleton 0) (measure_singleton _)))
  filter_upwards [hh,h₁,h₂] with x hx h1 h2
  intro hm
  have he : hessian f x = 0 := Matrix.ext fun i j => h2 i j (h1 j hm)
  exact hx (he ▸ Matrix.det_zero)

end BerryTabor.Probe.Jets
