module

public import BerryTabor.ConcentrationJets
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


/-!
# Local frequency maps at regular points

The derivative of the frequency map has the transposed coordinate
Hessian as its matrix. Strict differentiability and the invertibility
of this matrix give a patch with estimates for the map and its inverse.
-/

noncomputable section

namespace BerryTabor.Probe.Jets

open Set Filter Topology
open scoped ContDiff NNReal

variable {d : ℕ} {f : Action d → ℝ} {x : Action d} {S T : Set (Action d)}

def frequency (f : Action d → ℝ) (x : Action d) : Action d := fun i => part i f x

def Patch (f : Action d → ℝ) (S : Set (Action d)) : Prop :=
  ∃ C D : ℝ≥0, LipschitzOnWith C (frequency f) S ∧
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D * dist (frequency f x) (frequency f y)

theorem Patch.mono (h : Patch f S) (ht : T ⊆ S) : Patch f T := by
  obtain ⟨C,D,hC,hD⟩ := h
  exact ⟨C,D,hC.mono ht,fun x hx y hy => hD x (ht hx) y (ht hy)⟩

theorem smooth_frequency (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (frequency f) :=
  contDiff_pi.mpr fun i => smooth_part i hf

theorem frequency_matrix (hf : ContDiff ℝ ∞ f) (x : Action d) :
    LinearMap.toMatrix' (fderiv ℝ (frequency f) x).toLinearMap = (hessian f x).transpose := by
  have hd (i : Fin d) : DifferentiableAt ℝ (part i f) x :=
    (smooth_part i hf).differentiable (by simp) x
  ext i j
  unfold frequency
  rw [LinearMap.toMatrix'_apply,fderiv_pi hd]
  rfl

theorem frequency_det (hf : ContDiff ℝ ∞ f) (x : Action d) :
    LinearMap.det (fderiv ℝ (frequency f) x).toLinearMap = (hessian f x).det := by
  rw [← LinearMap.det_toMatrix',frequency_matrix hf,Matrix.det_transpose]

theorem frequency_equiv (hf : ContDiff ℝ ∞ f) (hr : (hessian f x).det ≠ 0) :
    ∃ e : Action d ≃L[ℝ] Action d, HasStrictFDerivAt (frequency f) (e : Action d →L[ℝ] Action d) x := by
  let A := (fderiv ℝ (frequency f) x).toLinearMap
  have hu : IsUnit A := (LinearMap.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr ((frequency_det hf x).trans_ne hr))
  let e := (LinearEquiv.ofBijective A ((Module.End.isUnit_iff A).mp hu)).toContinuousLinearEquiv
  exact ⟨e,(smooth_frequency hf).hasStrictFDerivAt (by simp)⟩

theorem patch_of_det (hf : ContDiff ℝ ∞ f) (hr : (hessian f x).det ≠ 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Patch f U := by
  obtain ⟨e,he⟩ := frequency_equiv hf hr
  obtain ⟨S,hx,hs,hh⟩ := he.approximates_deriv_on_open_nhds
  have ha := hh.antilipschitz (e.subsingleton_or_nnnorm_symm_pos.imp_right
    (fun h => half_lt_self (inv_pos.mpr h)))
  exact ⟨S,hs,hx,_,_,fun a ha b hb => hh.lipschitz ⟨a,ha⟩ ⟨b,hb⟩,
    fun a ha' b hb => ha.le_mul_dist ⟨a,ha'⟩ ⟨b,hb⟩⟩

theorem patch (hf : ContDiff ℝ ∞ f) (hr : Regular f x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Patch f U :=
  patch_of_det hf hr.2

theorem patch_nhds (hf : ContDiff ℝ ∞ f) (hr : Regular f x) :
    ∃ U ∈ 𝓝 x, Patch f U := by
  obtain ⟨U,hu,hx,hp⟩ := patch hf hr
  exact ⟨U,hu.mem_nhds hx,hp⟩

end BerryTabor.Probe.Jets
