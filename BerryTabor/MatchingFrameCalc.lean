module

public import BerryTabor.MatchingFrame

@[expose] public section


/-!
# Derivative and volume in an oriented chart

The longitudinal derivative of the transformed Hamiltonian is the
original derivative multiplied by the signed length. Volume is multiplied
by the unsigned d-th power of the length.
-/

noncomputable section

namespace BerryTabor.Batch.Frame

open Filter MeasureTheory Set Topology
open scoped ContDiff Pointwise ENNReal
open Rare.Box (Point core partial₀ axis)

variable {d : ℕ} (F : Frame d) {L : ℝ} {H : Point d → ℝ}

def slope (L : ℝ) : ℝ := if F.rev then -L else L

def corner (L : ℝ) : Point d := F.chart L 0

theorem chart_affine (L : ℝ) (x : Point d) :
    F.chart L x = F.corner L + F.slope L • x := by
  ext i
  simp only [chart,corner,slope,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  split <;> ring

theorem chart_deriv (L : ℝ) (x : Point d) :
    HasFDerivAt (F.chart L) (F.slope L • ContinuousLinearMap.id ℝ (Point d)) x := by
  rw [show F.chart L = fun y => F.corner L + F.slope L • y from funext (F.chart_affine L)]
  exact ((hasFDerivAt_id x).const_smul (F.slope L)).const_add (F.corner L)

theorem partial_comp (L : ℝ) (hf : ContDiff ℝ ∞ H) (x : Point d) :
    partial₀ (H ∘ F.chart L) x = F.slope L * partial₀ H (F.chart L x) := by
  have he := ((hf.differentiable (by simp) (F.chart L x)).hasFDerivAt.comp x
    (F.chart_deriv L x)).fderiv
  simp only [partial₀,he,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem increasing (hL : 0 < L) (hf : ContDiff ℝ ∞ H)
    (hp : ∀ x ∈ core F.lo L, if F.rev then partial₀ H x < 0 else 0 < partial₀ H x) :
    Cube.Increasing (H ∘ F.chart L) := by
  intro x hx
  rw [F.partial_comp L hf x]
  have ht := hp _ (F.chart_inside hL hx)
  unfold slope
  by_cases he : F.rev = true <;> simp only [he,ite_true] at ht ⊢
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hL) ht
  · exact mul_pos hL ht

theorem volume_chart (hL : 0 < L) (S : Set (Point d)) :
    volume (F.chart L '' S) = ENNReal.ofReal (L^d) * volume S := by
  have he : F.chart L '' S =
      (fun x => F.corner L + x) '' (F.slope L • S) := by
    change _ = (fun x => F.corner L + x) '' ((fun y => F.slope L • y) '' S)
    rw [Set.image_image]
    simp only [chart_affine]
  have ha : |F.slope L| = L := by
    simp [slope,abs_of_pos hL,apply_ite abs]
  rw [he,image_add_left,measure_preimage_add,Measure.addHaar_smul,abs_pow,ha]
  simp [Point]

theorem volume_restrict (hL : 0 < L) :
    volume.restrict (core F.lo L) =
      ENNReal.ofReal (L^d) • (volume.restrict (core 0 1)).map (F.chart L) := by
  ext S hS
  have hm := (F.chart_smooth L).continuous.measurable
  rw [Measure.restrict_apply hS,Measure.smul_apply,smul_eq_mul,Measure.map_apply hm hS,
    Measure.restrict_apply (hm hS), ← F.volume_chart hL, ← F.chart_preimage hL,
    ← preimage_inter]
  have hs : Function.Surjective (F.chart L) := (F.homeo hL).surjective
  rw [Set.image_preimage_eq _ hs]

theorem projection (hL : 0 < L) (hm : Measurable H) :
    (volume.restrict (core F.lo L)).map H =
      ENNReal.ofReal (L^d) • (volume.restrict (core 0 1)).map (H ∘ F.chart L) := by
  rw [F.volume_restrict hL,Measure.map_smul _ hm.aemeasurable, Measure.map_map hm
    (F.chart_smooth L).continuous.measurable]

end BerryTabor.Batch.Frame
