module

public import BerryTabor.UnityVolume
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section


/-! # Change of variables on overlaps of volume charts -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}

namespace VolumeChart
variable (A B : VolumeChart m d)


def into : OpenPartialHomeomorph (E d) (E d) := A.e.symm.trans B.e

theorem mem_into {u : M} (h : u ∈ A.e.source) (k : u ∈ B.e.source) :
    A.e u ∈ (A.into B).source :=
  ⟨A.e.map_source h,show A.e.symm (A.e u) ∈ B.e.source by rwa [A.e.left_inv h]⟩

theorem into_apply (x : E d) : A.into B x = B.e (A.e.symm x) := rfl

theorem into_from {u : M} (h : u ∈ A.e.source) : A.into B (A.e u) = B.e u := by
  rw [into_apply,A.e.left_inv h]

theorem into_smooth {x : E d} (h : x ∈ (A.into B).source) :
    ContDiffAt ℝ ∞ (A.into B) x :=
  ((B.smooth _ h.2).comp x (A.back _ h.1)).contDiffAt

theorem into_back {y : E d} (h : y ∈ (A.into B).target) :
    ContDiffAt ℝ ∞ (A.into B).symm y :=
  B.into_smooth A h

def dens (x : E d) : ℝ≥0∞ := (ampSquare A.w x : ℝ≥0∞)

theorem dens_eq (x : E d) : A.dens x = ENNReal.ofReal (A.w x ^ 2) :=
  ENNReal.ofReal_coe_nnreal.symm

theorem dens_integral {s : Set (E d)} (hs : MeasurableSet s) :
    (∫⁻ x in s, A.dens x) = m (A.e ⁻¹' s ∩ A.e.source) := by
  unfold dens
  rw [← withDensity_apply _ hs,← A.density,Measure.map_apply A.measurable hs,
    Measure.restrict_apply (A.measurable hs)]

theorem same_preimage {s : Set (E d)} (hs : s ⊆ (A.into B).source) :
    A.e ⁻¹' s ∩ A.e.source = B.e ⁻¹' (A.into B '' s) ∩ B.e.source := by
  ext u
  constructor
  · rintro ⟨hx,hu⟩
    refine ⟨⟨A.e u,hx,A.into_from B hu⟩,?_⟩
    have hu' : A.e.symm (A.e u) ∈ B.e.source := (hs hx).2
    rwa [A.e.left_inv hu] at hu'
  · rintro ⟨⟨x,hx,he⟩,hu⟩
    have he' : A.e.symm x = u := B.e.injOn (hs hx).2 hu he
    rw [← he']
    exact ⟨show A.e (A.e.symm x) ∈ s by rwa [A.e.right_inv (hs hx).1],
      A.e.map_target (hs hx).1⟩

def moved (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal |(fderiv ℝ (A.into B) x).det| * B.dens (A.into B x)

theorem overlap_integral {s : Set (E d)} (hs : MeasurableSet s) (h : s ⊆ (A.into B).source) :
    (∫⁻ x in s, A.dens x) = ∫⁻ x in s, A.moved B x := by
  have hf : ∀ x ∈ s, HasFDerivWithinAt (A.into B) (fderiv ℝ (A.into B) x) s x :=
    fun x hx => ((A.into_smooth B (h hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi := (A.into B).injOn.mono h
  unfold moved
  rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf hi,
    dens_integral _ hs,dens_integral _ (measurable_image_of_fderivWithin hs hf hi),
    A.same_preimage B h]

end VolumeChart
end BerryTabor.Canonical.Unity
