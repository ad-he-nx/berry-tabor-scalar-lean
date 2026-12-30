module

public import BerryTabor.LiouvilleHessian
public import BerryTabor.LiouvilleUpper

@[expose] public section


/-! # The scalar conclusion on a manifold with a Liouville fibration

The geometry uses proper submersions, normalized projections and local
affine transitions. The analytic input is isolated in Foliation.UpperInputs.
-/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Liouville
variable [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    {n : ℕ} (A : Liouville μ W ι b (n+2))
open Parametrization (family covers)

open Toroidal

variable [IsLocallyFiniteMeasure μ] {k : ι × X → ℕ}
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem window (u : A.foliation.atlas.fixed)
    (hf : ∀ t, IsCompact (A.foliation.atlas.energy u ⁻¹' Iic t)) (a c : ℝ) (hac : a ≤ c)
    (hp : 0 < μ (A.foliation.atlas.energy u ⁻¹' Icc a c)) :
    PhaseWindow μ (A.foliation.atlas.energy u) a c := by
  have hh : μ (A.foliation.atlas.energy u ⁻¹' Icc a c) ≠ ⊤ :=
    measure_ne_top_of_subset (preimage_mono Icc_subset_Iic_self) (hf c).measure_lt_top.ne
  have hc : Continuous (A.foliation.atlas.energy u) :=
    ((A.smooth_iff _).mpr (A.foliation.atlas.decode u).smooth).continuous
  exact ⟨hc.measurable,hac,hh,ENNReal.toReal_pos hp.ne' hh,
    measure_ne_top_of_subset (preimage_mono Iio_subset_Iic_self) (hf a).measure_lt_top.ne⟩


theorem shifted (ha : A.Affine) :
    Prevalent A.foliation.atlas.shift (fun u =>
      A.Regular (A.foliation.atlas.energy u) ∧
      ((∀ t, IsCompact (A.foliation.atlas.energy u ⁻¹' Iic t)) → ∀ P : ℝ → Y →ₗ.[ℂ] Y,
        A.foliation.UpperInputs p u P →
          Prediction μ W (A.foliation.atlas.energy u) P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.foliation.upper_poisson p Y
  refine ⟨D,hD,fun u hu => ⟨A.regular (A.foliation.nondegenerate (A.affine ha) (hp u hu).1),?_⟩,hk⟩
  intro hf P hP
  obtain ⟨hr,hl,hor⟩ := (hp u hu).2 P hP
  exact prediction_of_law (A.window u hf)
    (fun a c V hw => (hl a c V hw).choose) hr hor

theorem poisson (ha : A.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Y →ₗ.[ℂ] Y,
        A.foliation.UpperInputs p (A.foliation.atlas.encode f) P →
          Prediction μ W f.val P (n+2))) := by
  have h := A.foliation.atlas.prevalent_functions (A.shifted p Y ha)
  simp only [PhaseAtlas.encode_energy] at h
  exact h

end Liouville
end BerryTabor
