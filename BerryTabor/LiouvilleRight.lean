module

public import BerryTabor.LiouvilleLaw
public import BerryTabor.RarePolarRightLaw
public import BerryTabor.MatchingLocalFourierBridge

@[expose] public section


/-! # Manifold reduction to local Fourier charts and oscillatory kernels -/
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

variable [IsLocallyFiniteMeasure μ] {k r : ι × X → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]


def RightAnalytic (u : A.foliation.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop :=
  LocalFourier μ (A.foliation.atlas.energy u) P (n+2) ∧
  ∀ a c, PhaseWindow μ (A.foliation.atlas.energy u) a c →
    A.foliation.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.foliation.RightKernels g p u P a c)

theorem shifted_right (ha : A.Affine) :
    Prevalent A.foliation.atlas.shift (fun u =>
      A.Regular (A.foliation.atlas.energy u) ∧
      ((∀ t, IsCompact (A.foliation.atlas.energy u ⁻¹' Iic t)) → ∀ P : ℝ → Y →ₗ.[ℂ] Y,
        A.RightAnalytic g p Y u P →
          Prediction μ W (A.foliation.atlas.energy u) P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.foliation.right_poisson g p Y
  refine ⟨D,hD,fun u hu => ⟨A.regular (A.foliation.nondegenerate (A.affine ha) (hp u hu).1),?_⟩,hk⟩
  intro hf P hP
  have hi : A.foliation.RightInputs g p u P := by
    refine ⟨hP.1.graph,fun _ c V _ _ => ?_,hP.2⟩
    exact hP.1.upper V ⟨1,zero_lt_one,measure_ne_top_of_subset
      (preimage_mono Icc_subset_Iic_self) (hf (c+1)).measure_lt_top.ne⟩
  obtain ⟨hr,hl,hor⟩ := (hp u hu).2 P hi
  exact prediction_of_law (A.window u hf)
    (fun a c V hw => (hl a c V hw).choose) hr hor

theorem right_poisson (ha : A.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Y →ₗ.[ℂ] Y,
        A.RightAnalytic g p Y (A.foliation.atlas.encode f) P →
          Prediction μ W f.val P (n+2))) := by
  have h := A.foliation.atlas.prevalent_functions (A.shifted_right g p Y ha)
  simp only [PhaseAtlas.encode_energy] at h
  exact h

end Liouville
end BerryTabor
