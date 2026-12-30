module

public import BerryTabor.MatchingLocalFourierUpper
public import BerryTabor.LiouvilleUpper

@[expose] public section


/-! # Supplying the local Fourier estimate in the open action-chart theorem -/
noncomputable section
namespace BerryTabor.Toroidal.LocalFourier
open MeasureTheory Set Topology Filter IntegralActions

variable {b n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {A : Foliation μ W ι b (n+2)} {k : ι → ℕ}
    {p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j)}
    {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y}

theorem upperInputs [TopologicalSpace X] [IsLocallyFiniteMeasure μ]
    (h : LocalFourier μ (A.atlas.energy u) P (n+2))
    (hf : ∀ t, IsCompact (A.atlas.energy u ⁻¹' Iic t))
    (hq : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
      A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.OpenQuantization p u P a c)) :
    A.UpperInputs p u P := by
  refine ⟨h.graph,fun _ c V _ _ => ?_,hq⟩
  exact h.upper V ⟨1,zero_lt_one,
    measure_ne_top_of_subset (preimage_mono Icc_subset_Iic_self)
      (hf (c+1)).measure_lt_top.ne⟩

end BerryTabor.Toroidal.LocalFourier
