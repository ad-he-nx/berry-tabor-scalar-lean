module

public import BerryTabor.ActionProducts
public import BerryTabor.FoliationLaw

@[expose] public section


/-! # Smooth physical backgrounds and admissible bands -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace ActionPartition
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d : ℕ} {ι T : Type*} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {W : Set X} {μ : Measure X} {ν : Measure T}

namespace ActionProducts
open Toroidal

variable [T2Space X] [CompactSpace T] [IsProbabilityMeasure ν] [Nonempty ι]
    (A : ActionProducts μ ν W ι b d)
    (u : A.foliation.atlas.fixed)

def energy : X → ℝ := A.foliation.atlas.energy u

theorem global_continuous (ho : ∀ i, IsOpenMap (A.chart i)) :
    Continuous (A.energy u) := by
  apply continuous_def.mpr
  intro s hs
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i,y,rfl⟩ := A.cover x
  have he : A.energy u ∘ A.chart i = (u.val i).val :=
    funext fun _ => A.foliation.atlas.energy_chart u i _
  have h : IsOpen (A.chart i ⁻¹' (A.energy u ⁻¹' s)) := by
    rw [← preimage_comp,he]
    exact hs.preimage (u.val i).smooth.continuous
  exact mem_of_superset ((ho i _ h).mem_nhds ⟨y,hx,rfl⟩) (image_preimage_subset _ _)


theorem energy_range {n : ℕ} (A : ActionProducts μ ν W ι b (n+2)) {f : X → ℝ} :
    f ∈ range A.energy ↔ (∀ i, ContDiff ℝ ∞ (f ∘ A.chart i)) ∧
      ∀ x y, A.rel x y → f x = f y :=
  A.foliation.atlas.range_energy

theorem window [IsLocallyFiniteMeasure μ] (ho : ∀ i, IsOpenMap (A.chart i))
    (hf : ∀ t, IsCompact (A.energy u ⁻¹' Iic t)) (a c : ℝ) (hac : a ≤ c)
    (hp : 0 < μ (A.energy u ⁻¹' Icc a c)) :
    PhaseWindow μ (A.energy u) a c := by
  have hh : μ (A.energy u ⁻¹' Icc a c) ≠ ⊤ :=
    measure_ne_top_of_subset (preimage_mono Icc_subset_Iic_self) (hf c).measure_lt_top.ne
  exact ⟨(A.global_continuous u ho).measurable,hac,hh,ENNReal.toReal_pos hp.ne' hh,
    measure_ne_top_of_subset (preimage_mono Iio_subset_Iic_self) (hf a).measure_lt_top.ne⟩

end ActionProducts
end BerryTabor
