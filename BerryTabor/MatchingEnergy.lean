module

public import BerryTabor.MatchingRegion
public import BerryTabor.RareFrontier

@[expose] public section


/-!
# An exact energy band on a flat torus

The phase measure on [a,b] is ordinary action volume pushed through the
Hamiltonian. Its cumulative mass is the unfolding. Energy endpoints have
zero phase measure but their lattice points are retained with multiplicity.
-/

noncomputable section

namespace BerryTabor.Batch

open MeasureTheory Set Topology Filter
open scoped ContDiff
open Rare.Box (Point partial₀)

variable {n d : ℕ} {a b : ℝ} {H : Point d → ℝ} {V : PhaseBand}

/-- Use any additive origin for the cumulative volume on the energy band. -/
def energyBand (H : Point d → ℝ) (hf : Continuous H) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (offset : ℝ) : PhaseBand where
  a := a
  b := b
  ab := hab
  offset := offset
  ν := (volume.restrict (H ⁻¹' Icc a b)).map H
  finite := by
    have : IsFiniteMeasure (volume.restrict (H ⁻¹' Icc a b)) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    infer_instance
  positive := by
    rw [map_measureReal_apply hf.measurable MeasurableSet.univ,preimage_univ,
      measureReal_restrict_apply_univ]
    exact hp
  support := by
    apply (ae_map_iff hf.measurable.aemeasurable (p := fun x => x ∈ Icc a b)
      measurableSet_Icc).mpr
    exact ae_restrict_mem (hf.measurable measurableSet_Icc)

theorem energyBand_mass (hf : Continuous H) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (offset : ℝ) : (energyBand H hf hab hb hp offset).mass =
      volume.real (H ⁻¹' Icc a b) := by
  change ((volume.restrict (H ⁻¹' Icc a b)).map H).real univ = _
  rw [map_measureReal_apply hf.measurable MeasurableSet.univ,preimage_univ,
    measureReal_restrict_apply_univ]

theorem energyBand_unfolding (hf : Continuous H) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (offset x : ℝ) : (energyBand H hf hab hb hp offset).F x =
      offset + volume.real (H ⁻¹' (Iic x ∩ Icc a b)) := by
  change offset + ((volume.restrict (H ⁻¹' Icc a b)).map H).real (Iic x) = _
  rw [map_measureReal_apply hf.measurable measurableSet_Iic,
    measureReal_restrict_apply (hf.measurable measurableSet_Iic), preimage_inter]

theorem band_poisson {H : Point (n+2) → ℝ} (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) (hs : AllFrames H)
    (hb : Bornology.IsBounded (H ⁻¹' Icc V.a V.b))
    (hν : V.ν = (volume.restrict (H ⁻¹' Icc V.a V.b)).map H) (u : ℝ → Point (n+2)) :
    Tendsto (fun h => V.law (region (H ⁻¹' Icc V.a V.b) H u h) (h^(n+2)))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  region_poisson hf hb (frontier_null hf hne V.a V.b)
    (ae_restrict_of_ae hne) hs hν u

theorem energy_poisson {H : Point (n+2) → ℝ} (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) (hs : AllFrames H) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (offset : ℝ) (u : ℝ → Point (n+2)) :
    Tendsto (fun h => (energyBand H hf.continuous hab hb hp offset).law
      (region (H ⁻¹' Icc a b) H u h) (h^(n+2)))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  band_poisson (V := energyBand H hf.continuous hab hb hp offset) hf hne hs
    hb.isBounded rfl u

end BerryTabor.Batch
