module

public import BerryTabor.ConcentrationWeylBand
public import BerryTabor.MatchingEnergyOperator

@[expose] public section


/-!
# Weyl count from a perturbed action operator

A spectral resolution of the perturbed operator, together with its
action on the reference basis, suffices. There is no assumption on
the endpoint levels at positive h.
-/

noncomputable section

namespace BerryTabor.Weyl

open Filter MeasureTheory Set Topology
open Rare.Box (Point Label site)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : ℕ} {a b δ : ℝ} {H : Point d → ℝ} {S : ℝ → SpectralBand} {T : ℝ → E →L[ℂ] E}

structure Resolution {ι : Type*} (v : HilbertBasis ι ℂ E) (α : ι → ℝ)
    (Y : SpectralBand) (B : E →L[ℂ] E) where
  P : E →ₗ.[ℂ] E
  self : IsSelfAdjoint P
  basis : HilbertBasis Y.K ℂ E
  dom : ∀ i, v i ∈ P.domain
  eigenDom : ∀ j, basis j ∈ P.domain
  reference : ∀ i, P ⟨v i,dom i⟩ = (α i : ℂ) • v i + B (v i)
  eigen : ∀ j, P ⟨basis j,eigenDom j⟩ = (Y.energy j : ℂ) • basis j

theorem Resolution.perturbs {ι : Type*} {v : HilbertBasis ι ℂ E} {α : ι → ℝ}
    {Y : SpectralBand} {B : E →L[ℂ] E} (D : Resolution v α Y B) :
    Perturbs v α D.basis Y.energy B :=
  .of_operator D.P D.self D.dom D.eigenDom D.reference D.eigen

private theorem null (hc : Continuous H)
    (hac : (volume.restrict (H ⁻¹' Icc a b)).map H ≪ volume) {r : ℝ}
    (hr : r ∈ Icc a b) : volume (H ⁻¹' {r}) = 0 := by
  have he : H ⁻¹' {r} ⊆ H ⁻¹' Icc a b := preimage_mono (singleton_subset_iff.mpr hr)
  rw [← Set.inter_eq_left.mpr he,
    ← Measure.restrict_apply (hc.measurable (measurableSet_singleton r)),
    ← Measure.map_apply hc.measurable (measurableSet_singleton r)]
  exact hac (measure_singleton _)

theorem operator (hc : Continuous H) (hab : a < b)
    (hac : (volume.restrict (H ⁻¹' Icc a b)).map H ≪ volume)
    (hδ : 0 < δ) (hB : Bornology.IsBounded (H ⁻¹' Icc (a-δ) (b+δ)))
    (u : ℝ → Point d) (v : HilbertBasis (Label d) ℂ E) (hT : Tendsto T (𝓝[>] 0) (𝓝 0))
    (hJ : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Resolution v (fun i => H (site (u h) h i)) (S h) (T h))) :
    Weyl d (fun h => (S h).read) (volume.real (H ⁻¹' Icc a b)) := by
  refine perturbed hc hab (null hc hac (left_mem_Icc.mpr hab.le))
    (null hc hac (right_mem_Icc.mpr hab.le)) hδ hB u hT hJ ?_
  filter_upwards [hs] with h hh
  obtain ⟨D⟩ := hh
  exact ⟨v,D.basis,D.perturbs⟩

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem fourier {D : ℝ → Matching.TorusSpace (Fin d) →L[ℂ] Matching.TorusSpace (Fin d)}
    (hc : Continuous H) (hab : a < b)
    (hac : (volume.restrict (H ⁻¹' Icc a b)).map H ≪ volume)
    (hδ : 0 < δ) (hB : Bornology.IsBounded (H ⁻¹' Icc (a-δ) (b+δ)))
    (u : ℝ → Point d) (hD : Tendsto D (𝓝[>] 0) (𝓝 0))
    (hJ : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (Resolution UnitAddTorus.mFourierBasis (fun i => H (site (u h) h i)) (S h) (D h))) :
    Weyl d (fun h => (S h).read) (volume.real (H ⁻¹' Icc a b)) :=
  operator hc hab hac hδ hB u _ hD hJ hs

end BerryTabor.Weyl

