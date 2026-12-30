module

public import BerryTabor.RareRapidAtlas
public import BerryTabor.RareWaveScalar

@[expose] public section


/-!
# Scalar atlas law with smooth angular expansions

For each physical action chart a smooth angular prescription is fixed in
advance. A common exceptional set works for all positive-volume bands,
readouts and chart realizations satisfying the trace and Egorov estimates.
No normal-form or corrected-grid premise appears in the hypotheses.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor

open Rare.Box (Point partial₀)
open Probe Selection Toroidal


namespace ActionAtlas

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (S : ℝ → SpectralBand)

/-- Unconjugated, smooth angular input. A compatible chart extension is allowed
to depend on the selected boxes. The recipes themselves are fixed. -/
def RapidInput : Prop :=
  Nonempty (TraceLaw V (n+2) S) ∧
  ∀ (hp : V.Projects A.O (A.action u)) (hr : A.regular u)
    (B : Selection V A.O (A.action u)), 0 < B.m →
      ∃ (G : B.Geometry) (T : RapidCharts G p),
        Symbol.Egorov (T.model (A.smooth u) hp (A.nonzero u hr)) S

theorem rapid_conclusion (hr : A.regular u) (ht : A.Tested (fun q j => RapidModes.rule (p j) q) u)
    (hp : V.Projects A.O (A.action u)) (hq : A.RapidInput p u V S) :
    V.Conclusion (n+2) S := by
  obtain ⟨⟨T⟩,hc⟩ := hq
  have hd : 0 < n+2 := by omega
  have ha := hp.ac (A.smooth u) (A.nonzero u hr)
  let W := V.cumulative ha
  have hm : W.band.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom ha,V.top,add_sub_cancel_left]
  refine V.conclusion_of_weak ha (poisson_of_charts hd W.physical
    (hm.symm ▸ T.weyl ha) ?_).weak
  intro ε hε
  obtain ⟨B,hpos,hB⟩ := select_nonempty A.opened (A.smooth u) hr hp hε
  obtain ⟨G,D,hD⟩ := hc hp hr B hpos
  let Z := D.realize (A.smooth u) hp (A.nonzero u hr) hpos hD
  let Y := G.model (A.smooth u) hp (A.nonzero u hr) Z.θ
  obtain ⟨q,hq,hsmall⟩ := exists_rat_btwn (Y.threshold_pos hd hε)
  have he := ht B.m B.L B.κ B.F q B.pos B.rat (fun i => (B.sub i).trans inter_subset_left) B.sep
  have hn := Z.M.normal_forms hd hε T.band Z.egorov hq hsmall
  refine ⟨_,B.density,Z.rational hq he,V.dominates ha Y.contained_volume,hm.symm ▸ hB,?_⟩
  rw [hm]
  exact (Z.M.effective hq).sites hd hε hn hB

variable [TopologicalSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    [IsTopologicalAddGroup E] [CompleteSpace E] [IsIsometricVAdd E E]
    (hc : ∀ u, Continuous (shift u))

include hc

theorem rapid_prevalent : Prevalent shift (fun u => A.regular u ∧
    ∀ V S, V.Projects A.O (A.action u) → A.RapidInput p u V S → V.Conclusion (n+2) S) := by
  obtain ⟨D,hD,hp,hk⟩ := A.prepared hc (fun q j => RapidModes.rule (p j) q)
  exact ⟨D,hD,fun u hu => ⟨(hp u hu).1,fun V S =>
    A.rapid_conclusion p u V S (hp u hu).1 (hp u hu).2⟩,hk⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : Set X}
    (P : ActionPartition μ W A.O) (energy : H → X → ℝ)
    (he : ∀ u j, ∀ x ∈ P.U j, energy u x = A.action u j (P.π j x))

include he

/-- Scalar process law on a countable action atlas. The spectrum is the
actual readout, with each eigenvalue repeated according to its multiplicity.
The hypotheses on the physical operator are a smooth trace law and
Egorov estimates for local, smooth angular Weyl expansions. -/
theorem rapid_scalar : Prevalent shift (fun u => A.regular u ∧
    ∀ a b (V : PhaseWindow μ (energy u) a b), energy u ⁻¹' Icc a b ⊆ W →
      ∃ hν : V.band.ν ≪ volume, ∀ S, A.RapidInput p u V.band S →
        ∀ Y : ℝ → Spectrum, (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r,
          (S h).read.multiplicity r = (Y h).multiplicity r) →
        Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.rapid_prevalent p hc
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro a b V hw
  have h := V.projects P hw (fun i => (A.smooth u i).continuous.measurable) (he u)
  have hν := h.ac (A.smooth u) (A.nonzero u (hp u hu).1)
  refine ⟨hν,fun S hq Y hy => ?_⟩
  exact V.absolute_poisson_of_multiplicity hν hq.1.some.band ((hp u hu).2 V.band S h hq) hy

end ActionAtlas
end BerryTabor
