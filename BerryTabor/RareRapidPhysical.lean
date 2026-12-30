module

public import BerryTabor.RareRapidActionCut
public import BerryTabor.RareRapidChartLaw

@[expose] public section


/-!
# Scalar point process law using only a comparison on fixed action cutoffs

After constructing the chart geometry and the compact Hermitian Weyl
symbols, the physical input is an approximation on the original smooth
action cutoff. It is independent of every normalizing transformation and
of the arithmetic deletions. The physical spectrum is read with its
actual multiplicities and unfolded by true sublevel volume.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.ActionAtlas
open Probe Selection Toroidal Symbol
open IntegralActions (Space lattice)

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (S : ℝ → SpectralBand)

/-- Given any nonempty regular selection of closed cells, one smooth
cutoff, one flat shift family and one comparison map for each small h
suffice. The comparison tests arbitrary inputs, without requiring any
normal form, frequency exclusion or information on eigenvalue spacings. -/
def LocalComparison : Prop :=
  ∀ (B : Selection V A.O (A.action u)), 0 < B.m →
    ∃ (θ : ℝ → Fin B.m → Space (n+2)) (T : B.Cutoff (B.geometry (A.smooth u)).some),
      CutoffComparison (n+2) S (B.compactCharts p (A.smooth u) θ).Q
        (RapidModes.actionCut θ (order (n+2)) T.χ)

theorem charts_of_local (h : A.LocalComparison p u V S) :
    A.ChartEgorov p u V S := by
  intro hp hr B hm
  obtain ⟨θ,T,ht⟩ := h B hm
  let G := (B.geometry (A.smooth u)).some
  let D := B.compactCharts p (A.smooth u) θ
  exact ⟨θ,RapidModes.cutoff_egorov (G.model (A.smooth u) hp (A.nonzero u hr) θ)
    D.weyl D.Q D.op D.sa D.first (u := T.χ) T.smooth T.compact
    (fun j x hx => (T.near j x hx).eq_of_nhds) ht⟩

variable [TopologicalSpace H] [BorelSpace H] [MeasurableSpace E] [BorelSpace E]
    [IsTopologicalAddGroup E] [CompleteSpace E] [IsIsometricVAdd E E]
    (hc : ∀ u, Continuous (shift u))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : Set X}
    (P : ActionPartition μ W A.O) (energy : H → X → ℝ)
    (he : ∀ u j, ∀ x ∈ P.U j, energy u x = A.action u j (P.π j x))

include hc he

/-- Smooth trace and a fixed action-cutoff comparison imply the full
scalar limit on a single prevalent set. The test readout Y can enumerate
the actual eigenvalues in any order. -/
theorem cutoff_scalar : Prevalent shift (fun u => A.regular u ∧
    ∀ a b (V : PhaseWindow μ (energy u) a b), energy u ⁻¹' Icc a b ⊆ W →
      ∃ hν : V.band.ν ≪ volume, ∀ S,
        Nonempty (TraceLaw V.band (n+2) S) → A.LocalComparison p u V.band S →
          ∀ Y : ℝ → Spectrum, (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r,
            (S h).read.multiplicity r = (Y h).multiplicity r) →
          Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
            (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.chart_scalar p hc P energy he
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro a b V hw
  obtain ⟨hν,h⟩ := (hp u hu).2 a b V hw
  exact ⟨hν,fun S ht hl => h S ht (A.charts_of_local p u V.band S hl)⟩

end BerryTabor.ActionAtlas
