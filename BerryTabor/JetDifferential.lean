module

public import BerryTabor.JetLawCut

@[expose] public section


/-!
# Finite-jet rules in ordinary position and momentum coordinates

The rule need only equal the cut classical Taylor symbol near h = 0.
The support cutoffs in the proof do not depend on the Hamiltonian.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)
open Calibration.Configurations
namespace LeftSymbols
variable (Z : LeftSymbols P Q H) (A : ActionCoordinates P D)


def Differential (k : ℕ) :=
  ∀ W : ChartWindow P, ∃ G : SymbolLaw d k, ∀ t (w : PhasePoint d), w.1 ∈ W.O →
    (Z.σ W t).val =ᶠ[𝓝 ((0:ℝ),w)] G.read (H t ∘ P.physical W.i)

theorem local_of_differential [T2Space M] (hO : IsOpen O) (ho : closure O ⊆ D)
    (hc : IsCompact (closure O)) (hl : Z.Differential k) :
    Z.Local A O (2*(2*forwardOrder d)+k) := by
  apply Z.local_of_compact A
  intro W
  obtain ⟨K,hK,hs,hh⟩ := Z.support W
  obtain ⟨ψ,hψ,hp⟩ := Plane.cut_exists hK W.opened hs
  obtain ⟨B,hB,α,hα,h⟩ := A.extension W.i ψ.compact (hψ.trans W.outer) hc ho
  obtain ⟨χ,_,hχ⟩ := Plane.cut_exists ((isCompact_singleton (x := (0:ℝ))).prod hB)
    isOpen_univ (subset_univ _)
  obtain ⟨G,hG⟩ := hl W
  refine ⟨G.masked χ ψ _ α,G.masked_smooth χ ψ hα,⟨_,χ.compact,G.masked_compact χ ψ⟩,?_⟩
  intro t e he x hx w hw hw'
  have hu : ContDiffOn ℝ ∞ e O := Z.smooth_energy A hO (subset_closure.trans ho) he
  refine G.masked_flat χ ψ hα (fun z hz => (hp _ (hh t _ _ _ hz)).self_of_nhds) ?_
  intro hw''
  obtain ⟨hb,ha,hy⟩ := h x (subset_closure hx) w hw'' hw'
  refine ⟨hχ (0,w) ⟨rfl,hb⟩,?_⟩
  have ha' : α w ∈ O := ha.symm ▸ hx
  have hf : H t ∘ P.physical W.i =ᶠ[𝓝 w] e ∘ α := by
    filter_upwards [hy,hα.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds ha')]
      with z hz hz'
    exact he _ hz' _ hz
  rw [← ha]
  exact G.on_open hα hO hu ha' hf (hG t w hw)

end LeftSymbols
end BerryTabor.Canonical.Unity
