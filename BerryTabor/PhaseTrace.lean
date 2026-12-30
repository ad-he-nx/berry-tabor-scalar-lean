module

public import BerryTabor.PhaseTheorem
public import BerryTabor.RareGraphBasis

@[expose] public section


/-! # Smooth spectral trace input on the entire phase space -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {H : X → ℝ} {a c : ℝ} {Q : ℝ → Y →ₗ.[ℂ] Y}

/-- Test identity on the whole operator. Both sides are independent of any energy interval. -/
structure PhaseTrace (μ : Measure X) (H : X → ℝ) (d : ℕ) (Q : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  localFinite : IsLocallyFiniteMeasure (μ.map H)
  limit : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    Tendsto (fun h => h^d * (bands Q 0 0 h).trace f)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, f (H x) ∂μ))

namespace PhaseTrace

omit [CompleteSpace Y] in
theorem finite_test (P : Y →ₗ.[ℂ] Y) (f : ℝ → ℝ) (hf : HasCompactSupport f)
    (a c : ℝ) (hp : Nonempty (DiscreteBasis P)) :
    Summable fun k => f ((physicalBand P a c).energy k) := by
  obtain ⟨r,hr⟩ := hf.isCompact.bddAbove
  rw [physicalBand,dite_eq_left hp]

  refine summable_of_ne_finset_zero (s := (hp.some.finite r).toFinset) ?_
  intro i hi
  by_contra hn
  exact hi ((hp.some.finite r).mem_toFinset.mpr (hr (subset_tsupport _ hn)))

theorem law (T : PhaseTrace μ H d Q) (hd : DiscreteFamily Q) (V : PhaseWindow μ H a c) :
    Nonempty (TraceLaw V.band d (bands Q a c)) := by
  have := T.localFinite
  refine ⟨⟨μ.map H,?_,.of_forall fun _ => physicalBand_interval _ _ _,?_⟩⟩
  · ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply V.measurable (hs.inter measurableSet_Icc),
      V.volume_eq hs]
    rfl
  intro f hf hs
  refine ⟨hd.mono fun _ hh => finite_test _ _ hs _ _ hh.2,?_⟩
  rw [integral_map V.measurable.aemeasurable hf.continuous.aestronglyMeasurable]
  refine (T.limit f hf hs).congr' ?_
  filter_upwards [hd] with h hh
  rw [bands,bands,physicalBand,physicalBand,dite_eq_left hh.2,dite_eq_left hh.2]
  rfl

theorem upper (T : PhaseTrace μ H d Q) (hd : DiscreteFamily Q) (V : PhaseWindow μ H a c)
    (hν : V.band.ν ≪ volume) : UpperWeyl d (bands Q a c) V.band.mass :=
  fun _ hc => ((T.law hd V).some.weyl hν).eventually (gt_mem_nhds hc)

end PhaseTrace
end BerryTabor
