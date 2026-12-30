module

public import BerryTabor.ScalarPrincipal
public import BerryTabor.ScalarSupported

@[expose] public section


/-! # Momentum bounds on the physical sublevel sets -/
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
open Function
variable {N : ℕ}


namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
open Toroidal.FourierLocal


def Elliptic (C : Coefficients P k N) (f : X → ℝ) :=
  ∀ W : ChartWindow P, C.Growth W f ∧
    ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ), C.Approximates f W a ∧ Bounds W a r

theorem Quantizes.elliptic [CompactSpace M] [IsFiniteMeasure m]
    (hq : C.Quantizes f q) : C.Elliptic f := by
  intro W
  obtain ⟨hg,a,r,hs,hb⟩ := hq.chart W
  exact ⟨hg,a,r,hs.approx,hb⟩

theorem SupportedQuantization.elliptic (hq : C.SupportedQuantization f q) : C.Elliptic f := by
  intro W
  obtain ⟨hg,a,r,hs,hb,-⟩ := hq.chart W
  exact ⟨hg,a,r,hs.approx,hb⟩

namespace Elliptic

omit [BorelSpace M] in
theorem momentum (hq : C.Elliptic f) (W : ChartWindow P) (t : ℝ) :
    ∃ B : ℝ, ∀ x ∈ tsupport W.ρ.val, ∀ ξ, f (P.physical W.i (x,ξ)) ≤ t → ‖ξ‖ ≤ B := by
  obtain ⟨hg,a,r,ha,hb⟩ := hq W
  obtain ⟨D,c,hD,-,he⟩ := hb.elliptic
  obtain ⟨B,hB⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop hb.positive) (D * (t+c) + 1)
  refine ⟨B,fun x hx ξ ht => ?_⟩
  have he' := he x hx ξ
  rw [ha.principal hg hb hx ξ,Complex.ofReal_re] at he'
  have hu := he'.trans (mul_le_mul_of_nonneg_left (add_le_add_left ht c) hD.le)
  by_contra! h
  have hl := euclidean_le (coord d ξ)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hl
  have hbad : D * (t+c) + 1 ≤ D * (t+c) := (hB _ (h.le.trans hl)).trans hu
  linarith

end Elliptic
end Coefficients

namespace ChartWindow

def baseSet (W : ChartWindow P) :=
  (P.chart W.i).e.source ∩ (P.chart W.i).e ⁻¹' tsupport W.ρ.val

omit [BorelSpace M] in
theorem around (P : CotangentAtlas m d X I) (y : M) :
    ∃ W : ChartWindow P, y ∈ interior W.baseSet := by
  obtain ⟨i,hi⟩ := P.cover y
  let e := (P.chart i).e
  obtain ⟨ρ,hρ,he⟩ := Plane.cut_exists (K := {e y}) isCompact_singleton
    e.open_target (singleton_subset_iff.mpr (e.map_source hi))
  refine ⟨⟨i,ρ,e.target,e.open_target,hρ,Subset.rfl⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
  change e.source ∩ e ⁻¹' tsupport ρ.val ∈ 𝓝 y
  refine inter_mem (e.open_source.mem_nhds hi) ((e.continuousAt hi).preimage_mem_nhds ?_)
  filter_upwards [he (e y) (mem_singleton _)] with x hx
  exact subset_tsupport ρ.val (show ρ.val x ≠ 0 by rw [hx]; exact one_ne_zero)

end ChartWindow
end BerryTabor.Canonical.Unity
