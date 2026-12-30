module

public import BerryTabor.AffineHessian
public import BerryTabor.RareRapidFoliation

@[expose] public section


/-! # Propagation of action Hessian regularity to the original overlapping charts -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Foliation

variable {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b d)


open Probe Jets

/-- Affine action transitions, with no restriction on monodromy. -/
def Affine : Prop :=
  ∀ j k (x : X), x ∈ A.U j → x ∈ A.U k →
    ∃ (L : Point d ≃L[ℝ] Point d) (v : Point d),
      A.π k ∘ (A.chart (A.index j) ∘ A.anchor j) =ᶠ[𝓝 (A.π j x)] Jets.change L v

variable (u : A.atlas.fixed)

theorem read_near {i : ℕ} {x : X} (hx : x ∈ A.region i) (j : ι) (hj : x ∈ A.U j) :
    A.chartAction u j =ᶠ[𝓝 (A.π j x)] (A.atlas.read i u).val ∘
      A.π (A.J i) ∘ (A.chart (A.index j) ∘ A.anchor j) := by
  have hm := A.maps j hj
  have hs := (A.region_sat i (A.fiber j _ hj)).mp hx
  have hc := (A.smooth j).continuousOn.continuousAt ((A.opened j).mem_nhds hm)
  filter_upwards [hc.preimage_mem_nhds ((A.region_open (A.index j) i).mem_nhds hs)]
    with y hy
  exact A.atlas.energy_action u i _ hy


theorem full_hessian (ha : A.Affine) {i : ℕ} {x : X} (hx : x ∈ A.region i)
    (hr : Jets.Regular (A.atlas.read i u).val (A.π (A.J i) x)) (j : ι) (hj : x ∈ A.U j) :
    (hessian (A.chartAction u j) (A.π j x)).det ≠ 0 := by
  obtain ⟨L,v,hv⟩ := ha j (A.J i) x hj (A.region_subset i hx)
  have he : A.chartAction u j =ᶠ[𝓝 (A.π j x)] (A.atlas.read i u).val ∘ Jets.change L v :=
    (A.read_near u hx j hj).trans (hv.fun_comp _)
  apply hessian_germ L v (A.atlas.read i u).smooth he
  rw [← hv.eq_of_nhds]
  have h := A.invariant _ _ _ (A.fiber j _ hj) (A.region_subset i hx)
  rw [Function.comp_apply,Function.comp_apply,← h]
  exact hr.2

end Foliation
end BerryTabor
