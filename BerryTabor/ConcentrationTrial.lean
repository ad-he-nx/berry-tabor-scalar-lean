module

public import BerryTabor.ConcentrationExposure
public import BerryTabor.ConcentrationInterpolation
public import BerryTabor.LocalLaw

@[expose] public section


/-!
# From a family of exposed models to a trial

At mesh points the actual conditional fluctuation is used. Between mesh
points we keep the fluctuation at the neighboring mesh point and add back
the conditional mean at the actual h. This allows deterministic interpolation
to be checked only on the good realizations. No independence between scales
is assumed.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace BerryTabor

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b : ℝ} {d k : ℕ} {C K : ℝ}

namespace Exposure

/-- The conditional model at the actual background of ω. -/
abbrev realized (M : Exposure μ) (ω : Ω) : Rare.Model :=
  M.frozen (M.split ω).1

def centeredMeshStatistic (E : ℝ → Exposure μ) (d : ℕ) (B : Band) (p : Test)
    (ω : Ω) (h : ℝ) : ℝ :=
  (E (meshPoint d h)).deviation B p ((meshPoint d h)^d) ω + (E h).mean B p (h^d) ω

theorem meshConcentration (E : ℝ → Exposure μ) (hab : a < b) (p : Test)
    (hC : 0 < C) (hK : 0 < K) (hk : 2 ≤ k)
    (hsize : ∀ᶠ h in 𝓝[>] (0 : ℝ), (E h).Sizes (dyadicScale h) k C K (h^d)) :
    MeshConcentration μ (centeredMeshStatistic E d (Band.physical hab) p)
      (fun ω => conditionalAverage (Band.physical hab) p d (fun h => (E h).realized ω)) := by
  let B := Band.physical hab
  let D := fun ω h => (E (meshPoint d h)).deviation B p ((meshPoint d h)^d) ω
  have heq (ω : Ω) (h : ℝ) :
      centeredMeshStatistic E d B p ω h -
        conditionalAverage B p d (fun x => (E x).realized ω) h = D ω h :=
    add_sub_cancel_right _ _
  refine ⟨dyadicScale, shellMesh d, dyadicScale_tendsto, exponential_shellMesh d, ?_, ?_⟩
  · apply MeshTail.of_exposures hab p hC hK hk
    filter_upwards [eventually_shell d hsize] with j hj
    intro x hx
    have h₀ : 0 < x := (dyadic_pos _).trans (shellMesh_subset hx).1
    have hs := hj x hx
    rw [dyadicScale_eq (shellMesh_subset hx)] at hs
    refine ⟨E x, x^d, pow_pos h₀ d, hs, ae_of_all _ fun ω => ?_⟩
    exact (heq ω x).trans (by unfold D; rw [meshPoint_of_mem hx])
  · refine ae_of_all _ fun ω t ht => ?_
    filter_upwards [meshPoint_eventually d] with h hh
    refine ⟨meshPoint d h, hh.1, ?_⟩
    rw [heq, heq]
    have hr : D ω (meshPoint d h) = D ω h := by unfold D; rw [meshPoint_of_mem hh.1]
    rw [hr]
    exact le_add_of_nonneg_right ht.le

end Exposure

/-- Concentration and interpolation follow from the product-law realization
and the three geometric controls: number of cubes, per-cube site mass, and
a nearby-level coupling. The first-moment and pair estimates remain explicit
in the SmallBlocks argument. -/
theorem Trial.of_exposures {good : Ω → Prop} {X : Ω → ℝ → Spectrum} {r : Ω → Profile}
    (E : ℝ → Exposure μ) (hab : a < b) (p : Test)
    (hC : 0 < C) (hK : 0 < K) (hk : 2 ≤ k)
    (hsize : ∀ᶠ h in 𝓝[>] (0 : ℝ), (E h).Sizes (dyadicScale h) k C K (h^d))
    (hgood : ∀ᵐ ω ∂μ, good ω →
      SmallBlocks (Band.physical hab) (r ω) p d (fun h => (E h).realized ω) ∧
        MeshCoupled d (X ω) (fun h => (E h).sample ω)) :
    Trial μ good d X r p hab := by
  let B := Band.physical hab
  refine ⟨fun ω h => (E h).realized ω, Exposure.centeredMeshStatistic E d B p,
    Exposure.meshConcentration E hab p hC hK hk hsize, ?_⟩
  filter_upwards [hgood] with ω hω
  intro hg
  obtain ⟨hs, hc⟩ := hω hg
  refine ⟨hs, ?_⟩
  have hchange := (hs.limit.comp (meshPoint_tendsto d)).sub hs.limit
  rw [sub_self] at hchange
  have hl := (hc.tendsto hab p).add hchange
  rw [zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun h => ?_)
  dsimp only [Exposure.centeredMeshStatistic, Exposure.deviation, Exposure.mean, Exposure.realized,
    conditionalAverage, Function.comp_apply, B]
  ring

end BerryTabor
