module

public import BerryTabor.DivisionWindowPacket

@[expose] public section


/-!
# Choosing an inner spatial collar

This window can be specified after the two torus test functions are
fixed. Its output region is inside the plateau of the second test.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a : ℝ → E d × E d → ℂ} {H : X → ℝ} {σ : Plane.Spatial d} {N : ℕ}
    {W : ChartWindow P}

namespace Tile
variable (T : Tile P) {f g : SquareCut (Angle d)}
open Rare.Box (Label)


theorem smaller (hf : tsupport f.val ⊆ T.domain)
    (hn : ∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) :
    ∃ W : ChartWindow P, W.i = T.i ∧ T.central f ⊆ tsupport W.ρ.val ∧
      W.O ⊆ T.V ∧ ∀ x ∈ W.O, g.val (torus x) = 1 := by
  let O := T.V ∩ torus ⁻¹' interior {t | g.val t = 1}
  have ho : IsOpen O := T.inner_open.inter (isOpen_interior.preimage torus_continuous)
  have he : T.central f ⊆ O := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨T.rep_mem_iff.mpr (hf ht),?_⟩
    rw [Set.mem_preimage,torus_rep]
    exact mem_interior_iff_mem_nhds.mpr (hn t ht)
  obtain ⟨ρ,hρ,hh⟩ := Plane.cut_exists (T.central_compact hf) ho he
  refine ⟨⟨T.i,ρ,O,ho,hρ,inter_subset_left.trans T.target⟩,rfl,?_,inter_subset_left,?_⟩
  · intro x hx
    refine subset_closure (show ρ.val x ≠ 0 from ?_)
    rw [(hh x hx).self_of_nhds]
    exact one_ne_zero
  · intro x hx
    exact show torus x ∈ {t | g.val t = 1} from interior_subset hx.2

end Tile
end BerryTabor.Canonical.Unity
