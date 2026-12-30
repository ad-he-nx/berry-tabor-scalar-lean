module

public import BerryTabor.DivisionWindowReading

@[expose] public section


/-! # The output cutoff absorbs a smaller left symbol exactly -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a : ℝ → E d × E d → ℂ} {H : X → ℝ} {σ : Plane.Spatial d} {N : ℕ}
    {W : ChartWindow P}
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

namespace Tile
variable (T : Tile P) {f g : SquareCut (Angle d)}
open Rare.Box (Label)

theorem fixed_raw {O : Set (E d)} (hi : O ⊆ T.V) (hg : ∀ x ∈ O, g.val (torus x) = 1)
    {u : E d → ℂ} (hu : MemLp u 2 volume) (hs : ∀ x ∉ O, u x = 0) :
    ((T.coordinate h hv).baseCut g).op m ((P.raw T.i).insert (hu.toLp u)) =
      (P.raw T.i).insert (hu.toLp u) := by
  let L := P.raw T.i
  let B := (T.coordinate h hv).baseCut g
  apply Lp.ext
  filter_upwards [B.op_apply (L.insert (hu.toLp u)),L.insert_apply (hu.toLp u),
    L.inverse.ae_local hu.coeFn_toLp] with y ht hw hx
  rw [ht,hw]
  by_cases hn : L.inverse.amplitude y = 0
  · simp [hn]
  rw [hx hn]
  by_cases ho : (P.chart T.i).e y ∈ O
  · have hs : y ∈ (P.chart T.i).e.source := by
      by_contra he
      exact hn (L.inverse.vanish y he)
    have hy : y ∈ (T.coordinate h hv).image := ⟨hs,hi ho⟩

    have hb : B.val y = 1 := (indicator_of_mem hy _).trans (hg _ ho)
    rw [hb,Complex.ofReal_one,one_mul]
  have hz : u (L.inverse.fromChart y) = 0 := hs _ ho
  simp [hz]

def defect (g : SquareCut (Angle d)) :=
  ContinuousLinearMap.id ℂ (Lp ℂ 2 m) - ((T.coordinate h hv).baseCut g).op m

theorem defect_apply (g : SquareCut (Angle d)) (u : Lp ℂ 2 m) :
    T.defect h hv g u = u - (T.coordinate h hv |>.channelOp g).adjoint
      ((T.coordinate h hv).pull u) := by
  rw [Coordinate.inserted_pull]
  rfl

theorem defect_zero {O : Set (E d)} (hi : O ⊆ T.V) (hg : ∀ x ∈ O, g.val (torus x) = 1)
    {t : ℝ} {a : E d × E d → ℂ} (ha : ∀ x ∉ O, ∀ ξ, a (x,ξ) = 0)
    {u : Amp d} (hu : MemLp (Plane.Tail.action a t u) 2 volume) :
    T.defect h hv g ((P.raw T.i).insert (hu.toLp _)) = 0 := by
  have he : ∀ x ∉ O, Plane.Tail.action a t u x = 0 :=
    fun x hx => by simp [Plane.Tail.action,Plane.Tail.term,ha x hx]
  rw [defect,sub_apply,ContinuousLinearMap.id_apply,
    T.fixed_raw h hv hi hg hu he,sub_self]

end Tile
end BerryTabor.Canonical.Unity
