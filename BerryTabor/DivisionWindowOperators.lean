module

public import BerryTabor.DivisionWindowCut

@[expose] public section


/-! # Exact spatial interpretation of the coordinate input channels -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m}

def Supported (v : Lp ℂ 2 m) (K : Set M) := ∀ᵐ x ∂m, x ∉ K → v x = 0

def indicatorCut {K : Set M} (hK : MeasurableSet K) : SquareCut M where
  val := K.indicator (fun _ => 1)
  measurable := measurable_const.indicator hK
  bound x := by by_cases h : x ∈ K <;> simp [h]

theorem fixed_input {K : Set M} (hK : MeasurableSet K)
    (hs : A.baseSupport f ⊆ K) (u : Lp ℂ 2 m) :
    A.channelOp f ((indicatorCut hK).op m u) = A.channelOp f u := by
  let L := indicatorCut hK
  apply Lp.ext
  filter_upwards [A.pull_apply (L.op m u),A.pull_apply u,
    f.op_apply (A.pull (L.op m u)),f.op_apply (A.pull u),A.ae_local (L.op_apply u)]
    with t ht hu hv hw he
  rw [channelOp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hv,hw,ht,hu]
  by_cases ha : A.amplitude t = 0
  · simp [ha]
  by_cases hx : t ∈ tsupport f.val
  · have hh : L.val (A.fromChart t) = 1 := indicator_of_mem (hs ⟨t,hx,rfl⟩) (fun _ => (1:ℝ))
    rw [he ha,hh,Complex.ofReal_one,one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem supported_input [BorelSpace M] [T2Space M] (hf : A.LocalCut f) (u : Vec d) :
    Supported ((A.channelOp f).adjoint u) (A.baseSupport f) := by
  let χ := indicatorCut hf.compact.measurableSet
  have he : (A.channelOp f).comp (χ.op m) = A.channelOp f :=
    ContinuousLinearMap.ext (fixed_input (A := A) (f := f) hf.compact.measurableSet Subset.rfl)
  have he' : (χ.op m) ((A.channelOp f).adjoint u) = (A.channelOp f).adjoint u := by
    have hh := congrArg (fun L : Lp ℂ 2 m →L[ℂ] Vec d => L.adjoint u) he
    simpa only [ContinuousLinearMap.adjoint_comp,χ.selfAdjoint,
      ContinuousLinearMap.comp_apply] using hh
  filter_upwards [χ.op_apply ((A.channelOp f).adjoint u)] with x hx hK
  have hz : χ.val x = 0 := indicator_of_notMem hK (fun _ => (1:ℝ))
  rw [he',hz,Complex.ofReal_zero,zero_mul] at hx
  exact hx

end BerryTabor.Toroidal.FourierLocal.Coordinate
