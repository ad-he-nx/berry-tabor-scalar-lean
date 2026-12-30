module

public import BerryTabor.DivisionOrdinary

@[expose] public section


/-! # Transport of a smooth off-chart physical kernel by a half-density channel -/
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

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure m]
open SmoothRemainder

def restrictedKernel (hf : A.LocalCut f) (hw : ContinuousOn A.amplitude A.domain)
    (K : C(M × M, ℂ)) : C(M × Angle d, ℂ) where
  toFun z := (f.val z.2:ℂ) * ((A.amplitude z.2:ℂ) * K (z.1,A.fromChart z.2))
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.2 ∈ tsupport f.val
    · have h₁ : ContinuousAt (fun z : M × Angle d => (f.val z.2:ℂ)) z :=
        ((asComplex f hf.1).continuous.comp continuous_snd).continuousAt
      have h₂ : ContinuousAt (fun z : M × Angle d => (A.amplitude z.2:ℂ)) z :=
        Complex.continuous_ofReal.continuousAt.comp
          ((hw.continuousAt (A.open_domain.mem_nhds (hf.2 hz))).comp continuous_snd.continuousAt)
      have h₃ : ContinuousAt (fun z : M × Angle d => A.fromChart z.2) z :=
        (A.from_continuous.continuousAt (A.open_domain.mem_nhds (hf.2 hz))).comp
          continuous_snd.continuousAt
      exact h₁.mul (h₂.mul (K.continuous.continuousAt.comp
        (continuous_fst.continuousAt.prodMk_nhds h₃)))
    · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually
        ((isClosed_tsupport f.val).isOpen_compl.mem_nhds hz)] with y hy
      simp [image_eq_zero_of_notMem_tsupport (show y.2 ∉ tsupport f.val from hy)]

theorem restrictedKernel_row (hf : A.LocalCut f) (hw : ContinuousOn A.amplitude A.domain)
    (K : C(M × M, ℂ)) (x : M) :
    embed volume ((restrictedKernel hf hw K).curry x) = A.channelOp f (embed m (K.curry x)) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume
    ((restrictedKernel hf hw K).curry x),A.pull_apply (embed m (K.curry x)),
    f.op_apply (A.pull (embed m (K.curry x))),
    A.ae_local (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m (K.curry x))]
    with t ht hu hv hy
  rw [embed,ht,channelOp,ContinuousLinearMap.comp_apply,hv,hu]
  by_cases hw' : A.amplitude t = 0
  · simp [restrictedKernel,hw']
  rw [embed,hy hw']
  rfl

theorem restrictedKernel_op (hf : A.LocalCut f) (hw : ContinuousOn A.amplitude A.domain)
    (K : C(M × M, ℂ)) (u : Vec d) :
    op m m K ((A.channelOp f).adjoint u) = op m volume (restrictedKernel hf hw K) u := by
  apply congrArg (embed m)
  ext1 x
  change inner ℂ _ ((A.channelOp f).adjoint u) =
    inner ℂ (embed volume ((restrictedKernel hf hw K).curry x)) u
  rw [restrictedKernel_row,ContinuousLinearMap.adjoint_inner_right]

end BerryTabor.Toroidal.FourierLocal.Coordinate
