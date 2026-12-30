module

public import BerryTabor.DivisionWindowOperators

@[expose] public section


/-! # Exact spatial interpretation of the coordinate output cutoff -/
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

theorem inserted_pull (g : SquareCut (Angle d)) (u : Lp ℂ 2 m) :
    (A.channelOp g).adjoint (A.pull u) = (A.baseCut g).op m u := by
  let b := A.baseCut g
  apply ext_inner_right ℂ
  intro v
  have hi : Integrable (fun x => b.val x • inner ℂ (u x) (v x)) m :=
    (L2.integrable_inner (𝕜 := ℂ) u v).bdd_smul (1:ℝ) b.measurable.aestronglyMeasurable
      (.of_forall fun x => b.bound x)
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  trans ∫ x, b.val x • inner ℂ (u x) (v x) ∂m
  · refine Eq.trans ?_ ((A.toHalfDensityMap.transfer hi).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [show b.val x = 0 from indicator_of_notMem hx _,zero_smul]))
    apply integral_congr_ae
    filter_upwards [A.pull_apply u,A.pull_apply v,g.op_apply (A.pull v)] with t ht hv hg
    rw [channelOp,ContinuousLinearMap.comp_apply,hg,ht,hv]
    by_cases h : t ∈ A.domain
    · have he : b.val (A.fromChart t) = g.val t := baseCut_apply g h
      rw [he]
      simp only [RCLike.inner_apply',Complex.real_smul,Complex.ofReal_pow,map_mul,Complex.conj_ofReal]
      ring
    simp [A.vanish t h]
  · apply integral_congr_ae
    filter_upwards [b.op_apply u] with x hx
    rw [hx,RCLike.inner_apply',RCLike.inner_apply',Complex.real_smul,map_mul,Complex.conj_ofReal,mul_assoc]

end BerryTabor.Toroidal.FourierLocal.Coordinate
