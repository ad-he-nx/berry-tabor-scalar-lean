module

public import BerryTabor.DivisionPhysicalKernel

@[expose] public section


/-! # Pseudolocality in physical coordinates -/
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

def Separated (A : Coordinate m π μ d) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ f g, A.LocalCut f → A.LocalCut g →
    (∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ K : C(M × M, ℂ), (∀ x y, ‖K (x,y)‖ ≤ h*E) ∧
        ∀ v : (P h).domain, (v : Lp ℂ 2 m) ∈ Set.range (A.channelOp f).adjoint →
          P h v - (A.channelOp g).adjoint (A.pull (P h v)) = op m m K (v : Lp ℂ 2 m)

theorem Separated.offChart (hs : A.Separated P)
    (hw : ContinuousOn A.amplitude A.domain) : A.OffChart P := by
  intro f g hf hg hn
  obtain ⟨E,hE,he⟩ := hs f g hf hg hn
  obtain ⟨C,hC⟩ := (isClosed_tsupport f.val).isCompact.exists_bound_of_continuousOn (hw.mono hf.2)
  refine ⟨E * |C|,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  obtain ⟨K,hK,hk⟩ := hh
  refine ⟨restrictedKernel hf hw K,?_,?_⟩
  · intro x t
    change ‖(f.val t:ℂ) * ((A.amplitude t:ℂ) * K (x,A.fromChart t))‖ ≤ _
    by_cases ht : t ∈ tsupport f.val
    · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real]
      refine (mul_le_of_le_one_left (by positivity) (f.bound t)).trans ?_
      refine (mul_le_mul ((hC t ht).trans (le_abs_self _)) (hK x (A.fromChart t))
        (norm_nonneg _) (abs_nonneg _)).trans ?_
      exact le_of_eq (by ring)
    · rw [image_eq_zero_of_notMem_tsupport ht,Complex.ofReal_zero,zero_mul,norm_zero]
      positivity
  · intro u v hv
    rw [hk v ⟨u,hv.symm⟩,hv,restrictedKernel_op]

end BerryTabor.Toroidal.FourierLocal.Coordinate
