module

public import BerryTabor.SmoothRemainder
public import BerryTabor.MatchingLocalFourierClosed

@[expose] public section


/-! # Local left symbols with an ordinary continuous kernel remainder

One common continuous kernel on a pair of fixed cutoffs suffices for all
frequencies. This is a pointwise test on the physical operator and an
alternative to supplying a remainder operator with a norm estimate.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

local instance instTransportCalculusSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instTransportCalculusProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M} [CompactSpace M] [BorelSpace M] [IsFiniteMeasure m]
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

namespace Coordinate
variable (A : Coordinate m π μ d)

def KernelFormula (a : ℝ → Point d → Angle d → ℂ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ f g : SquareCut (Angle d),
    ContDiff ℝ ∞ (f.val ∘ project) → tsupport f.val ⊆ A.domain →
    ContDiff ℝ ∞ (g.val ∘ project) → tsupport g.val ⊆ A.domain →
    (∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ K : C(M × Angle d, ℂ), (∀ x t, ‖K (x,t)‖ ≤ h*E) ∧
        ∀ n : Label d, ∃ v : (P h).domain,
          (v : Lp ℂ 2 m) = (A.channelOp f).adjoint (mFourierBasis n) ∧
          ∀ᵐ x ∂m, (P h v - (A.channelOp g).adjoint (left (a h) h (plane f n))) x =
            ∫ t : Angle d, conj (K (x,t)) * (mFourierBasis n : Vec d) t

open SmoothRemainder
theorem KernelFormula.leftFormula {A : Coordinate m π μ d}
    {a : ℝ → Point d → Angle d → ℂ} (ha : A.KernelFormula a P) : A.LeftFormula a P := by
  intro f g hf hf' hg hg' hn
  obtain ⟨E,hE,he⟩ := ha f g hf hf' hg hg' hn
  let ν : Measure (Angle d) := volume
  refine ⟨(‖embed m‖ * ‖embed ν‖) * E,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  obtain ⟨K,hK,ht⟩ := hh
  refine ⟨op m ν K,?_,?_⟩
  · have hb : ‖K‖ ≤ h*E := (K.norm_le (by positivity)).mpr fun x => hK x.1 x.2
    exact (bound m ν K).trans
      ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
  intro n
  obtain ⟨v,hv,heq⟩ := ht n
  refine ⟨v,hv,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  apply Lp.ext
  filter_upwards [heq,SmoothRemainder.formula m ν K (mFourierBasis n)] with x hy hx
  exact hy.trans hx.symm

structure KernelChart (H : X → ℝ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) where
  symbol : Classical d
  regular : symbol.Regular
  same : ∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = symbol.val t ξ
  lower : ℝ → Point d → Angle d → ℂ
  controlled : symbol.Lower lower
  formula : A.KernelFormula (fun h => symbol.total (lower h) h) P

end Coordinate

def KernelCalculus (m : Measure M) (π : X → M) (μ : Measure X) (H : X → ℝ)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (d : ℕ) [ChartedSpace (Model d) M] : Prop :=
  Measurable π ∧ ∀ x, ∃ A : Coordinate m π μ d, x ∈ A.image ∧ Nonempty (A.KernelChart H P)

theorem KernelCalculus.closed (h : KernelCalculus m π μ H P d) : ClosedCalculus m π μ H P d := by
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨A,hx,⟨B⟩⟩ := h.2 x
  exact ⟨A,hx,⟨⟨B.symbol,B.regular,B.same,B.lower,B.controlled,B.formula.leftFormula⟩⟩⟩

end BerryTabor.Toroidal.FourierLocal
