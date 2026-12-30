module

public import BerryTabor.DivisionCharacterSum

@[expose] public section


/-!
# Local complete symbols and pseudolocality give the physical kernel law

The only kernel estimate concerns spatially separated sets. No
comparison of the physical operator with a quantized symbol on
localized Fourier sums is assumed.
-/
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
    {b : ℝ → Point d → Angle d → ℂ}
open SmoothRemainder

def OffChart (A : Coordinate m π μ d) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ f g, A.LocalCut f → A.LocalCut g →
    (∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ K : C(M × Angle d, ℂ), (∀ x t, ‖K (x,t)‖ ≤ h*E) ∧
        ∀ (u : Vec d) (v : (P h).domain), (v : Lp ℂ 2 m) = (A.channelOp f).adjoint u →
          P h v - (A.channelOp g).adjoint (A.pull (P h v)) = op m volume K u

structure Ordinary (A : Coordinate m π μ d) (b : ℝ → Point d → Angle d → ℂ)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  domain : ∀ᶠ h : ℝ in 𝓝[>] 0, A.InDomain (P h)
  symbol : ∃ I, A.Extends I ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, A.Characters I (P h) h (b h)
  separated : A.OffChart P

theorem Ordinary.kernelFormula (ho : A.Ordinary b P)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h))
    (hb : ∃ (p : Point d → ℝ) (C : ℝ), Temperate p ∧ 0 ≤ C ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, AngularBounds p C (b h)) : A.KernelFormula b P := by
  intro f g hf hf' hg hg' hn
  obtain ⟨p,C,hp,hC,hb⟩ := hb
  obtain ⟨I,hi,hr⟩ := ho.symbol
  obtain ⟨E,hE,he⟩ := ho.separated f g ⟨hf,hf'⟩ ⟨hg,hg'⟩ hn
  refine ⟨E,hE,?_⟩
  filter_upwards [ho.domain,hr,he,hs,hb,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h hd hr he hs hb (hh : 0 < h) (hl : h < 1)
  have ht := LinearPMap.adjoint_isFormalAdjoint hs.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hs] at ht
  obtain ⟨K,hK,hk⟩ := he
  refine ⟨K,hK,fun n => ?_⟩
  let v : (P h).domain := ⟨_,hd f ⟨hf,hf'⟩ n⟩
  have he := hr.inserted hi hp hC hb hh hl.le ⟨hf,hf'⟩ ⟨hg,hg'⟩ ht hd n v rfl
  refine ⟨v,rfl,?_⟩
  rw [← he,hk _ _ rfl]
  exact SmoothRemainder.formula m volume K _

end BerryTabor.Toroidal.FourierLocal.Coordinate
