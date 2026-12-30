module

public import BerryTabor.MatchingLocalFourierExtend

@[expose] public section


/-!
# Exact operator action on smooth chart inputs

For a fixed nested pair, the same smooth test-wave formula and the
same norm-bounded remainder hold uniformly on all smooth inputs,
even if the input itself depends on the semiclassical parameter.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff

open UnitAddTorus
local instance instActionCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instActionProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}

variable {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d}

theorem Coordinate.ClassicalChart.action (S : A.ClassicalChart H P)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed)
    (f g : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) (hf' : tsupport f.val ⊆ A.domain)
    (hg : ContDiff ℝ ∞ (g.val ∘ project)) (hg' : tsupport g.val ⊆ A.domain)
    (hn : ∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ R : Vec d →L[ℂ] Lp ℂ 2 m, ‖R‖ ≤ h*E ∧
        ∀ u : C(Angle d,ℂ), ContDiff ℝ ∞ (u ∘ project) →
          ∃ v : (P h).domain,
            (v : Lp ℂ 2 m) = (A.channelOp f).adjoint (vector u) ∧
            P h v = (A.channelOp g).adjoint
              (left (S.symbol.total (S.lower h) h) h (f.op volume (vector u))) + R (vector u) := by
  obtain ⟨E,hE,he⟩ := S.formula f g hf hf' hg hg' hn
  obtain ⟨D,hD,hd⟩ := S.symbol.total_bound S.controlled
  refine ⟨E,hE,?_⟩
  filter_upwards [he,hs,hd,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he hs ha (hh : 0 < h) (hh' : h < 1)
  obtain ⟨R,hR,hr⟩ := he
  refine ⟨R,hR,fun u hu => ?_⟩
  let a := S.symbol.total (S.lower h) h
  let x := vector u
  let T := (A.channelOp f).adjoint
  let U := (A.channelOp g).adjoint
  have hx := synthesis x
  have hy := left_sum S.symbol.temperate hD ha hh hh'.le f hf x
    (vector_summable S.symbol.temperate hh hh'.le u hu)
  have heq := (T.hasSum hx).prodMk ((U.hasSum hy).add (R.hasSum hx))
  apply ((P h).mem_graph_iff (x := (T x,U (left a h (f.op volume x))+R x))).mp
  apply (show IsClosed ((P h).graph : Set (Lp ℂ 2 m × Lp ℂ 2 m)) from hs).mem_of_tendsto
    heq
  filter_upwards with s
  apply Submodule.sum_mem
  intro n _
  obtain ⟨v,hv,hv'⟩ := hr n
  have hmem := (P h).graph.smul_mem (coeff x n) ((P h).mem_graph v)
  simp only [Prod.smul_mk,hv,hv',smul_add] at hmem
  simp only [map_smul]
  exact hmem

end BerryTabor.Toroidal.FourierLocal
