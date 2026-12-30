module

public import BerryTabor.DivisionReadback

@[expose] public section


/-!
# A spatially localized classical Kohn–Nirenberg equation

Localize the operator by an output cutoff equal to one on the input
support. The remainder is the part off this output cutoff, hence it
vanishes on the input support. Only its L² norm is estimated.
-/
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

open Plane Plane.Tail
namespace ChartWindow

def Away (W : ChartWindow P) (R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m) :=
  ∀ u, ∀ᵐ x ∂volume, x ∈ tsupport W.ρ.val →
    (P.chart W.i).forward.pull (R u) x = 0

structure Exact (W : ChartWindow P)
    (Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (H : X → ℝ)
    (N : ℕ) (σ : Plane.Spatial d) (a : ℝ → E d × E d → ℂ) : Prop where
  growth : Function.HasTemperateGrowth σ.val
  principal : ∀ w : E d × E d, w.1 ∈ tsupport W.ρ.val →
    σ.val (0,w) = (H (P.physical W.i w) : ℂ)
  equation : ∃ (K : Set (E d)) (k : ℕ) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m),
        Estimate (a h - slice σ h) K k (C*h^(N+d)) ∧ ‖R‖ ≤ C*h^(N+d) ∧
        W.Away R ∧ LocalEquation (P.raw W.i) Q W.ρ h (a h) R


theorem Exact.classical (h : W.Exact Q H N σ a) :
    ClassicalFormula (P.raw W.i) Q H W.ρ N σ where
  growth := h.growth
  principal := h.principal
  equation := by
    obtain ⟨K,k,C,hK,hC,he⟩ := h.equation
    refine ⟨K,k,C,hK,hC,?_⟩
    filter_upwards [he] with u hu
    obtain ⟨R,ha,hR,-,hg⟩ := hu
    exact ⟨a u,R,ha,hR,hg⟩

theorem Exact.read (e : W.Exact Q H N σ a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ u : Amp d, tsupport (u : E d → ℂ) ⊆ tsupport W.ρ.val →
      ∃ v : (Q h).domain, (v : Lp ℂ 2 m) = (P.raw W.i).insert (u.toLp 2) ∧
        ∀ᵐ x ∂volume, x ∈ tsupport W.ρ.val →
          (P.chart W.i).forward.pull (Q h v) x = action (a h) h u x := by
  obtain ⟨_,_,_,_,_,he⟩ := e.equation
  filter_upwards [he] with h hh
  intro u hu
  obtain ⟨R,-,-,hr,hg⟩ := hh
  obtain ⟨hi,hg⟩ := hg u hu
  obtain ⟨v,hv,he⟩ := (Q h).mem_graph_iff.mp hg
  refine ⟨v,hv,?_⟩
  let B := (P.chart W.i).forward.pull


  change Q h v = (P.raw W.i).insert (hi.toLp _) + R (u.toLp 2) at he
  rw [he,map_add]
  filter_upwards [Lp.coeFn_add (B ((P.raw W.i).insert (hi.toLp _))) (B (R (u.toLp 2))),
    P.read_raw W.i (hi.toLp _),hr (u.toLp 2),hi.coeFn_toLp] with x hx hd hy ht
  intro h
  rw [hx,Pi.add_apply,hd (W.outer (W.inner h)),hy h,ht,add_zero]

end ChartWindow
end BerryTabor.Canonical.Unity
